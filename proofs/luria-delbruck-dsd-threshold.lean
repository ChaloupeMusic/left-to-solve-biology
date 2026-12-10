import Mathlib
import Statements.«luria-delbruck-dsd-threshold»

namespace Bio.luria_delbruck_dsd_threshold

noncomputable def aSeq (n : ℕ) : ℝ := Real.log (((n : ℝ) + 1) / (n : ℝ))

noncomputable def Efun (n : ℕ) (g : ℝ) : ℝ :=
  Real.exp (g * aSeq n) + (1 + 1 / (n : ℝ)) * Real.exp (-g * aSeq (n + 1))
    - (2 + 1 / (n : ℝ))

lemma psi_eq_exp (g x : ℝ) (hx : 0 < x) :
    psi g x = x * (Real.exp (-g * Real.log x) - Real.exp (-g * Real.log (x + 1))) := by
  unfold psi
  rw [Real.rpow_def_of_pos hx, Real.rpow_def_of_pos (by positivity : (0:ℝ) < x + 1)]
  congr 1
  congr 1 <;> ring_nf

lemma log_ineq {t : ℝ} (ht : 0 < t) : t / (1 + t) < Real.log (1 + t) := by
  have h1 : (0:ℝ) < 1 + t := by linarith
  have hinv : Real.log ((1 + t)⁻¹) < (1 + t)⁻¹ - 1 :=
    Real.log_lt_sub_one_of_pos (by positivity) (by
      simp only [ne_eq, inv_eq_one]
      intro hcon
      linarith)
  rw [Real.log_inv] at hinv
  have h2 : (1 + t)⁻¹ - 1 = -(t / (1 + t)) := by field_simp; ring
  rw [h2] at hinv
  linarith

lemma aSeq_pos {n : ℕ} (hn : 1 ≤ n) : 0 < aSeq n := by
  unfold aSeq
  apply Real.log_pos
  rw [lt_div_iff₀ (by exact_mod_cast (by omega : 0 < n))]
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  simp only [one_mul]
  linarith

lemma aSeq_eq {n : ℕ} (hn : 1 ≤ n) :
    aSeq n = Real.log ((n : ℝ) + 1) - Real.log (n : ℝ) := by
  unfold aSeq
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
  rw [Real.log_div hn1 hn']

lemma h_hasDerivAt {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun y : ℝ => y * Real.log (1 + 1 / y))
      (Real.log (1 + 1 / x) - 1 / (x + 1)) x := by
  have hx0 : x ≠ 0 := ne_of_gt hx
  have h1 : HasDerivAt (fun y : ℝ => 1 + 1 / y) (-(x ^ 2)⁻¹) x := by
    have hinv := hasDerivAt_inv hx0
    have h1a := hinv.add_const (1 : ℝ)
    have hfun : (fun y : ℝ => 1 + 1 / y) = (fun y : ℝ => y⁻¹ + 1) := by
      funext y
      rw [one_div]
      ring
    rw [hfun]
    exact h1a
  have hpos : (0 : ℝ) < 1 + 1 / x := by positivity
  have hlog := h1.log (ne_of_gt hpos)
  have hmul := (hasDerivAt_id x).mul hlog
  have hx1 : (x + 1) ≠ 0 := by positivity
  have h135 : (1 + 1 / x) ≠ 0 := ne_of_gt hpos
  have hterm : x * ((-(x ^ 2)⁻¹) / (1 + 1 / x)) = -(1 / (x + 1)) := by
    field_simp [hx0, hx1, h135]
  have hder : (1 : ℝ) * Real.log (1 + 1 / x)
      + x * ((-(x ^ 2)⁻¹) / (1 + 1 / x))
      = Real.log (1 + 1 / x) - 1 / (x + 1) := by
    rw [hterm]
    ring
  exact hmul.congr_deriv hder

lemma h_strictMonoOn :
    StrictMonoOn (fun x : ℝ => x * Real.log (1 + 1 / x)) (Set.Ioi 0) := by
  apply strictMonoOn_of_deriv_pos (convex_Ioi 0)
  · intro x hx
    exact (h_hasDerivAt hx).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Ioi] at hx
    have hx' : 0 < x := hx
    rw [(h_hasDerivAt hx').deriv]
    have ht : 0 < 1 / x := by positivity
    have hlog := log_ineq ht
    have hx0 : x ≠ 0 := ne_of_gt hx'
    have hx1 : (x + 1) ≠ 0 := by positivity
    have h135 : (1 + 1 / x) ≠ 0 := by positivity
    have heq : (1 / x) / (1 + 1 / x) = 1 / (x + 1) := by
      field_simp [hx0, hx1, h135]
    rw [heq] at hlog
    linarith

lemma nat_aSeq_mul_lt {n : ℕ} (hn : 1 ≤ n) :
    (n : ℝ) * aSeq n < ((n : ℝ) + 1) * aSeq (n + 1) := by
  have hN : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hn0 : (n : ℝ) ≠ 0 := ne_of_gt hN
  have key := h_strictMonoOn (Set.mem_Ioi.mpr hN)
    (Set.mem_Ioi.mpr (show (0 : ℝ) < (n : ℝ) + 1 by positivity))
    (show (n : ℝ) < (n : ℝ) + 1 by linarith)
  have e1 : aSeq n = Real.log (1 + 1 / (n : ℝ)) := by
    unfold aSeq
    congr 1
    field_simp
  have e2 : aSeq (n + 1) = Real.log (1 + 1 / ((n : ℝ) + 1)) := by
    unfold aSeq
    push_cast
    congr 1
    have h1 : ((n : ℝ) + 1) ≠ 0 := by positivity
    field_simp
  rw [e1, e2]
  exact key

lemma psi_sub_psi_succ (n : ℕ) (hn : 1 ≤ n) (g : ℝ) :
    psi g (n : ℝ) - psi g ((n : ℝ) + 1)
      = (n : ℝ) * ((n : ℝ) + 1) ^ (-g) * Efun n g := by
  have hN : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hN0 : (n : ℝ) ≠ 0 := ne_of_gt hN
  have hN1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have ha := aSeq_eq hn
  have hb : aSeq (n + 1) = Real.log ((n : ℝ) + 1 + 1) - Real.log ((n : ℝ) + 1) := by
    have hb0 := aSeq_eq (n := n + 1) (by omega)
    push_cast at hb0
    exact hb0
  have hrpow : ((n : ℝ) + 1) ^ (-g) = Real.exp (-g * Real.log ((n : ℝ) + 1)) := by
    rw [Real.rpow_def_of_pos hN1]
    congr 1
    ring
  have e1 : Real.exp (-g * Real.log ((n : ℝ) + 1))
      * Real.exp (g * (Real.log ((n : ℝ) + 1) - Real.log (n : ℝ)))
      = Real.exp (-g * Real.log (n : ℝ)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have e2 : Real.exp (-g * Real.log ((n : ℝ) + 1))
      * Real.exp (-g * (Real.log ((n : ℝ) + 1 + 1) - Real.log ((n : ℝ) + 1)))
      = Real.exp (-g * Real.log ((n : ℝ) + 1 + 1)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hexp : (n : ℝ) * Real.exp (-g * Real.log ((n : ℝ) + 1))
      * (Real.exp (g * (Real.log ((n : ℝ) + 1) - Real.log (n : ℝ)))
        + (1 + 1 / (n : ℝ))
          * Real.exp (-g * (Real.log ((n : ℝ) + 1 + 1) - Real.log ((n : ℝ) + 1)))
        - (2 + 1 / (n : ℝ)))
      = (n : ℝ) * (Real.exp (-g * Real.log ((n : ℝ) + 1))
          * Real.exp (g * (Real.log ((n : ℝ) + 1) - Real.log (n : ℝ))))
        + ((n : ℝ) + 1) * (Real.exp (-g * Real.log ((n : ℝ) + 1))
          * Real.exp (-g * (Real.log ((n : ℝ) + 1 + 1) - Real.log ((n : ℝ) + 1))))
        - (2 * (n : ℝ) + 1) * Real.exp (-g * Real.log ((n : ℝ) + 1)) := by
    field_simp [hN0]
  rw [psi_eq_exp g (n : ℝ) hN, psi_eq_exp g ((n : ℝ) + 1) hN1, hrpow]
  unfold Efun
  rw [ha, hb, hexp, e1, e2]
  ring

lemma Efun_zero (n : ℕ) : Efun n 0 = 0 := by
  simp only [Efun, zero_mul, Real.exp_zero, neg_zero]
  ring

lemma Efun_one {n : ℕ} (hn : 1 ≤ n) :
    Efun n 1 = 1 / ((n : ℝ) * ((n : ℝ) + 2)) := by
  have hN : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hN0 : (n : ℝ) ≠ 0 := ne_of_gt hN
  have hN1 : ((n : ℝ) + 1) ≠ 0 := by positivity
  have hN2 : ((n : ℝ) + 2) ≠ 0 := by positivity
  have h1 : Real.exp (aSeq n) = ((n : ℝ) + 1) / (n : ℝ) := by
    unfold aSeq
    rw [Real.exp_log (by positivity)]
  have h2 : Real.exp (aSeq (n + 1)) = ((n : ℝ) + 1 + 1) / ((n : ℝ) + 1) := by
    unfold aSeq
    push_cast
    rw [Real.exp_log (by positivity)]
  have h2' : Real.exp (-1 * aSeq (n + 1)) = ((n : ℝ) + 1) / ((n : ℝ) + 1 + 1) := by
    rw [neg_one_mul, Real.exp_neg, h2, inv_div]
  unfold Efun
  rw [one_mul, h1, h2']
  have e : (n : ℝ) + 1 + 1 = (n : ℝ) + 2 := by ring
  rw [e]
  field_simp [hN0, hN1, hN2]
  ring

lemma Efun_hasDerivAt (n : ℕ) (g : ℝ) :
    HasDerivAt (Efun n)
      (aSeq n * Real.exp (g * aSeq n)
        - (1 + 1 / (n : ℝ)) * aSeq (n + 1) * Real.exp (-g * aSeq (n + 1))) g := by
  have e1raw := ((hasDerivAt_id g).mul_const (aSeq n)).exp
  have e1 : HasDerivAt (fun y : ℝ => Real.exp (y * aSeq n))
      (Real.exp (g * aSeq n) * aSeq n) g :=
    e1raw.congr_deriv (by simp only [id_eq]; ring)
  have e2raw := (((hasDerivAt_id g).neg).mul_const (aSeq (n + 1))).exp
  have e2 : HasDerivAt (fun y : ℝ => Real.exp (-y * aSeq (n + 1)))
      (Real.exp (-g * aSeq (n + 1)) * (-aSeq (n + 1))) g :=
    e2raw.congr_deriv (by simp only [Pi.neg_apply, id_eq]; ring)
  have e2c := e2.const_mul (1 + 1 / (n : ℝ))
  have hraw := (e1.add e2c).sub_const (2 + 1 / (n : ℝ))
  exact hraw.congr_deriv (by ring)

lemma Efun_deriv (n : ℕ) (g : ℝ) :
    deriv (Efun n) g
      = aSeq n * Real.exp (g * aSeq n)
        - (1 + 1 / (n : ℝ)) * aSeq (n + 1) * Real.exp (-g * aSeq (n + 1)) :=
  (Efun_hasDerivAt n g).deriv

lemma Efun_continuous (n : ℕ) : Continuous (Efun n) :=
  continuous_iff_continuousAt.mpr fun g => (Efun_hasDerivAt n g).continuousAt

lemma E1_hasDerivAt (n : ℕ) (g : ℝ) :
    HasDerivAt
      (fun y : ℝ => aSeq n * Real.exp (y * aSeq n)
        - (1 + 1 / (n : ℝ)) * aSeq (n + 1) * Real.exp (-y * aSeq (n + 1)))
      ((aSeq n) ^ 2 * Real.exp (g * aSeq n)
        + (1 + 1 / (n : ℝ)) * (aSeq (n + 1)) ^ 2 * Real.exp (-g * aSeq (n + 1))) g := by
  have e1raw := ((hasDerivAt_id g).mul_const (aSeq n)).exp
  have e1 : HasDerivAt (fun y : ℝ => Real.exp (y * aSeq n))
      (Real.exp (g * aSeq n) * aSeq n) g :=
    e1raw.congr_deriv (by simp only [id_eq]; ring)
  have e1c := e1.const_mul (aSeq n)
  have e2raw := (((hasDerivAt_id g).neg).mul_const (aSeq (n + 1))).exp
  have e2 : HasDerivAt (fun y : ℝ => Real.exp (-y * aSeq (n + 1)))
      (Real.exp (-g * aSeq (n + 1)) * (-aSeq (n + 1))) g :=
    e2raw.congr_deriv (by simp only [Pi.neg_apply, id_eq]; ring)
  have e2c := e2.const_mul ((1 + 1 / (n : ℝ)) * aSeq (n + 1))
  have hraw := e1c.sub e2c
  exact hraw.congr_deriv (by ring)

lemma Efun_deriv_strictMono {n : ℕ} (hn : 1 ≤ n) :
    StrictMono (deriv (Efun n)) := by
  have hder_eq : deriv (Efun n)
      = (fun y : ℝ => aSeq n * Real.exp (y * aSeq n)
          - (1 + 1 / (n : ℝ)) * aSeq (n + 1) * Real.exp (-y * aSeq (n + 1))) :=
    funext fun g => Efun_deriv n g
  rw [hder_eq]
  refine strictMono_of_hasDerivAt_pos (f' := fun g : ℝ =>
    (aSeq n) ^ 2 * Real.exp (g * aSeq n)
      + (1 + 1 / (n : ℝ)) * (aSeq (n + 1)) ^ 2
        * Real.exp (-g * aSeq (n + 1))) ?_ ?_
  · intro g
    exact E1_hasDerivAt n g
  · intro g
    have ha : 0 < aSeq n := aSeq_pos hn
    have hb : 0 < aSeq (n + 1) := aSeq_pos (by omega)
    have hN : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hc : (0 : ℝ) < 1 + 1 / (n : ℝ) := by positivity
    positivity

lemma Efun_deriv_zero_neg {n : ℕ} (hn : 1 ≤ n) : deriv (Efun n) 0 < 0 := by
  have hN : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hN0 : (n : ℝ) ≠ 0 := ne_of_gt hN
  rw [Efun_deriv]
  simp only [zero_mul, neg_zero, Real.exp_zero, mul_one]
  have h := nat_aSeq_mul_lt hn
  have e : (1 : ℝ) + 1 / (n : ℝ) = ((n : ℝ) + 1) / (n : ℝ) := by
    field_simp [hN0]
  have hlt : aSeq n < (1 + 1 / (n : ℝ)) * aSeq (n + 1) := by
    rw [e, div_mul_eq_mul_div, lt_div_iff₀ hN]
    linarith [h]
  linarith [hlt]

lemma Efun_existsUnique_root (n : ℕ) (hn : 1 ≤ n) :
    ∃! γ : ℝ, 0 < γ ∧ Efun n γ = 0
      ∧ (∀ g : ℝ, 0 < g → g < γ → Efun n g < 0)
      ∧ (∀ g : ℝ, γ < g → 0 < Efun n g) := by
  have ha : 0 < aSeq n := aSeq_pos hn
  have hb : 0 < aSeq (n + 1) := aSeq_pos (by omega)
  have hN : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hc : (0 : ℝ) < 1 + 1 / (n : ℝ) := by positivity
  have hmono : StrictMono (deriv (Efun n)) := Efun_deriv_strictMono hn
  have h0neg : deriv (Efun n) 0 < 0 := Efun_deriv_zero_neg hn
  set G : ℝ := (1 + 1 / (n : ℝ)) * aSeq (n + 1) / (aSeq n) ^ 2 + 1 with hGdef
  have hGpos : 0 < G := by
    rw [hGdef]
    positivity
  have hkey : (1 + 1 / (n : ℝ)) * aSeq (n + 1) < aSeq n * Real.exp (G * aSeq n) := by
    have e : G * aSeq n * aSeq n
        = (1 + 1 / (n : ℝ)) * aSeq (n + 1) + (aSeq n) ^ 2 := by
      rw [hGdef]
      field_simp [ne_of_gt ha]
    have h2 : G * aSeq n * aSeq n < aSeq n * Real.exp (G * aSeq n) := by
      have hexp : G * aSeq n + 1 ≤ Real.exp (G * aSeq n) := Real.add_one_le_exp _
      calc G * aSeq n * aSeq n = aSeq n * (G * aSeq n) := by ring
        _ < aSeq n * (G * aSeq n + 1) :=
          mul_lt_mul_of_pos_left (lt_add_one _) ha
        _ ≤ aSeq n * Real.exp (G * aSeq n) :=
          mul_le_mul_of_nonneg_left hexp ha.le
    have hsq : (0 : ℝ) < (aSeq n) ^ 2 := by positivity
    linarith [e, h2, hsq]
  have hGderiv : 0 < deriv (Efun n) G := by
    rw [Efun_deriv]
    have hexp_le : Real.exp (-G * aSeq (n + 1)) ≤ 1 := by
      have hle : -G * aSeq (n + 1) ≤ 0 := by
        have hnn : (0 : ℝ) ≤ G * aSeq (n + 1) :=
          mul_nonneg hGpos.le hb.le
        simp only [neg_mul]
        linarith
      calc Real.exp (-G * aSeq (n + 1)) ≤ Real.exp 0 := Real.exp_monotone hle
        _ = 1 := Real.exp_zero
    have hterm_le : (1 + 1 / (n : ℝ)) * aSeq (n + 1)
        * Real.exp (-G * aSeq (n + 1)) ≤ (1 + 1 / (n : ℝ)) * aSeq (n + 1) := by
      have hnn : (0 : ℝ) ≤ (1 + 1 / (n : ℝ)) * aSeq (n + 1) := by positivity
      have h := mul_le_mul_of_nonneg_left hexp_le hnn
      simpa using h
    linarith [hkey, hterm_le]
  have hcont_deriv : Continuous (deriv (Efun n)) := by
    have hder_eq : deriv (Efun n)
        = (fun y : ℝ => aSeq n * Real.exp (y * aSeq n)
            - (1 + 1 / (n : ℝ)) * aSeq (n + 1) * Real.exp (-y * aSeq (n + 1))) :=
      funext fun g => Efun_deriv n g
    rw [hder_eq]
    fun_prop
  obtain ⟨g0, hg0mem, hg0eq⟩ :
      ∃ g0 ∈ Set.Icc (0 : ℝ) G, deriv (Efun n) g0 = 0 := by
    have hIVT := intermediate_value_Icc hGpos.le hcont_deriv.continuousOn
    have hmem : (0 : ℝ) ∈ Set.Icc (deriv (Efun n) 0) (deriv (Efun n) G) :=
      ⟨h0neg.le, hGderiv.le⟩
    obtain ⟨g0, hg0mem, hg0eq⟩ := hIVT hmem
    exact ⟨g0, hg0mem, hg0eq⟩
  have hg0pos : 0 < g0 := by
    rcases hg0mem with ⟨h1, -⟩
    refine lt_of_le_of_ne h1 (fun h => ?_)
    rw [← h] at hg0eq
    linarith [h0neg, hg0eq]
  have hanti : StrictAntiOn (Efun n) (Set.Iic g0) := by
    apply strictAntiOn_of_deriv_neg (convex_Iic g0) (Efun_continuous n).continuousOn
    intro x hx
    rw [interior_Iic] at hx
    have h := hmono hx
    rw [hg0eq] at h
    exact h
  have hmonoIci : StrictMonoOn (Efun n) (Set.Ici g0) := by
    apply strictMonoOn_of_deriv_pos (convex_Ici g0) (Efun_continuous n).continuousOn
    intro x hx
    rw [interior_Ici] at hx
    have h := hmono hx
    rw [hg0eq] at h
    exact h
  have hg0Eneg : Efun n g0 < 0 := by
    have h := hanti (show (0 : ℝ) ∈ Set.Iic g0 from hg0pos.le)
      (show g0 ∈ Set.Iic g0 from le_refl g0) hg0pos
    rw [Efun_zero] at h
    exact h
  have hE1pos : 0 < Efun n 1 := by
    rw [Efun_one hn]
    positivity
  have hg0lt1 : g0 < 1 := by
    by_contra hcon
    have hle : (1 : ℝ) ≤ g0 := le_of_not_gt hcon
    have h := hanti (show (0 : ℝ) ∈ Set.Iic g0 from hg0pos.le)
      (show (1 : ℝ) ∈ Set.Iic g0 from hle) zero_lt_one
    rw [Efun_zero] at h
    linarith [hE1pos, h]
  obtain ⟨γ, hγmem, hγeq⟩ : ∃ γ ∈ Set.Icc g0 1, Efun n γ = 0 := by
    have hIVT := intermediate_value_Icc hg0lt1.le (Efun_continuous n).continuousOn
    have hmem : (0 : ℝ) ∈ Set.Icc (Efun n g0) (Efun n 1) :=
      ⟨hg0Eneg.le, hE1pos.le⟩
    obtain ⟨γ, hγmem, hγeq⟩ := hIVT hmem
    exact ⟨γ, hγmem, hγeq⟩
  have hγg0 : g0 < γ := by
    have h1 : g0 ≤ γ := hγmem.1
    refine lt_of_le_of_ne h1 (fun h => ?_)
    rw [h] at hg0Eneg
    linarith [hg0Eneg, hγeq]
  have hγlt1 : γ < 1 := by
    have h2 : γ ≤ 1 := hγmem.2
    refine lt_of_le_of_ne h2 (fun h => ?_)
    rw [h] at hγeq
    linarith [hE1pos, hγeq]
  have hγpos : 0 < γ := lt_trans hg0pos hγg0
  have hlow : ∀ g : ℝ, 0 < g → g < γ → Efun n g < 0 := by
    intro g hg0 hgγ
    by_cases hgg0 : g ≤ g0
    · rcases eq_or_lt_of_le hgg0 with h | h
      · rw [h]
        exact hg0Eneg
      · have hlt := hanti (show (0 : ℝ) ∈ Set.Iic g0 from hg0pos.le)
          (show g ∈ Set.Iic g0 from hgg0) hg0
        rw [Efun_zero] at hlt
        exact hlt
    · have hg0g : g0 < g := lt_of_not_ge hgg0
      have hlt := hmonoIci (show g ∈ Set.Ici g0 from hg0g.le)
        (show γ ∈ Set.Ici g0 from hγg0.le) hgγ
      rw [hγeq] at hlt
      exact hlt
  have hhigh : ∀ g : ℝ, γ < g → 0 < Efun n g := by
    intro g hgγ
    have hlt := hmonoIci (show γ ∈ Set.Ici g0 from hγg0.le)
      (show g ∈ Set.Ici g0 from le_of_lt (lt_trans hγg0 hgγ)) hgγ
    rw [hγeq] at hlt
    exact hlt
  refine ⟨γ, ⟨hγpos, hγeq, hlow, hhigh⟩, ?_⟩
  intro y hy
  rcases hy with ⟨hypos, hyeq, -, -⟩
  rcases lt_trichotomy y γ with h | h | h
  · have hlt := hlow y hypos h
    linarith [hyeq, hlt]
  · exact h
  · have hgt := hhigh y h
    linarith [hyeq, hgt]

noncomputable def gammaSeq (k : ℕ) : ℝ :=
  Classical.choose (Efun_existsUnique_root (k + 1) (by omega))

lemma gammaSeq_spec (k : ℕ) :
    Efun (k + 1) (gammaSeq k) = 0
      ∧ (∀ g : ℝ, 0 < g → g < gammaSeq k → Efun (k + 1) g < 0)
      ∧ (∀ g : ℝ, gammaSeq k < g → 0 < Efun (k + 1) g) := by
  have h := (Classical.choose_spec
    (Efun_existsUnique_root (k + 1) (by omega))).1
  exact ⟨h.2.1, h.2.2.1, h.2.2.2⟩

lemma gammaSeq_pos (k : ℕ) : 0 < gammaSeq k :=
  (Classical.choose_spec (Efun_existsUnique_root (k + 1) (by omega))).1.1

lemma gammaSeq_lt_one (k : ℕ) : gammaSeq k < 1 := by
  have hspec := gammaSeq_spec k
  have hN : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by
    exact_mod_cast Nat.succ_pos k
  have hE1 : 0 < Efun (k + 1) 1 := by
    rw [Efun_one (by omega)]
    positivity
  by_contra hcon
  have hle : (1 : ℝ) ≤ gammaSeq k := le_of_not_gt hcon
  rcases eq_or_lt_of_le hle with h | h
  · have heq := hspec.1
    rw [← h] at heq
    linarith [hE1, heq]
  · have hlt := hspec.2.1 1 zero_lt_one h
    linarith [hE1, hlt]

lemma psi_step_lt_iff (k : ℕ) (g : ℝ) (hg : 0 < g) :
    psi g ((k : ℝ) + 2) < psi g ((k : ℝ) + 1) ↔ gammaSeq k < g := by
  have hsub := psi_sub_psi_succ (k + 1) (by omega) g
  push_cast at hsub
  have e2 : (k : ℝ) + 1 + 1 = (k : ℝ) + 2 := by ring
  rw [e2] at hsub
  have hCpos : (0 : ℝ) < ((k : ℝ) + 1) * (((k : ℝ) + 2) ^ (-g)) :=
    mul_pos (by positivity) (Real.rpow_pos_of_pos (by positivity) _)
  have hspec := gammaSeq_spec k
  constructor
  · intro hlt
    have hEpos : 0 < Efun (k + 1) g := by
      have hdiff : (0 : ℝ) < psi g ((k : ℝ) + 1) - psi g ((k : ℝ) + 2) :=
        sub_pos.mpr hlt
      rw [hsub] at hdiff
      by_contra hcon
      have hle : Efun (k + 1) g ≤ 0 := le_of_not_gt hcon
      have hnp := mul_nonpos_of_nonneg_of_nonpos hCpos.le hle
      linarith [hdiff, hnp]
    rcases lt_trichotomy g (gammaSeq k) with h | h | h
    · have hneg := hspec.2.1 g hg h
      linarith [hEpos, hneg]
    · rw [h] at hEpos
      linarith [hEpos, hspec.1]
    · exact h
  · intro hγlt
    have hEpos := hspec.2.2 g hγlt
    have hdiff : (0 : ℝ) < psi g ((k : ℝ) + 1) - psi g ((k : ℝ) + 2) := by
      rw [hsub]
      exact mul_pos hCpos hEpos
    exact sub_pos.mp hdiff

lemma psi_step_eq_iff (k : ℕ) (g : ℝ) (hg : 0 < g) :
    psi g ((k : ℝ) + 2) = psi g ((k : ℝ) + 1) ↔ gammaSeq k = g := by
  have hsub := psi_sub_psi_succ (k + 1) (by omega) g
  push_cast at hsub
  have e2 : (k : ℝ) + 1 + 1 = (k : ℝ) + 2 := by ring
  rw [e2] at hsub
  have hCpos : (0 : ℝ) < ((k : ℝ) + 1) * (((k : ℝ) + 2) ^ (-g)) :=
    mul_pos (by positivity) (Real.rpow_pos_of_pos (by positivity) _)
  have hspec := gammaSeq_spec k
  constructor
  · intro heq
    have hEzero : Efun (k + 1) g = 0 := by
      have hdiff : psi g ((k : ℝ) + 1) - psi g ((k : ℝ) + 2) = 0 :=
        sub_eq_zero.mpr heq.symm
      rw [hsub] at hdiff
      rcases mul_eq_zero.mp hdiff with hC | hE
      · exact absurd hC (ne_of_gt hCpos)
      · exact hE
    rcases lt_trichotomy g (gammaSeq k) with h | h | h
    · have hneg := hspec.2.1 g hg h
      linarith [hEzero, hneg]
    · exact h.symm
    · have hpos := hspec.2.2 g h
      linarith [hEzero, hpos]
  · intro hγeq
    have hEzero := hspec.1
    rw [hγeq] at hEzero
    have hdiff : psi g ((k : ℝ) + 1) - psi g ((k : ℝ) + 2) = 0 := by
      rw [hsub, hEzero, mul_zero]
    exact (sub_eq_zero.mp hdiff).symm


noncomputable def Bfun (g s : ℝ) : ℝ :=
  (1 - s ^ (g + 1)) / (1 - s ^ g)

lemma psi_pos (g x : ℝ) (hg : 0 < g) (hx : 0 < x) : 0 < psi g x := by
  have hv : 0 < x + 1 := by linarith
  have hlt : x ^ g < (x + 1) ^ g :=
    Real.rpow_lt_rpow hx.le (by linarith) hg
  have hneg : (x + 1) ^ (-g) < x ^ (-g) := by
    rw [Real.rpow_neg hx.le g, Real.rpow_neg hv.le g]
    exact (inv_lt_inv₀ (Real.rpow_pos_of_pos hv g)
      (Real.rpow_pos_of_pos hx g)).mpr hlt
  unfold psi
  exact mul_pos hx (sub_pos.mpr hneg)

lemma theta_pos_aux (g s : ℝ) (hg : 0 < g) (hs0 : 0 < s) (hs1 : s < 1) :
    0 < s ^ (g + 1) - (g + 1) * s + g := by
  have h := one_add_mul_self_lt_rpow_one_add (s := s - 1) (p := g + 1)
    (by linarith) (sub_ne_zero.mpr hs1.ne) (by linarith)
  have he : (1 : ℝ) + (s - 1) = s := by ring
  rw [he] at h
  linarith

lemma Bfun_hasDerivAt_aux (g s : ℝ) (hg : 0 < g) (hs0 : 0 < s) (hs1 : s < 1) :
    HasDerivAt (Bfun g)
      (s ^ (g - 1) * (s ^ (g + 1) - (g + 1) * s + g) / (1 - s ^ g) ^ 2) s := by
  have hsne : s ≠ 0 := hs0.ne'
  have hsg1 : HasDerivAt (fun y : ℝ => y ^ (g + 1)) ((g + 1) * s ^ g) s := by
    have h := Real.hasDerivAt_rpow_const (x := s) (p := g + 1) (Or.inl hsne)
    have he : g + 1 - 1 = g := by ring
    rw [he] at h
    exact h
  have hsg : HasDerivAt (fun y : ℝ => y ^ g) (g * s ^ (g - 1)) s :=
    Real.hasDerivAt_rpow_const (Or.inl hsne)
  have hnum : HasDerivAt (fun y : ℝ => 1 - y ^ (g + 1)) (-((g + 1) * s ^ g)) s :=
    ((hasDerivAt_const s (1 : ℝ)).sub hsg1).congr_of_eventuallyEq
      (Filter.EventuallyEq.of_eq (funext fun y => rfl)) |>.congr_deriv (by ring)
  have hdenf : HasDerivAt (fun y : ℝ => 1 - y ^ g) (-(g * s ^ (g - 1))) s :=
    ((hasDerivAt_const s (1 : ℝ)).sub hsg).congr_of_eventuallyEq
      (Filter.EventuallyEq.of_eq (funext fun y => rfl)) |>.congr_deriv (by ring)
  have hsglt : s ^ g < 1 := Real.rpow_lt_one hs0.le hs1 hg
  have hne : (1 : ℝ) - s ^ g ≠ 0 := (sub_pos.mpr hsglt).ne'
  have hdiv := hnum.div hdenf hne
  have hsg_eq : s ^ g = s ^ (g - 1) * s := by
    rw [Real.rpow_sub_one hsne g]
    exact (div_mul_cancel₀ (s ^ g) hsne).symm
  have hsg1_eq : s ^ (g + 1) = s ^ (g - 1) * s * s := by
    rw [Real.rpow_add_one hsne g, hsg_eq]
  have hne2 : (1 : ℝ) - s ^ (g - 1) * s ≠ 0 := by
    rw [← hsg_eq]
    exact hne
  have hmain : HasDerivAt (Bfun g)
      ((-((g + 1) * s ^ g) * (1 - s ^ g) -
        (1 - s ^ (g + 1)) * (-(g * s ^ (g - 1)))) / (1 - s ^ g) ^ 2) s :=
    hdiv.congr_of_eventuallyEq
      (Filter.EventuallyEq.of_eq (funext fun y => by simp [Bfun]))
  exact hmain.congr_deriv (by
    rw [hsg_eq, hsg1_eq]
    field_simp
    ring)

lemma Bfun_strictMono_s (g : ℝ) (hg : 0 < g) :
    StrictMonoOn (Bfun g) (Set.Ioo 0 1) := by
  apply strictMonoOn_of_deriv_pos (convex_Ioo 0 1)
  · intro s hs
    exact (Bfun_hasDerivAt_aux g s hg hs.1 hs.2).continuousAt.continuousWithinAt
  · intro s hs
    rw [interior_Ioo] at hs
    rw [(Bfun_hasDerivAt_aux g s hg hs.1 hs.2).deriv]
    have hsglt : s ^ g < 1 := Real.rpow_lt_one hs.1.le hs.2 hg
    apply div_pos
    · exact mul_pos (Real.rpow_pos_of_pos hs.1 _)
        (theta_pos_aux g s hg hs.1 hs.2)
    · exact pow_pos (sub_pos.mpr hsglt) 2

lemma psi_deriv_eq (g x : ℝ) (hg : 0 < g) (hx : 0 < x) :
    deriv (psi g) x = psi g x * (1 / x) * (1 - g * Bfun g (x / (x + 1))) := by
  have hv : 0 < x + 1 := by linarith
  have hvne : x + 1 ≠ 0 := hv.ne'
  have h1 : HasDerivAt (fun y : ℝ => y ^ (-g)) ((-g) * x ^ (-g - 1)) x :=
    Real.hasDerivAt_rpow_const (Or.inl hx.ne')
  have h2raw : HasDerivAt (fun y : ℝ => (y + 1) ^ (-g))
      (1 * (-g) * (x + 1) ^ (-g - 1)) x :=
    ((hasDerivAt_id x).add_const 1).rpow_const (Or.inl hvne)
  have h2 : HasDerivAt (fun y : ℝ => (y + 1) ^ (-g))
      ((-g) * (x + 1) ^ (-g - 1)) x := by
    simpa using h2raw
  have hsub : HasDerivAt (fun y : ℝ => y ^ (-g) - (y + 1) ^ (-g))
      ((-g) * x ^ (-g - 1) - (-g) * (x + 1) ^ (-g - 1)) x :=
    (h1.sub h2).congr_of_eventuallyEq
      (Filter.EventuallyEq.of_eq (funext fun y => rfl)) |>.congr_deriv (by ring)
  have hmulraw := (hasDerivAt_id x).mul hsub
  have hpsi : HasDerivAt (psi g)
      (1 * (x ^ (-g) - (x + 1) ^ (-g)) +
        x * ((-g) * x ^ (-g - 1) - (-g) * (x + 1) ^ (-g - 1))) x :=
    hmulraw.congr_of_eventuallyEq
      (Filter.EventuallyEq.of_eq (funext fun y => by simp [psi]))
  rw [hpsi.deriv]
  have ha : 0 < x ^ g := Real.rpow_pos_of_pos hx g
  have hb : 0 < (x + 1) ^ g := Real.rpow_pos_of_pos hv g
  have hab : x ^ g < (x + 1) ^ g :=
    Real.rpow_lt_rpow hx.le (by linarith) hg
  have hden : (1 : ℝ) - x ^ g / (x + 1) ^ g ≠ 0 := by
    have hlt : x ^ g / (x + 1) ^ g < 1 := by
      rw [div_lt_one hb]
      exact hab
    exact (sub_pos.mpr hlt).ne'
  have hX1 : x ^ (-g - 1) = (x ^ g)⁻¹ / x := by
    have h := Real.rpow_sub_one hx.ne' (-g)
    rw [Real.rpow_neg hx.le g] at h
    exact h
  have hY1 : (x + 1) ^ (-g - 1) = ((x + 1) ^ g)⁻¹ / (x + 1) := by
    have h := Real.rpow_sub_one hvne (-g)
    rw [Real.rpow_neg hv.le g] at h
    exact h
  have hsne : x / (x + 1) ≠ 0 := (div_pos hx hv).ne'
  have hs_g : (x / (x + 1)) ^ g = x ^ g / (x + 1) ^ g :=
    Real.div_rpow hx.le hv.le g
  have hs_g1 : (x / (x + 1)) ^ (g + 1) =
      (x ^ g / (x + 1) ^ g) * (x / (x + 1)) := by
    rw [Real.rpow_add_one hsne g, hs_g]
  rw [hX1, hY1]
  unfold psi Bfun
  rw [Real.rpow_neg hx.le g, Real.rpow_neg hv.le g, hs_g, hs_g1]
  set a := x ^ g with ha_def
  set b := (x + 1) ^ g with hb_def
  have hdiff : b - a ≠ 0 := sub_ne_zero.mpr (ne_of_gt hab)
  field_simp
  ring

lemma psi_deriv_sign (g x : ℝ) (hg : 0 < g) (hx : 0 < x) :
    (0 < deriv (psi g) x ↔ g * Bfun g (x / (x + 1)) < 1) ∧
    (deriv (psi g) x = 0 ↔ g * Bfun g (x / (x + 1)) = 1) ∧
    (deriv (psi g) x < 0 ↔ 1 < g * Bfun g (x / (x + 1))) := by
  have hC : 0 < psi g x * (1 / x) :=
    mul_pos (psi_pos g x hg hx) (by positivity)
  have heq : deriv (psi g) x =
      (psi g x * (1 / x)) * (1 - g * Bfun g (x / (x + 1))) := by
    exact psi_deriv_eq g x hg hx
  refine ⟨?_, ?_, ?_⟩
  · rw [heq]
    constructor
    · intro h
      have h2 : 0 < 1 - g * Bfun g (x / (x + 1)) :=
        (mul_pos_iff_of_pos_left hC).mp h
      linarith
    · intro h
      apply (mul_pos_iff_of_pos_left hC).mpr
      linarith
  · rw [heq]
    constructor
    · intro h
      rcases mul_eq_zero.mp h with h1 | h1
      · exact absurd h1 hC.ne'
      · linarith
    · intro h
      have h2 : 1 - g * Bfun g (x / (x + 1)) = 0 := by linarith
      rw [h2, mul_zero]
  · rw [heq]
    constructor
    · intro h
      by_contra hcon
      have hcon2 : g * Bfun g (x / (x + 1)) ≤ 1 := le_of_not_gt hcon
      have h2 : (0 : ℝ) ≤ (psi g x * (1 / x)) * (1 - g * Bfun g (x / (x + 1))) :=
        mul_nonneg hC.le (by linarith)
      linarith
    · intro h
      exact mul_neg_of_pos_of_neg hC (by linarith)


lemma psi_differentiableAt_of_pos (g x : ℝ) (hx : 0 < x) :
    DifferentiableAt ℝ (psi g) x := by
  have hid : DifferentiableAt ℝ (fun y : ℝ => y) x := differentiableAt_id
  have h1 : DifferentiableAt ℝ (fun y : ℝ => y ^ (-g)) x :=
    Real.differentiableAt_rpow_const_of_ne (-g) (ne_of_gt hx)
  have h2 : DifferentiableAt ℝ (fun y : ℝ => (y + 1) ^ (-g)) x := by
    apply DifferentiableAt.rpow_const
    · exact hid.add_const 1
    · left
      exact ne_of_gt (by linarith : (0 : ℝ) < x + 1)
  exact hid.mul (h1.sub h2)

lemma psi_continuousOn_Icc_of_pos (g a b : ℝ) (ha : 0 < a) :
    ContinuousOn (psi g) (Set.Icc a b) := by
  intro x hx
  exact (psi_differentiableAt_of_pos g x (by linarith [hx.1] : (0 : ℝ) < x)).continuousAt.continuousWithinAt

lemma psi_differentiableOn_Ioo_of_pos (g a b : ℝ) (ha : 0 < a) :
    DifferentiableOn ℝ (psi g) (Set.Ioo a b) := by
  intro x hx
  exact (psi_differentiableAt_of_pos g x (by linarith [hx.1] : (0 : ℝ) < x)).differentiableWithinAt

lemma ratio_succ_mem_Ioo (x : ℝ) (hx : 0 < x) :
    x / (x + 1) ∈ Set.Ioo (0 : ℝ) 1 := by
  refine ⟨?_, ?_⟩
  · exact div_pos hx (by linarith)
  · rw [div_lt_one (by linarith : (0 : ℝ) < x + 1)]
    linarith

lemma ratio_succ_lt_ratio_succ {x y : ℝ} (hx : 0 < x) (hxy : x < y) :
    x / (x + 1) < y / (y + 1) := by
  have hx1 : (0 : ℝ) < x + 1 := by linarith
  have hy1 : (0 : ℝ) < y + 1 := by linarith
  rw [div_lt_div_iff₀ hx1 hy1]
  have e1 : x * (y + 1) = x * y + x := by ring
  have e2 : y * (x + 1) = x * y + y := by ring
  rw [e1, e2]
  linarith

lemma gammaSeq_succ_lt (k : ℕ) : gammaSeq (k + 1) < gammaSeq k := by
  have hk_nonneg : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  have hg : 0 < gammaSeq k := gammaSeq_pos k
  have heq : psi (gammaSeq k) ((k : ℝ) + 2) = psi (gammaSeq k) ((k : ℝ) + 1) :=
    (psi_step_eq_iff k (gammaSeq k) hg).mpr rfl
  have hab1 : (k : ℝ) + 1 < (k : ℝ) + 2 := by linarith
  have hfc1 : ContinuousOn (psi (gammaSeq k)) (Set.Icc ((k : ℝ) + 1) ((k : ℝ) + 2)) :=
    psi_continuousOn_Icc_of_pos _ _ _ (by linarith)
  have hfd1 : DifferentiableOn ℝ (psi (gammaSeq k)) (Set.Ioo ((k : ℝ) + 1) ((k : ℝ) + 2)) :=
    psi_differentiableOn_Ioo_of_pos _ _ _ (by linarith)
  obtain ⟨xi, hxi, hxi_eq⟩ :=
    exists_deriv_eq_slope (psi (gammaSeq k)) hab1 hfc1 hfd1
  have hxi_pos : 0 < xi := by linarith [hxi.1, hk_nonneg]
  have hderiv_xi : deriv (psi (gammaSeq k)) xi = 0 := by
    rw [hxi_eq]
    have hnum : psi (gammaSeq k) ((k : ℝ) + 2) - psi (gammaSeq k) ((k : ℝ) + 1) = 0 :=
      sub_eq_zero.mpr heq
    have hden : ((k : ℝ) + 2) - ((k : ℝ) + 1) = 1 := by ring
    rw [hnum, hden]
    simp
  have hB_xi : gammaSeq k * Bfun (gammaSeq k) (xi / (xi + 1)) = 1 :=
    (psi_deriv_sign (gammaSeq k) xi hg hxi_pos).2.1.mp hderiv_xi
  by_contra hnot
  have hnotlt : ¬ psi (gammaSeq k) (((k + 1 : ℕ) : ℝ) + 2) <
      psi (gammaSeq k) (((k + 1 : ℕ) : ℝ) + 1) := by
    intro hlt
    exact hnot ((psi_step_lt_iff (k + 1) (gammaSeq k) hg).mp hlt)
  have hcast1 : (((k + 1 : ℕ) : ℝ) + 1) = (k : ℝ) + 2 := by push_cast; ring
  have hcast2 : (((k + 1 : ℕ) : ℝ) + 2) = (k : ℝ) + 3 := by push_cast; ring
  have hle : psi (gammaSeq k) ((k : ℝ) + 2) ≤ psi (gammaSeq k) ((k : ℝ) + 3) := by
    have h := le_of_not_gt hnotlt
    rw [hcast1, hcast2] at h
    exact h
  have hab2 : (k : ℝ) + 2 < (k : ℝ) + 3 := by linarith
  have hfc2 : ContinuousOn (psi (gammaSeq k)) (Set.Icc ((k : ℝ) + 2) ((k : ℝ) + 3)) :=
    psi_continuousOn_Icc_of_pos _ _ _ (by linarith)
  have hfd2 : DifferentiableOn ℝ (psi (gammaSeq k)) (Set.Ioo ((k : ℝ) + 2) ((k : ℝ) + 3)) :=
    psi_differentiableOn_Ioo_of_pos _ _ _ (by linarith)
  obtain ⟨eta, heta, heta_eq⟩ :=
    exists_deriv_eq_slope (psi (gammaSeq k)) hab2 hfc2 hfd2
  have heta_pos : 0 < eta := by linarith [heta.1, hk_nonneg]
  have hderiv_eta_nonneg : 0 ≤ deriv (psi (gammaSeq k)) eta := by
    rw [heta_eq]
    have hden2 : ((k : ℝ) + 3) - ((k : ℝ) + 2) = 1 := by ring
    rw [hden2, div_one]
    exact sub_nonneg.mpr hle
  have hB_eta_le : gammaSeq k * Bfun (gammaSeq k) (eta / (eta + 1)) ≤ 1 := by
    by_contra hgt
    push Not at hgt
    have hneg : deriv (psi (gammaSeq k)) eta < 0 :=
      (psi_deriv_sign (gammaSeq k) eta hg heta_pos).2.2.mpr hgt
    linarith
  have hxi_eta : xi < eta := by linarith [hxi.2, heta.1]
  have ht : xi / (xi + 1) < eta / (eta + 1) :=
    ratio_succ_lt_ratio_succ hxi_pos hxi_eta
  have hBlt : Bfun (gammaSeq k) (xi / (xi + 1)) < Bfun (gammaSeq k) (eta / (eta + 1)) :=
    Bfun_strictMono_s (gammaSeq k) hg (ratio_succ_mem_Ioo xi hxi_pos)
      (ratio_succ_mem_Ioo eta heta_pos) ht
  have hmul : gammaSeq k * Bfun (gammaSeq k) (xi / (xi + 1)) <
      gammaSeq k * Bfun (gammaSeq k) (eta / (eta + 1)) :=
    mul_lt_mul_of_pos_left hBlt hg
  rw [hB_xi] at hmul
  linarith

theorem gammaSeq_antitone : Antitone gammaSeq :=
  antitone_nat_of_succ_le fun k => le_of_lt (gammaSeq_succ_lt k)

lemma gammaSeq_le_of_le {i j : ℕ} (h : i ≤ j) : gammaSeq j ≤ gammaSeq i :=
  gammaSeq_antitone h


lemma step_increase_strict {k : ℕ} {g : ℝ} (hg : 0 < g) (h : g < gammaSeq k) :
    psi g ((k : ℝ) + 1) < psi g ((k : ℝ) + 2) := by
  have hnotlt : ¬ psi g ((k : ℝ) + 2) < psi g ((k : ℝ) + 1) := by
    rw [psi_step_lt_iff k g hg]
    exact not_lt.mpr h.le
  have hne : psi g ((k : ℝ) + 1) ≠ psi g ((k : ℝ) + 2) := by
    intro he
    have heq : gammaSeq k = g := (psi_step_eq_iff k g hg).mp he.symm
    linarith
  exact lt_of_le_of_ne (le_of_not_gt hnotlt) hne

lemma step_decrease_strict {k : ℕ} {g : ℝ} (hg : 0 < g) (h : gammaSeq k < g) :
    psi g ((k : ℝ) + 2) < psi g ((k : ℝ) + 1) :=
  (psi_step_lt_iff k g hg).mpr h

lemma step_increase_nat {k : ℕ} {g : ℝ} (hg : 0 < g) (h : g < gammaSeq k) :
    psi g (((k + 1 : ℕ) : ℝ)) < psi g (((k + 2 : ℕ) : ℝ)) := by
  have hh := step_increase_strict hg h
  push_cast
  exact hh

lemma step_decrease_nat {k : ℕ} {g : ℝ} (hg : 0 < g) (h : gammaSeq k < g) :
    psi g (((k + 2 : ℕ) : ℝ)) < psi g (((k + 1 : ℕ) : ℝ)) := by
  have hh := step_decrease_strict hg h
  push_cast
  exact hh

lemma gammaSeq_root (i : ℕ) :
    psi (gammaSeq i) (((i + 1 : ℕ) : ℝ))
      = psi (gammaSeq i) (((i + 2 : ℕ) : ℝ)) := by
  have h := (psi_step_eq_iff i (gammaSeq i) (gammaSeq_pos i)).mpr rfl
  push_cast
  exact h.symm

lemma psi_hasDerivAt (g x : ℝ) (hx : 0 < x) :
    HasDerivAt (psi g) ((1 - g) * x ^ (-g) - (1 + x * (1 - g)) * (x + 1) ^ (-g - 1)) x := by
  have hx1 : (0 : ℝ) < x + 1 := by linarith
  have h1 : HasDerivAt (fun y : ℝ => y ^ (-g)) ((-g) * x ^ (-g - 1)) x :=
    Real.hasDerivAt_rpow_const (Or.inl hx.ne')
  have h2 : HasDerivAt (fun y : ℝ => (y + 1) ^ (-g)) ((-g) * (x + 1) ^ (-g - 1)) x := by
    have hf : HasDerivAt (fun y : ℝ => y + 1) 1 x := by
      simpa using (hasDerivAt_id x).add_const (1 : ℝ)
    have h := hf.rpow_const (p := -g) (Or.inl hx1.ne')
    convert h using 1
    ring
  have hsub := h1.sub h2
  have hmul := (hasDerivAt_id x).mul hsub
  have hA : x ^ (-g) = x * x ^ (-g - 1) := by
    rw [show (-g : ℝ) = (-g - 1) + 1 by ring, Real.rpow_add_one hx.ne']
    ring
  have hB : (x + 1) ^ (-g) = (x + 1) * (x + 1) ^ (-g - 1) := by
    rw [show (-g : ℝ) = (-g - 1) + 1 by ring, Real.rpow_add_one hx1.ne']
    ring
  have hmul' : HasDerivAt (psi g)
      (1 * (((fun y : ℝ => y ^ (-g)) - (fun y : ℝ => (y + 1) ^ (-g))) x)
        + x * ((-g) * x ^ (-g - 1) - (-g) * (x + 1) ^ (-g - 1))) x := hmul
  refine hmul'.congr_deriv ?_
  simp only [Pi.sub_apply]
  rw [hA, hB]
  ring

lemma psi_deriv_formula (g x : ℝ) (hx : 0 < x) :
    deriv (psi g) x
      = (1 - g) * x ^ (-g) - (1 + x * (1 - g)) * (x + 1) ^ (-g - 1) :=
  (psi_hasDerivAt g x hx).deriv

lemma psi_deriv_neg_of_gt (g x : ℝ) (hg0 : 0 < g) (hg1 : g < 1) (hx : 0 < x)
    (hxg : (1 - g) / g < x) : deriv (psi g) x < 0 := by
  rw [psi_deriv_formula g x hx]
  suffices key : (1 - g) * x ^ (-g) < (1 + x * (1 - g)) * (x + 1) ^ (-g - 1) by
    linarith
  have hg1' : (0 : ℝ) < 1 - g := by linarith
  have hx1 : (0 : ℝ) < x + 1 := by linarith
  have hxg' : (1 - g) < x * g := by
    have h := hxg
    rw [div_lt_iff₀ hg0] at h
    exact h
  have hBern : (1 + 1 / x) ^ g ≤ 1 + g / x := by
    have hs : (-1 : ℝ) ≤ 1 / x := by
      have : (0 : ℝ) < 1 / x := by positivity
      linarith
    have h := rpow_one_add_le_one_add_mul_self (s := 1 / x) (p := g) hs hg0.le hg1.le
    simpa only [mul_one_div, div_eq_mul_inv, one_mul] using h
  have hinv : g / x < g * g / (1 - g) := by
    rw [div_lt_div_iff₀ hx hg1']
    have h := mul_lt_mul_of_pos_left hxg' hg0
    calc g * (1 - g) < g * (x * g) := h
      _ = g * g * x := by ring
  have hB : (x + 1) * (1 + g / x) < x + 1 / (1 - g) := by
    have heq1 : (x + 1) * (1 + g / x) = x + 1 + g + g / x := by
      field_simp
      ring
    have heq2 : (1 : ℝ) / (1 - g) = 1 + g + g * g / (1 - g) := by
      field_simp
      ring
    rw [heq1, heq2]
    linarith [hinv]
  have hC : (x + 1) * ((x + 1) / x) ^ g < x + 1 / (1 - g) := by
    have heq : (x + 1) / x = 1 + 1 / x := by
      rw [add_div, div_self hx.ne']
    rw [heq]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hBern hx1.le) hB
  have hposx : (0 : ℝ) < x ^ g := Real.rpow_pos_of_pos hx g
  have hC2 : (1 - g) * (x + 1) ^ (g + 1) < (1 + x * (1 - g)) * x ^ g := by
    have cpos : (0 : ℝ) < (1 - g) * x ^ g := mul_pos hg1' hposx
    have h := mul_lt_mul_of_pos_right hC cpos
    have heqL : (x + 1) * ((x + 1) / x) ^ g * ((1 - g) * x ^ g)
        = (1 - g) * (x + 1) ^ (g + 1) := by
      rw [Real.div_rpow hx1.le hx.le, Real.rpow_add_one hx1.ne']
      field_simp
    have heqR : (x + 1 / (1 - g)) * ((1 - g) * x ^ g) = (1 + x * (1 - g)) * x ^ g := by
      field_simp
      ring
    rw [heqL, heqR] at h
    exact h
  have hposx1 : (0 : ℝ) < (x + 1) ^ (g + 1) := Real.rpow_pos_of_pos hx1 _
  rw [show (-g - 1 : ℝ) = -(g + 1) by ring, Real.rpow_neg hx.le, Real.rpow_neg hx1.le]
  simp only [← div_eq_mul_inv]
  rw [div_lt_div_iff₀ hposx hposx1]
  exact hC2

lemma gammaSeq_lt_one_div (k : ℕ) : gammaSeq k < 1 / ((k : ℝ) + 2) := by
  have hgpos := gammaSeq_pos k
  have hg1 := gammaSeq_lt_one k
  have hroot : psi (gammaSeq k) ((k : ℝ) + 1) = psi (gammaSeq k) ((k : ℝ) + 2) := by
    have h := (psi_step_eq_iff k (gammaSeq k) hgpos).mpr rfl
    exact h.symm
  have hlt : ((k : ℝ) + 1) < (k : ℝ) + 2 := by linarith
  have hcont : ContinuousOn (psi (gammaSeq k))
      (Set.Icc ((k : ℝ) + 1) ((k : ℝ) + 2)) := by
    intro y hy
    have hypos : (0 : ℝ) < y := by
      have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      have h1 := hy.1
      linarith
    exact (psi_hasDerivAt _ y hypos).continuousAt.continuousWithinAt
  obtain ⟨xi, hxi, hxi0⟩ := exists_deriv_eq_zero hlt hcont hroot
  have hxi1 : (k : ℝ) + 1 < xi := hxi.1
  have hxipos : (0 : ℝ) < xi := by
    have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    linarith
  have hxile : xi ≤ (1 - gammaSeq k) / gammaSeq k := by
    by_contra hnot
    rw [not_le] at hnot
    have hneg := psi_deriv_neg_of_gt (gammaSeq k) xi hgpos hg1 hxipos hnot
    rw [hxi0] at hneg
    exact (lt_irrefl (0 : ℝ)) hneg
  have hlt2 : ((k : ℝ) + 1) * gammaSeq k < 1 - gammaSeq k := by
    have h := lt_of_lt_of_le hxi1 hxile
    rw [lt_div_iff₀ hgpos] at h
    exact h
  have hlt3 : ((k : ℝ) + 2) * gammaSeq k < 1 := by
    have heq : ((k : ℝ) + 2) * gammaSeq k
        = ((k : ℝ) + 1) * gammaSeq k + gammaSeq k := by ring
    rw [heq]
    linarith
  rw [lt_div_iff₀ (by positivity : (0 : ℝ) < (k : ℝ) + 2)]
  rw [mul_comm (gammaSeq k) ((k : ℝ) + 2)]
  exact hlt3

lemma gammaSeq_tendsto_zero :
    Filter.Tendsto gammaSeq Filter.atTop (nhds 0) := by
  have hbound : Filter.Tendsto (fun k : ℕ => 1 / ((k : ℝ) + 2))
      Filter.atTop (nhds 0) := by
    have htop : Filter.Tendsto (fun k : ℕ => (k : ℝ) + 2) Filter.atTop Filter.atTop :=
      Filter.tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop
    have h := tendsto_inv_atTop_zero.comp htop
    simpa only [Function.comp_def, one_div] using h
  exact squeeze_zero (fun k => (gammaSeq_pos k).le)
    (fun k => (gammaSeq_lt_one_div k).le) hbound

lemma psi_le_add_of_lt_steps_up (g : ℝ) : ∀ (d n : ℕ),
    (∀ m : ℕ, 1 ≤ m → m < n + d → psi g (m : ℝ) < psi g ((m + 1 : ℕ) : ℝ))
      → 1 ≤ n → psi g (n : ℝ) ≤ psi g ((n + d : ℕ) : ℝ) := by
  intro d
  induction d with
  | zero =>
    intro n _ _
    simp
  | succ d ih =>
    intro n hstep hn
    have ih' := ih n (fun m hm1 hm2 => hstep m hm1 (by omega)) hn
    have hlast := hstep (n + d) (by omega) (by omega)
    exact le_trans ih' hlast.le

lemma psi_le_add_of_le_steps_down (g : ℝ) : ∀ (d n : ℕ),
    (∀ m : ℕ, n ≤ m → m < n + d → psi g ((m + 1 : ℕ) : ℝ) ≤ psi g (m : ℝ))
      → psi g ((n + d : ℕ) : ℝ) ≤ psi g (n : ℝ) := by
  intro d
  induction d with
  | zero =>
    intro n _
    simp
  | succ d ih =>
    intro n hstep
    have ih' := ih n (fun m hm1 hm2 => hstep m hm1 (by omega))
    have hlast := hstep (n + d) (by omega) (by omega)
    exact le_trans hlast ih'

theorem statement_proof_body :
    ∃ γ : ℕ → ℝ,
      (∀ i : ℕ, ∃! g : ℝ, 0 < g ∧
        psi g ((i + 1 : ℕ) : ℝ) = psi g ((i + 2 : ℕ) : ℝ)) ∧
      (∀ i : ℕ, 0 < γ i ∧
        psi (γ i) ((i + 1 : ℕ) : ℝ) = psi (γ i) ((i + 2 : ℕ) : ℝ)) ∧
      (∀ i : ℕ, γ (i + 1) < γ i) ∧
      Filter.Tendsto γ Filter.atTop (nhds 0) ∧
      (∀ i : ℕ, ∀ g : ℝ, γ (i + 1) < g → g < γ i →
        (∀ n : ℕ, 1 ≤ n → n < i + 2 →
          psi g (n : ℝ) < psi g ((n + 1 : ℕ) : ℝ)) ∧
        (∀ n : ℕ, i + 2 ≤ n →
          psi g ((n + 1 : ℕ) : ℝ) ≤ psi g (n : ℝ)) ∧
        (∀ n : ℕ, 1 ≤ n →
          psi g (n : ℝ) ≤ psi g ((i + 2 : ℕ) : ℝ))) ∧
      (∀ g : ℝ, γ 0 < g → ∀ n : ℕ, 1 ≤ n →
        psi g ((n + 1 : ℕ) : ℝ) ≤ psi g (n : ℝ)) := by
  refine ⟨gammaSeq, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    refine ⟨gammaSeq i, ⟨gammaSeq_pos i, gammaSeq_root i⟩, ?_⟩
    intro g hg
    obtain ⟨hgpos, hgeq⟩ := hg
    have hgeq' : psi g ((i : ℝ) + 2) = psi g ((i : ℝ) + 1) := by
      push_cast at hgeq
      exact hgeq.symm
    exact ((psi_step_eq_iff i g hgpos).mp hgeq').symm
  · intro i
    exact ⟨gammaSeq_pos i, gammaSeq_root i⟩
  · intro i
    exact gammaSeq_succ_lt i
  · exact gammaSeq_tendsto_zero
  · intro i g hgt hlt
    have hgpos : 0 < g := lt_trans (gammaSeq_pos (i + 1)) hgt
    have hup : ∀ n : ℕ, 1 ≤ n → n < i + 2 →
        psi g (n : ℝ) < psi g ((n + 1 : ℕ) : ℝ) := by
      intro n hn1 hnlt
      obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
      have hk_le : k ≤ i := by omega
      have hanti : gammaSeq i ≤ gammaSeq k := gammaSeq_antitone hk_le
      have hgk : g < gammaSeq k := lt_of_lt_of_le hlt hanti
      exact step_increase_nat hgpos hgk
    have hdown : ∀ n : ℕ, i + 2 ≤ n →
        psi g ((n + 1 : ℕ) : ℝ) ≤ psi g (n : ℝ) := by
      intro n hn
      obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
      have hanti : gammaSeq k ≤ gammaSeq (i + 1) :=
        gammaSeq_antitone (by omega : i + 1 ≤ k)
      have hgk : gammaSeq k < g := lt_of_le_of_lt hanti hgt
      exact (step_decrease_nat hgpos hgk).le
    refine ⟨hup, hdown, ?_⟩
    intro n hn1
    by_cases hle : n ≤ i + 2
    · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hle
      rw [hd]
      apply psi_le_add_of_lt_steps_up g d n _ hn1
      intro m hm1 hmlt
      obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
      have hk_le : k ≤ i := by omega
      have hanti : gammaSeq i ≤ gammaSeq k := gammaSeq_antitone hk_le
      have hgk : g < gammaSeq k := lt_of_lt_of_le hlt hanti
      exact step_increase_nat hgpos hgk
    · have hge : i + 2 ≤ n := by omega
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hge
      rw [hd]
      apply psi_le_add_of_le_steps_down g d (i + 2)
      intro m hmge hmlt
      obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
      have hanti : gammaSeq k ≤ gammaSeq (i + 1) :=
        gammaSeq_antitone (by omega : i + 1 ≤ k)
      have hgk : gammaSeq k < g := lt_of_le_of_lt hanti hgt
      exact (step_decrease_nat hgpos hgk).le
  · intro g hg n hn1
    have hgpos : 0 < g := lt_trans (gammaSeq_pos 0) hg
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    have hanti : gammaSeq k ≤ gammaSeq 0 :=
      gammaSeq_antitone (Nat.zero_le k)
    have hgk : gammaSeq k < g := lt_of_le_of_lt hanti hg
    exact (step_decrease_nat hgpos hgk).le


theorem proof : type_of% @Bio.luria_delbruck_dsd_threshold.statement :=
  statement_proof_body

end Bio.luria_delbruck_dsd_threshold
