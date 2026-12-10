import Mathlib
import Statements.«nimfa-sis-decay-complete-graph-bound»

namespace Bio.nimfa_sis_decay_complete_graph_bound

open Topology Filter

lemma right_eventually_gt_of_deriv_pos {f : ℝ → ℝ} {L t0 : ℝ} (ht0 : 0 ≤ t0)
    (hd : HasDerivWithinAt f L (Set.Ici 0) t0) (hL : 0 < L) :
    ∀ᶠ s in 𝓝[>] t0, f t0 < f s := by
  have hsub : Set.Ioi t0 ⊆ Set.Ici (0 : ℝ) := fun s hs => le_trans ht0 (le_of_lt hs)
  have hdio := hd.mono hsub
  have htend : Tendsto (slope f t0) (𝓝[>] t0) (𝓝 L) :=
    (hasDerivWithinAt_iff_tendsto_slope' (by simp)).mp hdio
  have hev : ∀ᶠ s in 𝓝[>] t0, 0 < slope f t0 s := htend (Ioi_mem_nhds hL)
  filter_upwards [hev, self_mem_nhdsWithin] with s hslope hs
  have hst : t0 < s := hs
  rw [slope_def_field] at hslope
  have hden : 0 < s - t0 := sub_pos.mpr hst
  rcases (div_pos_iff.mp hslope) with h | h
  · linarith [h.1]
  · linarith [h.2]

lemma right_eventually_lt_of_deriv_neg {f : ℝ → ℝ} {L t0 : ℝ} (ht0 : 0 ≤ t0)
    (hd : HasDerivWithinAt f L (Set.Ici 0) t0) (hL : L < 0) :
    ∀ᶠ s in 𝓝[>] t0, f s < f t0 := by
  have hsub : Set.Ioi t0 ⊆ Set.Ici (0 : ℝ) := fun s hs => le_trans ht0 (le_of_lt hs)
  have hdio := hd.mono hsub
  have htend : Tendsto (slope f t0) (𝓝[>] t0) (𝓝 L) :=
    (hasDerivWithinAt_iff_tendsto_slope' (by simp)).mp hdio
  have hev : ∀ᶠ s in 𝓝[>] t0, slope f t0 s < 0 := htend (Iio_mem_nhds hL)
  filter_upwards [hev, self_mem_nhdsWithin] with s hslope hs
  have hst : t0 < s := hs
  rw [slope_def_field] at hslope
  have hden : 0 < s - t0 := sub_pos.mpr hst
  rcases (div_neg_iff.mp hslope) with h | h
  · linarith [h.2]
  · linarith [h.1]

lemma exists_Ioc_forall_of_eventually_gt {P : ℝ → Prop} {t0 T : ℝ}
    (h : ∀ᶠ u in 𝓝[>] t0, P u) (hT : t0 < T) :
    ∃ s, t0 < s ∧ s ≤ T ∧ ∀ u, t0 < u → u ≤ s → P u := by
  have hmem : {u | P u} ∈ 𝓝[Set.Ioi t0] t0 := h
  rw [Metric.mem_nhdsWithin_iff] at hmem
  obtain ⟨ε, hε, hsub⟩ := hmem
  set δ := min ε (T - t0) with hδdef
  have hδpos : 0 < δ := lt_min hε (sub_pos.mpr hT)
  have hδε : δ ≤ ε := min_le_left _ _
  have hδT : δ ≤ T - t0 := min_le_right _ _
  refine ⟨t0 + δ / 2, by linarith, by linarith, ?_⟩
  intro u hu1 hu2
  apply hsub
  constructor
  · rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr hu1)]
    linarith
  · exact hu1

lemma upper_barrier {f F : ℝ → ℝ}
    (hf : ∀ t, 0 ≤ t → HasDerivWithinAt f (F t) (Set.Ici 0) t)
    (hf0 : f 0 ≤ 1)
    (hF : ∀ t, 0 ≤ t → f t = 1 → F t < 0)
    {T : ℝ} (hT : 0 ≤ T) : f T ≤ 1 := by
  by_contra hgt
  push Not at hgt
  set S : Set ℝ := {s | s ∈ Set.Icc 0 T ∧ f s ≤ 1} with hSdef
  have h0S : (0 : ℝ) ∈ S := ⟨⟨le_rfl, hT⟩, hf0⟩
  have hSne : S.Nonempty := ⟨0, h0S⟩
  have hSbdd : BddAbove S := ⟨T, fun s hs => hs.1.2⟩
  set t0 := sSup S with ht0def
  have ht0_leT : t0 ≤ T := csSup_le hSne (fun s hs => hs.1.2)
  have ht0_ge0 : 0 ≤ t0 := le_csSup hSbdd h0S
  have hclosure : t0 ∈ closure S := csSup_mem_closure hSne hSbdd
  obtain ⟨u, huS, hu_lim⟩ := mem_closure_iff_seq_limit.mp hclosure
  have hu_Ici : ∀ᶠ n in atTop, u n ∈ Set.Ici (0 : ℝ) :=
    Filter.Eventually.of_forall (fun n => (huS n).1.1)
  have hu_limIci : Tendsto u atTop (𝓝[Set.Ici 0] t0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within u hu_lim hu_Ici
  have hcont := (hf t0 ht0_ge0).continuousWithinAt
  have hfu_lim : Tendsto (f ∘ u) atTop (𝓝 (f t0)) := Tendsto.comp hcont hu_limIci
  have hf_t0_le : f t0 ≤ 1 := le_of_tendsto' hfu_lim (fun n => (huS n).2)
  have ht0_ltT : t0 < T := by
    rcases lt_or_eq_of_le ht0_leT with h | h
    · exact h
    · rw [h] at hf_t0_le
      linarith
  have hcontra : ∀ s, t0 < s → s ≤ T → f s ≤ 1 → False := by
    intro s hs1 hs2 hs3
    have hsS : s ∈ S := ⟨⟨le_trans ht0_ge0 (le_of_lt hs1), hs2⟩, hs3⟩
    have hs_le : s ≤ t0 := le_csSup hSbdd hsS
    linarith
  rcases lt_or_eq_of_le hf_t0_le with hlt | heq
  · have hsub : Set.Ioi t0 ⊆ Set.Ici (0 : ℝ) := fun s hs => le_trans ht0_ge0 (le_of_lt hs)
    have hcontIoi : Tendsto f (𝓝[>] t0) (𝓝 (f t0)) :=
      (hf t0 ht0_ge0).continuousWithinAt.mono hsub
    have hev : ∀ᶠ s in 𝓝[>] t0, f s < 1 := hcontIoi (Iio_mem_nhds hlt)
    obtain ⟨s, hs1, hs2, hs3⟩ := exists_Ioc_forall_of_eventually_gt hev ht0_ltT
    exact hcontra s hs1 hs2 (le_of_lt (hs3 s hs1 le_rfl))
  · have hneg := hF t0 ht0_ge0 heq
    have hev := right_eventually_lt_of_deriv_neg ht0_ge0 (hf t0 ht0_ge0) hneg
    obtain ⟨s, hs1, hs2, hs3⟩ := exists_Ioc_forall_of_eventually_gt hev ht0_ltT
    have hslt : f s < 1 := by
      have h := hs3 s hs1 le_rfl
      rw [heq] at h
      exact h
    exact hcontra s hs1 hs2 (le_of_lt hslt)

lemma monotoneOn_exp_mul {u v : ℝ → ℝ} {c : ℝ}
    (hu : ∀ t, 0 ≤ t → HasDerivWithinAt u (-u t + c * (1 - u t) * v t) (Set.Ici 0) t)
    (hc : 0 ≤ c)
    {D : Set ℝ} (hD : Convex ℝ D) (hDsub : D ⊆ Set.Ici (0 : ℝ))
    (hgood : ∀ t ∈ D, 0 ≤ v t ∧ u t ≤ 1) :
    MonotoneOn (fun t => Real.exp t * u t) D := by
  have hgderiv : ∀ t, 0 ≤ t →
      HasDerivWithinAt (fun t => Real.exp t * u t)
        (Real.exp t * (c * (1 - u t) * v t)) (Set.Ici 0) t := by
    intro t ht
    have hmul := HasDerivWithinAt.fun_mul (Real.hasDerivAt_exp t).hasDerivWithinAt (hu t ht)
    have heq : Real.exp t * (c * (1 - u t) * v t)
        = Real.exp t * u t + Real.exp t * (-u t + c * (1 - u t) * v t) := by ring
    rw [heq]
    exact hmul
  apply monotoneOn_of_hasDerivWithinAt_nonneg hD
  · intro t htD
    exact (hgderiv t (hDsub htD)).continuousWithinAt.mono hDsub
  · intro t htint
    have htD : t ∈ D := interior_subset htint
    exact (hgderiv t (hDsub htD)).mono (interior_subset.trans hDsub)
  · intro t htint
    have htD : t ∈ D := interior_subset htint
    have hg := hgood t htD
    have h1 : 0 ≤ c * (1 - u t) * v t :=
      mul_nonneg (mul_nonneg hc (sub_nonneg.mpr hg.2)) hg.1
    exact mul_nonneg (Real.exp_pos t).le h1

lemma lt_one_of_antitone_exp {u v : ℝ → ℝ} {c : ℝ}
    (hu : ∀ t, 0 ≤ t → HasDerivWithinAt u (-u t + c * (1 - u t) * v t) (Set.Ici 0) t)
    (hc : 0 ≤ c) (hu0 : u 0 = 1)
    (huv : ∀ t, 0 ≤ t → 0 ≤ u t ∧ u t ≤ 1 ∧ 0 ≤ v t ∧ v t ≤ 1) :
    ∀ t, 0 < t → u t < 1 := by
  set lam : ℝ := c / (1 + c) with hlamdef
  have h1c : 0 < 1 + c := by linarith
  have h1cne : (1 + c) ≠ 0 := ne_of_gt h1c
  have hlam_eq : (1 + c) * lam = c := by
    rw [hlamdef, mul_comm (1 + c) (c / (1 + c)), div_mul_cancel₀ c h1cne]
  have hlam_lt : lam < 1 := by
    rw [hlamdef]
    exact (div_lt_one h1c).mpr (by linarith)
  have hphi_deriv : ∀ t, 0 ≤ t →
      HasDerivWithinAt (fun t => Real.exp ((1 + c) * t) * (u t - lam))
        (Real.exp ((1 + c) * t) * (c * (1 - u t) * (v t - 1))) (Set.Ici 0) t := by
    intro t ht
    have hlin : HasDerivAt (fun t => (1 + c) * t) (1 + c) t := by
      simpa using (hasDerivAt_id t).const_mul (1 + c)
    have hexpAt : HasDerivAt (fun t => Real.exp ((1 + c) * t))
        (Real.exp ((1 + c) * t) * (1 + c)) t := hlin.exp
    have hsub := (hu t ht).sub_const lam
    have hmul := HasDerivWithinAt.fun_mul hexpAt.hasDerivWithinAt hsub
    have heq : Real.exp ((1 + c) * t) * (c * (1 - u t) * (v t - 1))
        = Real.exp ((1 + c) * t) * (1 + c) * (u t - lam)
          + Real.exp ((1 + c) * t) * (-u t + c * (1 - u t) * v t) := by
      linear_combination Real.exp ((1 + c) * t) * hlam_eq
    rw [heq]
    exact hmul
  have hanti : AntitoneOn (fun t => Real.exp ((1 + c) * t) * (u t - lam)) (Set.Ici 0) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0)
    · intro t ht
      exact (hphi_deriv t ht).continuousWithinAt
    · intro t htint
      have ht0 : 0 ≤ t := interior_subset htint
      exact (hphi_deriv t ht0).mono interior_subset
    · intro t htint
      have ht0 : 0 ≤ t := interior_subset htint
      have hb := huv t ht0
      have h1 : c * (1 - u t) * (v t - 1) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos
          (mul_nonneg hc (sub_nonneg.mpr hb.2.1)) (sub_nonpos.mpr hb.2.2.2)
      exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le h1
  intro t ht
  have hle0 := hanti (show (0 : ℝ) ∈ Set.Ici 0 from by simp)
    (show t ∈ Set.Ici (0 : ℝ) from le_of_lt ht) (le_of_lt ht)
  have hphi0 : Real.exp ((1 + c) * (0 : ℝ)) * (u 0 - lam) = 1 - lam := by
    simp [hu0]
  dsimp only at hle0
  rw [hphi0] at hle0
  have hEpos : 0 < Real.exp ((1 + c) * t) := Real.exp_pos _
  have hEgt1 : 1 < Real.exp ((1 + c) * t) :=
    Real.one_lt_exp_iff.mpr (mul_pos h1c ht)
  have hdiv_lt : (1 - lam) / Real.exp ((1 + c) * t) < 1 - lam :=
    div_lt_self (sub_pos.mpr hlam_lt) hEgt1
  have hle : u t - lam ≤ (1 - lam) / Real.exp ((1 + c) * t) := by
    rw [le_div_iff₀ hEpos]
    rw [mul_comm]
    exact hle0
  linarith

theorem box_bounds (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) (x y : ℝ → ℝ)
    (hx0 : x 0 = 1) (hy0 : y 0 = 1)
    (hx : ∀ t, 0 ≤ t → HasDerivWithinAt x
      (-x t + (1 / Real.sqrt ((a : ℝ) * (b : ℝ))) * (1 - x t) * (b : ℝ) * y t)
      (Set.Ici 0) t)
    (hy : ∀ t, 0 ≤ t → HasDerivWithinAt y
      (-y t + (1 / Real.sqrt ((a : ℝ) * (b : ℝ))) * (1 - y t) * (a : ℝ) * x t)
      (Set.Ici 0) t) :
    (∀ t, 0 ≤ t → 0 ≤ x t ∧ x t ≤ 1 ∧ 0 ≤ y t ∧ y t ≤ 1) ∧
    (∀ t, 0 < t → 0 < x t ∧ x t < 1 ∧ 0 < y t ∧ y t < 1) := by
  set tau : ℝ := 1 / Real.sqrt ((a : ℝ) * (b : ℝ)) with htaudef
  have hA1 : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
  have hB1 : (1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
  have hApos : 0 < (a : ℝ) := by linarith
  have hBpos : 0 < (b : ℝ) := by linarith
  have htaupos : 0 < tau := by
    rw [htaudef]
    exact div_pos one_pos (Real.sqrt_pos.mpr (mul_pos hApos hBpos))
  have hcBnn : 0 ≤ tau * (b : ℝ) := mul_nonneg htaupos.le hBpos.le
  have hcAnn : 0 ≤ tau * (a : ℝ) := mul_nonneg htaupos.le hApos.le
  have hx_form : ∀ t, 0 ≤ t → HasDerivWithinAt x
      (-x t + (tau * (b : ℝ)) * (1 - x t) * y t) (Set.Ici 0) t := by
    intro t ht
    have heq : -x t + (tau * (b : ℝ)) * (1 - x t) * y t
        = -x t + tau * (1 - x t) * (b : ℝ) * y t := by ring
    rw [heq]
    exact hx t ht
  have hy_form : ∀ t, 0 ≤ t → HasDerivWithinAt y
      (-y t + (tau * (a : ℝ)) * (1 - y t) * x t) (Set.Ici 0) t := by
    intro t ht
    have heq : -y t + (tau * (a : ℝ)) * (1 - y t) * x t
        = -y t + tau * (1 - y t) * (a : ℝ) * x t := by ring
    rw [heq]
    exact hy t ht
  have hx_up : ∀ t, 0 ≤ t → x t ≤ 1 := by
    intro t ht
    refine upper_barrier hx (by rw [hx0]) ?_ ht
    intro s hs hxs
    rw [hxs]
    simp
  have hy_up : ∀ t, 0 ≤ t → y t ≤ 1 := by
    intro t ht
    refine upper_barrier hy (by rw [hy0]) ?_ ht
    intro s hs hys
    rw [hys]
    simp
  have hlower : ∀ t, 0 ≤ t → 0 ≤ x t ∧ 0 ≤ y t := by
    intro T hT
    by_contra hbad
    set S : Set ℝ := {s | s ∈ Set.Icc 0 T ∧
      ∀ u, 0 ≤ u → u ≤ s → 0 ≤ x u ∧ 0 ≤ y u} with hSdef
    have h0S : (0 : ℝ) ∈ S := by
      refine ⟨⟨le_rfl, hT⟩, ?_⟩
      intro u hu0 hus
      have hu_eq : u = 0 := le_antisymm hus hu0
      subst hu_eq
      rw [hx0, hy0]
      exact ⟨one_pos.le, one_pos.le⟩
    have hSne : S.Nonempty := ⟨0, h0S⟩
    have hSbdd : BddAbove S := ⟨T, fun s hs => hs.1.2⟩
    set t0 := sSup S with ht0def
    have ht0_leT : t0 ≤ T := csSup_le hSne (fun s hs => hs.1.2)
    have ht0_ge0 : 0 ≤ t0 := le_csSup hSbdd h0S
    have hgood_lt : ∀ u, 0 ≤ u → u < t0 → 0 ≤ x u ∧ 0 ≤ y u := by
      intro u hu0 hu_lt
      obtain ⟨s, hsS, hus⟩ := exists_lt_of_lt_csSup hSne hu_lt
      exact hsS.2 u hu0 (le_of_lt hus)
    have hclosure : t0 ∈ closure S := csSup_mem_closure hSne hSbdd
    obtain ⟨w, hwS, hw_lim⟩ := mem_closure_iff_seq_limit.mp hclosure
    have hw_Ici : ∀ᶠ n in atTop, w n ∈ Set.Ici (0 : ℝ) :=
      Filter.Eventually.of_forall (fun n => (hwS n).1.1)
    have hw_limIci : Tendsto w atTop (𝓝[Set.Ici 0] t0) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within w hw_lim hw_Ici
    have hx_t0_ge : 0 ≤ x t0 := by
      have hlim : Tendsto (x ∘ w) atTop (𝓝 (x t0)) :=
        Tendsto.comp (hx t0 ht0_ge0).continuousWithinAt hw_limIci
      exact ge_of_tendsto' hlim
        (fun n => ((hwS n).2 (w n) (hwS n).1.1 le_rfl).1)
    have hy_t0_ge : 0 ≤ y t0 := by
      have hlim : Tendsto (y ∘ w) atTop (𝓝 (y t0)) :=
        Tendsto.comp (hy t0 ht0_ge0).continuousWithinAt hw_limIci
      exact ge_of_tendsto' hlim
        (fun n => ((hwS n).2 (w n) (hwS n).1.1 le_rfl).2)
    have hgood_le : ∀ u, 0 ≤ u → u ≤ t0 → 0 ≤ x u ∧ 0 ≤ y u := by
      intro u hu0 hu_le
      rcases lt_or_eq_of_le hu_le with h | h
      · exact hgood_lt u hu0 h
      · rw [h]
        exact ⟨hx_t0_ge, hy_t0_ge⟩
    have ht0_ltT : t0 < T := by
      apply lt_of_le_of_ne ht0_leT
      intro h
      exact hbad (hgood_le T hT h.symm.le)
    have hext_contra : (∀ᶠ u in 𝓝[>] t0, 0 < x u ∧ 0 < y u) → False := by
      intro hev
      obtain ⟨s, hs1, hs2, hs3⟩ := exists_Ioc_forall_of_eventually_gt hev ht0_ltT
      have hsS : s ∈ S := by
        refine ⟨⟨le_trans ht0_ge0 hs1.le, hs2⟩, ?_⟩
        intro u hu0 hus
        by_cases h : u ≤ t0
        · exact hgood_le u hu0 h
        · have hpos := hs3 u (not_le.mp h) hus
          exact ⟨hpos.1.le, hpos.2.le⟩
      have hs_le : s ≤ t0 := le_csSup hSbdd hsS
      linarith
    have hcorner_contra : x t0 = 0 ∧ y t0 = 0 → False := by
      rintro ⟨hxz, hyz⟩
      have hmono := monotoneOn_exp_mul hx_form hcBnn (convex_Icc 0 t0)
        (fun s hs => hs.1)
        (fun s hs => ⟨(hgood_le s hs.1 hs.2).2, hx_up s hs.1⟩)
      have hle := hmono (show (0 : ℝ) ∈ Set.Icc 0 t0 from ⟨le_rfl, ht0_ge0⟩)
        (show t0 ∈ Set.Icc (0 : ℝ) t0 from ⟨ht0_ge0, le_rfl⟩) ht0_ge0
      simp only [hx0, hxz, Real.exp_zero, one_mul, mul_zero] at hle
      norm_num at hle
    have hIoi_sub : Set.Ioi t0 ⊆ Set.Ici (0 : ℝ) :=
      fun s hs => le_trans ht0_ge0 hs.le
    by_cases hxpos : 0 < x t0
    · by_cases hypos : 0 < y t0
      · apply hext_contra
        have hxcont : Tendsto x (𝓝[>] t0) (𝓝 (x t0)) :=
          (hx t0 ht0_ge0).continuousWithinAt.mono hIoi_sub
        have hycont : Tendsto y (𝓝[>] t0) (𝓝 (y t0)) :=
          (hy t0 ht0_ge0).continuousWithinAt.mono hIoi_sub
        filter_upwards [hxcont (Ioi_mem_nhds hxpos), hycont (Ioi_mem_nhds hypos)]
          with s hs1 hs2
        exact ⟨hs1, hs2⟩
      · have hyz : y t0 = 0 := le_antisymm (le_of_not_gt hypos) hy_t0_ge
        apply hext_contra
        have hderiv_pos : 0 < -y t0 + tau * (1 - y t0) * (a : ℝ) * x t0 := by
          have heq : -y t0 + tau * (1 - y t0) * (a : ℝ) * x t0
              = tau * (a : ℝ) * x t0 := by
            rw [hyz]
            ring
          rw [heq]
          exact mul_pos (mul_pos htaupos hApos) hxpos
        have hyev := right_eventually_gt_of_deriv_pos ht0_ge0 (hy t0 ht0_ge0) hderiv_pos
        have hxcont : Tendsto x (𝓝[>] t0) (𝓝 (x t0)) :=
          (hx t0 ht0_ge0).continuousWithinAt.mono hIoi_sub
        filter_upwards [hxcont (Ioi_mem_nhds hxpos), hyev] with s hs1 hs2
        rw [hyz] at hs2
        exact ⟨hs1, hs2⟩
    · have hxz : x t0 = 0 := le_antisymm (le_of_not_gt hxpos) hx_t0_ge
      by_cases hypos : 0 < y t0
      · apply hext_contra
        have hderiv_pos : 0 < -x t0 + tau * (1 - x t0) * (b : ℝ) * y t0 := by
          have heq : -x t0 + tau * (1 - x t0) * (b : ℝ) * y t0
              = tau * (b : ℝ) * y t0 := by
            rw [hxz]
            ring
          rw [heq]
          exact mul_pos (mul_pos htaupos hBpos) hypos
        have hxev := right_eventually_gt_of_deriv_pos ht0_ge0 (hx t0 ht0_ge0) hderiv_pos
        have hycont : Tendsto y (𝓝[>] t0) (𝓝 (y t0)) :=
          (hy t0 ht0_ge0).continuousWithinAt.mono hIoi_sub
        filter_upwards [hxev, hycont (Ioi_mem_nhds hypos)] with s hs1 hs2
        rw [hxz] at hs1
        exact ⟨hs1, hs2⟩
      · have hyz : y t0 = 0 := le_antisymm (le_of_not_gt hypos) hy_t0_ge
        exact hcorner_contra ⟨hxz, hyz⟩
  have hx_nonneg : ∀ t, 0 ≤ t → 0 ≤ x t ∧ x t ≤ 1 ∧ 0 ≤ y t ∧ y t ≤ 1 :=
    fun t ht => ⟨(hlower t ht).1, hx_up t ht, (hlower t ht).2, hy_up t ht⟩
  have hx_mono_global : MonotoneOn (fun t => Real.exp t * x t) (Set.Ici 0) :=
    monotoneOn_exp_mul hx_form hcBnn (convex_Ici 0) (Set.Subset.refl _)
      (fun s hs => ⟨(hlower s hs).2, hx_up s hs⟩)
  have hy_mono_global : MonotoneOn (fun t => Real.exp t * y t) (Set.Ici 0) :=
    monotoneOn_exp_mul hy_form hcAnn (convex_Ici 0) (Set.Subset.refl _)
      (fun s hs => ⟨(hlower s hs).1, hy_up s hs⟩)
  have hx_pos_strict : ∀ t, 0 < t → 0 < x t := by
    intro t ht
    have hle := hx_mono_global (show (0 : ℝ) ∈ Set.Ici 0 from by simp)
      (show t ∈ Set.Ici (0 : ℝ) from le_of_lt ht) (le_of_lt ht)
    simp only [hx0, Real.exp_zero, one_mul] at hle
    by_contra hnot
    push Not at hnot
    have hnonpos : Real.exp t * x t ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos t).le hnot
    linarith
  have hy_pos_strict : ∀ t, 0 < t → 0 < y t := by
    intro t ht
    have hle := hy_mono_global (show (0 : ℝ) ∈ Set.Ici 0 from by simp)
      (show t ∈ Set.Ici (0 : ℝ) from le_of_lt ht) (le_of_lt ht)
    simp only [hy0, Real.exp_zero, one_mul] at hle
    by_contra hnot
    push Not at hnot
    have hnonpos : Real.exp t * y t ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos t).le hnot
    linarith
  have hx_lt_strict : ∀ t, 0 < t → x t < 1 :=
    lt_one_of_antitone_exp hx_form hcBnn hx0
      (fun t ht => ⟨(hlower t ht).1, hx_up t ht, (hlower t ht).2, hy_up t ht⟩)
  have hy_lt_strict : ∀ t, 0 < t → y t < 1 :=
    lt_one_of_antitone_exp hy_form hcAnn hy0
      (fun t ht => ⟨(hlower t ht).2, hy_up t ht, (hlower t ht).1, hx_up t ht⟩)
  exact ⟨hx_nonneg,
    fun t ht => ⟨hx_pos_strict t ht, hx_lt_strict t ht,
      hy_pos_strict t ht, hy_lt_strict t ht⟩⟩


theorem tau_pos (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) (x y : ℝ → ℝ)
    (hx0 : x 0 = 1) (hy0 : y 0 = 1)
    (hx : ∀ t : ℝ, 0 ≤ t → HasDerivWithinAt x
      (-x t + (1 / Real.sqrt ((a : ℝ) * (b : ℝ))) * (1 - x t) * (b : ℝ) * y t)
      (Set.Ici 0) t)
    (hy : ∀ t : ℝ, 0 ≤ t → HasDerivWithinAt y
      (-y t + (1 / Real.sqrt ((a : ℝ) * (b : ℝ))) * (1 - y t) * (a : ℝ) * x t)
      (Set.Ici 0) t) :
    0 < 1 / Real.sqrt ((a : ℝ) * (b : ℝ)) := by
  have hA1 : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
  have hB1 : (1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
  have hA0 : (0 : ℝ) < (a : ℝ) := lt_of_lt_of_le zero_lt_one hA1
  have hB0 : (0 : ℝ) < (b : ℝ) := lt_of_lt_of_le zero_lt_one hB1
  exact one_div_pos.mpr (Real.sqrt_pos.mpr (mul_pos hA0 hB0))

theorem tau_sq (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) (x y : ℝ → ℝ)
    (hx0 : x 0 = 1) (hy0 : y 0 = 1)
    (hx : ∀ t : ℝ, 0 ≤ t → HasDerivWithinAt x
      (-x t + (1 / Real.sqrt ((a : ℝ) * (b : ℝ))) * (1 - x t) * (b : ℝ) * y t)
      (Set.Ici 0) t)
    (hy : ∀ t : ℝ, 0 ≤ t → HasDerivWithinAt y
      (-y t + (1 / Real.sqrt ((a : ℝ) * (b : ℝ))) * (1 - y t) * (a : ℝ) * x t)
      (Set.Ici 0) t) :
    (1 / Real.sqrt ((a : ℝ) * (b : ℝ)))^2 * ((a : ℝ) * (b : ℝ)) = 1 := by
  have hA1 : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
  have hB1 : (1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
  have hA0 : (0 : ℝ) < (a : ℝ) := lt_of_lt_of_le zero_lt_one hA1
  have hB0 : (0 : ℝ) < (b : ℝ) := lt_of_lt_of_le zero_lt_one hB1
  have hAB : (0 : ℝ) < (a : ℝ) * (b : ℝ) := mul_pos hA0 hB0
  have hsq : (Real.sqrt ((a : ℝ) * (b : ℝ)))^2 = (a : ℝ) * (b : ℝ) :=
    Real.sq_sqrt (le_of_lt hAB)
  have h1 : (1 / Real.sqrt ((a : ℝ) * (b : ℝ)))^2 = ((a : ℝ) * (b : ℝ))⁻¹ := by
    rw [one_div, inv_pow, hsq]
  rw [h1]
  exact inv_mul_cancel₀ (ne_of_gt hAB)

theorem alpha_mul (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) (x y : ℝ → ℝ)
    (hx0 : x 0 = 1) (hy0 : y 0 = 1)
    (hx : ∀ t : ℝ, 0 ≤ t → HasDerivWithinAt x
      (-x t + (1 / Real.sqrt ((a : ℝ) * (b : ℝ))) * (1 - x t) * (b : ℝ) * y t)
      (Set.Ici 0) t)
    (hy : ∀ t : ℝ, 0 ≤ t → HasDerivWithinAt y
      (-y t + (1 / Real.sqrt ((a : ℝ) * (b : ℝ))) * (1 - y t) * (a : ℝ) * x t)
      (Set.Ici 0) t) :
    (Real.sqrt (a : ℝ) / (Real.sqrt (a : ℝ) + Real.sqrt (b : ℝ))) * (b : ℝ)
      * (1 / Real.sqrt ((a : ℝ) * (b : ℝ)))
      = Real.sqrt (b : ℝ) / (Real.sqrt (a : ℝ) + Real.sqrt (b : ℝ)) := by
  have hA1 : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
  have hB1 : (1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
  have hA0 : (0 : ℝ) < (a : ℝ) := lt_of_lt_of_le zero_lt_one hA1
  have hB0 : (0 : ℝ) < (b : ℝ) := lt_of_lt_of_le zero_lt_one hB1
  have hp0 : Real.sqrt (a : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hA0)
  have hq0 : Real.sqrt (b : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hB0)
  have hSpos : (0 : ℝ) < Real.sqrt (a : ℝ) + Real.sqrt (b : ℝ) :=
    add_pos (Real.sqrt_pos.mpr hA0) (Real.sqrt_pos.mpr hB0)
  have hS0 : Real.sqrt (a : ℝ) + Real.sqrt (b : ℝ) ≠ 0 := ne_of_gt hSpos
  have hq2 : (Real.sqrt (b : ℝ))^2 = (b : ℝ) := Real.sq_sqrt (le_of_lt hB0)
  have hsqrt : Real.sqrt ((a : ℝ) * (b : ℝ))
      = Real.sqrt (a : ℝ) * Real.sqrt (b : ℝ) :=
    Real.sqrt_mul (le_of_lt hA0) _
  rw [hsqrt]
  field_simp [hp0, hq0, hS0]
  linear_combination -hq2

theorem beta_mul (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) (x y : ℝ → ℝ)
    (hx0 : x 0 = 1) (hy0 : y 0 = 1)
    (hx : ∀ t : ℝ, 0 ≤ t → HasDerivWithinAt x
      (-x t + (1 / Real.sqrt ((a : ℝ) * (b : ℝ))) * (1 - x t) * (b : ℝ) * y t)
      (Set.Ici 0) t)
    (hy : ∀ t : ℝ, 0 ≤ t → HasDerivWithinAt y
      (-y t + (1 / Real.sqrt ((a : ℝ) * (b : ℝ))) * (1 - y t) * (a : ℝ) * x t)
      (Set.Ici 0) t) :
    (Real.sqrt (b : ℝ) / (Real.sqrt (a : ℝ) + Real.sqrt (b : ℝ))) * (a : ℝ)
      * (1 / Real.sqrt ((a : ℝ) * (b : ℝ)))
      = Real.sqrt (a : ℝ) / (Real.sqrt (a : ℝ) + Real.sqrt (b : ℝ)) := by
  have hA1 : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
  have hB1 : (1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
  have hA0 : (0 : ℝ) < (a : ℝ) := lt_of_lt_of_le zero_lt_one hA1
  have hB0 : (0 : ℝ) < (b : ℝ) := lt_of_lt_of_le zero_lt_one hB1
  have hp0 : Real.sqrt (a : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hA0)
  have hq0 : Real.sqrt (b : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hB0)
  have hSpos : (0 : ℝ) < Real.sqrt (a : ℝ) + Real.sqrt (b : ℝ) :=
    add_pos (Real.sqrt_pos.mpr hA0) (Real.sqrt_pos.mpr hB0)
  have hS0 : Real.sqrt (a : ℝ) + Real.sqrt (b : ℝ) ≠ 0 := ne_of_gt hSpos
  have hp2 : (Real.sqrt (a : ℝ))^2 = (a : ℝ) := Real.sq_sqrt (le_of_lt hA0)
  have hsqrt : Real.sqrt ((a : ℝ) * (b : ℝ))
      = Real.sqrt (a : ℝ) * Real.sqrt (b : ℝ) :=
    Real.sqrt_mul (le_of_lt hA0) _
  rw [hsqrt]
  field_simp [hp0, hq0, hS0]
  linear_combination -hp2

theorem z_hasDeriv (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) (x y : ℝ → ℝ)
    (hx0 : x 0 = 1) (hy0 : y 0 = 1)
    (hx : ∀ t : ℝ, 0 ≤ t → HasDerivWithinAt x
      (-x t + (1 / Real.sqrt ((a : ℝ) * (b : ℝ))) * (1 - x t) * (b : ℝ) * y t)
      (Set.Ici 0) t)
    (hy : ∀ t : ℝ, 0 ≤ t → HasDerivWithinAt y
      (-y t + (1 / Real.sqrt ((a : ℝ) * (b : ℝ))) * (1 - y t) * (a : ℝ) * x t)
      (Set.Ici 0) t) :
    ∀ t : ℝ, 0 ≤ t → HasDerivWithinAt
      (fun t => (Real.sqrt (a : ℝ) / (Real.sqrt (a : ℝ) + Real.sqrt (b : ℝ))) * x t
        + (Real.sqrt (b : ℝ) / (Real.sqrt (a : ℝ) + Real.sqrt (b : ℝ))) * y t)
      (-(x t * y t)) (Set.Ici 0) t := by
  have hA1 : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
  have hB1 : (1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
  have hA0 : (0 : ℝ) < (a : ℝ) := lt_of_lt_of_le zero_lt_one hA1
  have hB0 : (0 : ℝ) < (b : ℝ) := lt_of_lt_of_le zero_lt_one hB1
  have hSpos : (0 : ℝ) < Real.sqrt (a : ℝ) + Real.sqrt (b : ℝ) :=
    add_pos (Real.sqrt_pos.mpr hA0) (Real.sqrt_pos.mpr hB0)
  have hS0 : Real.sqrt (a : ℝ) + Real.sqrt (b : ℝ) ≠ 0 := ne_of_gt hSpos
  have hab : Real.sqrt (a : ℝ) / (Real.sqrt (a : ℝ) + Real.sqrt (b : ℝ))
      + Real.sqrt (b : ℝ) / (Real.sqrt (a : ℝ) + Real.sqrt (b : ℝ)) = 1 := by
    rw [← add_div]
    exact div_self hS0
  have e1 := alpha_mul a b ha hb x y hx0 hy0 hx hy
  have e2 := beta_mul a b ha hb x y hx0 hy0 hx hy
  intro t ht
  have h1 := ((hx t ht).const_mul
    (Real.sqrt (a : ℝ) / (Real.sqrt (a : ℝ) + Real.sqrt (b : ℝ)))).add
    ((hy t ht).const_mul
      (Real.sqrt (b : ℝ) / (Real.sqrt (a : ℝ) + Real.sqrt (b : ℝ))))
  refine h1.congr_deriv ?_
  linear_combination (y t - x t * y t) * e1 + (x t - x t * y t) * e2
    - (x t * y t) * hab

theorem w1_hasDeriv (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) (x y : ℝ → ℝ)
    (hx0 : x 0 = 1) (hy0 : y 0 = 1)
    (hx : ∀ t : ℝ, 0 ≤ t → HasDerivWithinAt x
      (-x t + (1 / Real.sqrt ((a : ℝ) * (b : ℝ))) * (1 - x t) * (b : ℝ) * y t)
      (Set.Ici 0) t)
    (hy : ∀ t : ℝ, 0 ≤ t → HasDerivWithinAt y
      (-y t + (1 / Real.sqrt ((a : ℝ) * (b : ℝ))) * (1 - y t) * (a : ℝ) * x t)
      (Set.Ici 0) t) :
    ∀ t : ℝ, 0 ≤ t → HasDerivWithinAt (fun t => y t - x t)
      (-(y t - x t)
        + (1 / Real.sqrt ((a : ℝ) * (b : ℝ)))
          * ((a : ℝ) * x t - (b : ℝ) * y t)
        - (1 / Real.sqrt ((a : ℝ) * (b : ℝ))) * ((a : ℝ) - (b : ℝ)) * (x t * y t))
      (Set.Ici 0) t := by
  intro t ht
  have h1 := (hy t ht).sub (hx t ht)
  refine h1.congr_deriv ?_
  ring

theorem w2_hasDeriv (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) (x y : ℝ → ℝ)
    (hx0 : x 0 = 1) (hy0 : y 0 = 1)
    (hx : ∀ t : ℝ, 0 ≤ t → HasDerivWithinAt x
      (-x t + (1 / Real.sqrt ((a : ℝ) * (b : ℝ))) * (1 - x t) * (b : ℝ) * y t)
      (Set.Ici 0) t)
    (hy : ∀ t : ℝ, 0 ≤ t → HasDerivWithinAt y
      (-y t + (1 / Real.sqrt ((a : ℝ) * (b : ℝ))) * (1 - y t) * (a : ℝ) * x t)
      (Set.Ici 0) t) :
    ∀ t : ℝ, 0 ≤ t → HasDerivWithinAt
      (fun t => (a : ℝ) * x t - (b : ℝ) * y t)
      (-((a : ℝ) * x t - (b : ℝ) * y t)
        + (1 / Real.sqrt ((a : ℝ) * (b : ℝ))) * ((a : ℝ) * (b : ℝ)) * (y t - x t))
      (Set.Ici 0) t := by
  intro t ht
  have h1 := ((hx t ht).const_mul (a : ℝ)).sub ((hy t ht).const_mul (b : ℝ))
  refine h1.congr_deriv ?_
  ring

theorem xy_sub_z_sq (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) (x y : ℝ → ℝ)
    (hx0 : x 0 = 1) (hy0 : y 0 = 1)
    (hx : ∀ t : ℝ, 0 ≤ t → HasDerivWithinAt x
      (-x t + (1 / Real.sqrt ((a : ℝ) * (b : ℝ))) * (1 - x t) * (b : ℝ) * y t)
      (Set.Ici 0) t)
    (hy : ∀ t : ℝ, 0 ≤ t → HasDerivWithinAt y
      (-y t + (1 / Real.sqrt ((a : ℝ) * (b : ℝ))) * (1 - y t) * (a : ℝ) * x t)
      (Set.Ici 0) t) :
    ∀ t : ℝ, x t * y t
      - ((Real.sqrt (a : ℝ) / (Real.sqrt (a : ℝ) + Real.sqrt (b : ℝ))) * x t
        + (Real.sqrt (b : ℝ) / (Real.sqrt (a : ℝ) + Real.sqrt (b : ℝ))) * y t)^2
      = (y t - x t) * ((a : ℝ) * x t - (b : ℝ) * y t)
        / (Real.sqrt (a : ℝ) + Real.sqrt (b : ℝ))^2 := by
  have hA1 : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
  have hB1 : (1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
  have hA0 : (0 : ℝ) < (a : ℝ) := lt_of_lt_of_le zero_lt_one hA1
  have hB0 : (0 : ℝ) < (b : ℝ) := lt_of_lt_of_le zero_lt_one hB1
  have hSpos : (0 : ℝ) < Real.sqrt (a : ℝ) + Real.sqrt (b : ℝ) :=
    add_pos (Real.sqrt_pos.mpr hA0) (Real.sqrt_pos.mpr hB0)
  have hS0 : Real.sqrt (a : ℝ) + Real.sqrt (b : ℝ) ≠ 0 := ne_of_gt hSpos
  have hp2 : (Real.sqrt (a : ℝ))^2 = (a : ℝ) := Real.sq_sqrt (le_of_lt hA0)
  have hq2 : (Real.sqrt (b : ℝ))^2 = (b : ℝ) := Real.sq_sqrt (le_of_lt hB0)
  intro t
  field_simp [hS0]
  ring_nf
  rw [hp2, hq2]

theorem z_sub_mean (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) (x y : ℝ → ℝ)
    (hx0 : x 0 = 1) (hy0 : y 0 = 1)
    (hx : ∀ t : ℝ, 0 ≤ t → HasDerivWithinAt x
      (-x t + (1 / Real.sqrt ((a : ℝ) * (b : ℝ))) * (1 - x t) * (b : ℝ) * y t)
      (Set.Ici 0) t)
    (hy : ∀ t : ℝ, 0 ≤ t → HasDerivWithinAt y
      (-y t + (1 / Real.sqrt ((a : ℝ) * (b : ℝ))) * (1 - y t) * (a : ℝ) * x t)
      (Set.Ici 0) t) :
    ∀ t : ℝ, ((Real.sqrt (a : ℝ) / (Real.sqrt (a : ℝ) + Real.sqrt (b : ℝ))) * x t
        + (Real.sqrt (b : ℝ) / (Real.sqrt (a : ℝ) + Real.sqrt (b : ℝ))) * y t)
      - ((a : ℝ) * x t + (b : ℝ) * y t) / ((a : ℝ) + (b : ℝ))
      = ((a : ℝ) / ((a : ℝ) + (b : ℝ))
        - Real.sqrt (a : ℝ) / (Real.sqrt (a : ℝ) + Real.sqrt (b : ℝ)))
        * (y t - x t) := by
  have hA1 : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
  have hB1 : (1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
  have hA0 : (0 : ℝ) < (a : ℝ) := lt_of_lt_of_le zero_lt_one hA1
  have hB0 : (0 : ℝ) < (b : ℝ) := lt_of_lt_of_le zero_lt_one hB1
  have hSpos : (0 : ℝ) < Real.sqrt (a : ℝ) + Real.sqrt (b : ℝ) :=
    add_pos (Real.sqrt_pos.mpr hA0) (Real.sqrt_pos.mpr hB0)
  have hS0 : Real.sqrt (a : ℝ) + Real.sqrt (b : ℝ) ≠ 0 := ne_of_gt hSpos
  have hAB0 : ((a : ℝ) + (b : ℝ)) ≠ 0 := ne_of_gt (add_pos hA0 hB0)
  intro t
  field_simp [hS0, hAB0]
  ring

theorem alpha_m_sub_nonneg (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) (x y : ℝ → ℝ)
    (hx0 : x 0 = 1) (hy0 : y 0 = 1)
    (hx : ∀ t : ℝ, 0 ≤ t → HasDerivWithinAt x
      (-x t + (1 / Real.sqrt ((a : ℝ) * (b : ℝ))) * (1 - x t) * (b : ℝ) * y t)
      (Set.Ici 0) t)
    (hy : ∀ t : ℝ, 0 ≤ t → HasDerivWithinAt y
      (-y t + (1 / Real.sqrt ((a : ℝ) * (b : ℝ))) * (1 - y t) * (a : ℝ) * x t)
      (Set.Ici 0) t)
    (hba : (b : ℝ) ≤ (a : ℝ)) :
    0 ≤ (a : ℝ) / ((a : ℝ) + (b : ℝ))
      - Real.sqrt (a : ℝ) / (Real.sqrt (a : ℝ) + Real.sqrt (b : ℝ)) := by
  have hA1 : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
  have hB1 : (1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
  have hA0 : (0 : ℝ) < (a : ℝ) := lt_of_lt_of_le zero_lt_one hA1
  have hB0 : (0 : ℝ) < (b : ℝ) := lt_of_lt_of_le zero_lt_one hB1
  have hSpos : (0 : ℝ) < Real.sqrt (a : ℝ) + Real.sqrt (b : ℝ) :=
    add_pos (Real.sqrt_pos.mpr hA0) (Real.sqrt_pos.mpr hB0)
  have hS0 : Real.sqrt (a : ℝ) + Real.sqrt (b : ℝ) ≠ 0 := ne_of_gt hSpos
  have hAB0 : ((a : ℝ) + (b : ℝ)) ≠ 0 := ne_of_gt (add_pos hA0 hB0)
  have hpq : Real.sqrt (b : ℝ) ≤ Real.sqrt (a : ℝ) := Real.sqrt_le_sqrt hba
  have hp2 : (Real.sqrt (a : ℝ))^2 = (a : ℝ) := Real.sq_sqrt (le_of_lt hA0)
  have hq2 : (Real.sqrt (b : ℝ))^2 = (b : ℝ) := Real.sq_sqrt (le_of_lt hB0)
  have hnum : (0 : ℝ) ≤ (a : ℝ) * Real.sqrt (b : ℝ)
      - (b : ℝ) * Real.sqrt (a : ℝ) := by
    have he : (a : ℝ) * Real.sqrt (b : ℝ) - (b : ℝ) * Real.sqrt (a : ℝ)
        = Real.sqrt (a : ℝ) * Real.sqrt (b : ℝ)
          * (Real.sqrt (a : ℝ) - Real.sqrt (b : ℝ)) := by
      linear_combination (-(Real.sqrt (b : ℝ))) * hp2
        + (Real.sqrt (a : ℝ)) * hq2
    rw [he]
    exact mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
      (sub_nonneg.mpr hpq)
  have hden : (0 : ℝ) < ((a : ℝ) + (b : ℝ))
      * (Real.sqrt (a : ℝ) + Real.sqrt (b : ℝ)) :=
    mul_pos (add_pos hA0 hB0) hSpos
  have he2 : (a : ℝ) / ((a : ℝ) + (b : ℝ))
        - Real.sqrt (a : ℝ) / (Real.sqrt (a : ℝ) + Real.sqrt (b : ℝ))
      = ((a : ℝ) * Real.sqrt (b : ℝ) - (b : ℝ) * Real.sqrt (a : ℝ))
        / (((a : ℝ) + (b : ℝ)) * (Real.sqrt (a : ℝ) + Real.sqrt (b : ℝ))) := by
    field_simp [hS0, hAB0]
    ring
  rw [he2]
  exact div_nonneg hnum (le_of_lt hden)

theorem w1_derivWithin_zero (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) (x y : ℝ → ℝ)
    (hx0 : x 0 = 1) (hy0 : y 0 = 1)
    (hx : ∀ t : ℝ, 0 ≤ t → HasDerivWithinAt x
      (-x t + (1 / Real.sqrt ((a : ℝ) * (b : ℝ))) * (1 - x t) * (b : ℝ) * y t)
      (Set.Ici 0) t)
    (hy : ∀ t : ℝ, 0 ≤ t → HasDerivWithinAt y
      (-y t + (1 / Real.sqrt ((a : ℝ) * (b : ℝ))) * (1 - y t) * (a : ℝ) * x t)
      (Set.Ici 0) t) :
    derivWithin (fun t => y t - x t) (Set.Ici 0) 0 = 0 := by
  have hUD : UniqueDiffWithinAt ℝ (Set.Ici (0 : ℝ)) 0 :=
    uniqueDiffWithinAt_Ici (0 : ℝ)
  have h0 := (w1_hasDeriv a b ha hb x y hx0 hy0 hx hy 0 le_rfl).derivWithin hUD
  rw [h0, hx0, hy0]
  ring

theorem w1_second_derivWithin_zero (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (x y : ℝ → ℝ)
    (hx0 : x 0 = 1) (hy0 : y 0 = 1)
    (hx : ∀ t : ℝ, 0 ≤ t → HasDerivWithinAt x
      (-x t + (1 / Real.sqrt ((a : ℝ) * (b : ℝ))) * (1 - x t) * (b : ℝ) * y t)
      (Set.Ici 0) t)
    (hy : ∀ t : ℝ, 0 ≤ t → HasDerivWithinAt y
      (-y t + (1 / Real.sqrt ((a : ℝ) * (b : ℝ))) * (1 - y t) * (a : ℝ) * x t)
      (Set.Ici 0) t) :
    HasDerivWithinAt (derivWithin (fun t => y t - x t) (Set.Ici 0))
      ((1 / Real.sqrt ((a : ℝ) * (b : ℝ))) * ((a : ℝ) - (b : ℝ)))
      (Set.Ici 0) 0 := by
  have hder : ∀ t : ℝ, 0 ≤ t → derivWithin (fun t => y t - x t) (Set.Ici 0) t
      = -(y t - x t)
        + (1 / Real.sqrt ((a : ℝ) * (b : ℝ)))
          * ((a : ℝ) * x t - (b : ℝ) * y t)
        - (1 / Real.sqrt ((a : ℝ) * (b : ℝ))) * ((a : ℝ) - (b : ℝ))
          * (x t * y t) := by
    intro t ht
    refine (w1_hasDeriv a b ha hb x y hx0 hy0 hx hy t ht).derivWithin ?_
    rcases eq_or_lt_of_le ht with h | h
    · subst h
      exact uniqueDiffWithinAt_Ici 0
    · exact (isOpen_Ioi.uniqueDiffWithinAt h).mono Set.Ioi_subset_Ici_self
  have heq : Filter.EventuallyEq (nhdsWithin 0 (Set.Ici 0))
      (derivWithin (fun t => y t - x t) (Set.Ici 0))
      (fun t => -(y t - x t)
        + (1 / Real.sqrt ((a : ℝ) * (b : ℝ)))
          * ((a : ℝ) * x t - (b : ℝ) * y t)
        - (1 / Real.sqrt ((a : ℝ) * (b : ℝ))) * ((a : ℝ) - (b : ℝ))
          * (x t * y t)) := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact hder t ht
  have hx1 : HasDerivWithinAt x (-1) (Set.Ici 0) 0 := by
    simpa [hx0, hy0] using hx 0 le_rfl
  have hy1 : HasDerivWithinAt y (-1) (Set.Ici 0) 0 := by
    simpa [hx0, hy0] using hy 0 le_rfl
  have hRHS := (((hy1.sub hx1).neg).add
    (((hx1.const_mul (a : ℝ)).sub (hy1.const_mul (b : ℝ))).const_mul
      (1 / Real.sqrt ((a : ℝ) * (b : ℝ))))).sub
    ((hx1.mul hy1).const_mul
      ((1 / Real.sqrt ((a : ℝ) * (b : ℝ))) * ((a : ℝ) - (b : ℝ))))
  have hRHS2 : HasDerivWithinAt
      (fun t => -(y t - x t)
        + (1 / Real.sqrt ((a : ℝ) * (b : ℝ)))
          * ((a : ℝ) * x t - (b : ℝ) * y t)
        - (1 / Real.sqrt ((a : ℝ) * (b : ℝ))) * ((a : ℝ) - (b : ℝ))
          * (x t * y t))
      ((1 / Real.sqrt ((a : ℝ) * (b : ℝ))) * ((a : ℝ) - (b : ℝ)))
      (Set.Ici 0) 0 := by
    refine hRHS.congr_deriv ?_
    simp only [hx0, hy0]
    ring
  refine hRHS2.congr_of_eventuallyEq heq ?_
  exact hder 0 le_rfl


theorem aux_pos (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    0 < (a : ℝ) ∧ 0 < (b : ℝ) ∧ 0 < (a : ℝ) * (b : ℝ) ∧
      0 < Real.sqrt ((a : ℝ) * (b : ℝ)) ∧
      0 < 1 / Real.sqrt ((a : ℝ) * (b : ℝ)) ∧
      0 < Real.sqrt (a : ℝ) + Real.sqrt (b : ℝ) := by
  have hA1 : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
  have hB1 : (1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
  have hA : 0 < (a : ℝ) := by linarith
  have hB : 0 < (b : ℝ) := by linarith
  have hAB : 0 < (a : ℝ) * (b : ℝ) := mul_pos hA hB
  have hs : 0 < Real.sqrt ((a : ℝ) * (b : ℝ)) := Real.sqrt_pos.mpr hAB
  exact ⟨hA, hB, hAB, hs, one_div_pos.mpr hs,
    add_pos (Real.sqrt_pos.mpr hA) (Real.sqrt_pos.mpr hB)⟩

theorem aux_tau_mul (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    (1 / Real.sqrt ((a : ℝ) * (b : ℝ))) * ((a : ℝ) * (b : ℝ)) =
      Real.sqrt ((a : ℝ) * (b : ℝ)) := by
  obtain ⟨hA, hB, hAB, hs, hτ, hS⟩ := aux_pos a b ha hb
  have h := Real.mul_self_sqrt (le_of_lt hAB)
  have hsne : Real.sqrt ((a : ℝ) * (b : ℝ)) ≠ 0 := ne_of_gt hs
  rw [show (1 / Real.sqrt ((a : ℝ) * (b : ℝ))) * ((a : ℝ) * (b : ℝ)) =
      ((a : ℝ) * (b : ℝ)) / Real.sqrt ((a : ℝ) * (b : ℝ)) from by
    rw [one_div, div_eq_inv_mul]]
  rw [div_eq_iff hsne]
  exact h.symm



















theorem w1_nonneg (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) (x y : ℝ → ℝ)
    (hx0 : x 0 = 1) (hy0 : y 0 = 1)
    (hx : ∀ t : ℝ, 0 ≤ t → HasDerivWithinAt x
      (-x t + (1 / Real.sqrt ((a : ℝ) * (b : ℝ))) * (1 - x t) * (b : ℝ) * y t)
      (Set.Ici 0) t)
    (hy : ∀ t : ℝ, 0 ≤ t → HasDerivWithinAt y
      (-y t + (1 / Real.sqrt ((a : ℝ) * (b : ℝ))) * (1 - y t) * (a : ℝ) * x t)
      (Set.Ici 0) t)
    (hab : (b : ℝ) ≤ (a : ℝ)) :
    ∀ t : ℝ, 0 ≤ t → 0 ≤ y t - x t := by
  obtain ⟨hA, hB, hAB, hspos, hτpos, hSpos⟩ := aux_pos a b ha hb
  have hw1 := w1_hasDeriv a b ha hb x y hx0 hy0 hx hy
  have hbox := box_bounds a b ha hb x y hx0 hy0 hx hy
  have hw10 : y 0 - x 0 = 0 := by simp [hx0, hy0]
  rcases eq_or_lt_of_le hab with hBA | hBA
  · have hτA : (1 / Real.sqrt ((a : ℝ) * (a : ℝ))) * (a : ℝ) = 1 := by
      have h1 : (1 / Real.sqrt ((a : ℝ) * (b : ℝ))) * ((a : ℝ) * (b : ℝ)) =
          Real.sqrt ((a : ℝ) * (b : ℝ)) := aux_tau_mul a b ha hb
      rw [hBA] at h1
      have hsq : Real.sqrt ((a : ℝ) * (a : ℝ)) = (a : ℝ) :=
        Real.sqrt_mul_self (le_of_lt hA)
      have h2 : ((1 / Real.sqrt ((a : ℝ) * (a : ℝ))) * (a : ℝ)) * (a : ℝ) =
          1 * (a : ℝ) := by
        have e1 : ((1 / Real.sqrt ((a : ℝ) * (a : ℝ))) * (a : ℝ)) * (a : ℝ) =
            (1 / Real.sqrt ((a : ℝ) * (a : ℝ))) * ((a : ℝ) * (a : ℝ)) := by ring
        rw [e1, h1, hsq, one_mul]
      exact mul_right_cancel₀ (ne_of_gt hA) h2
    have hfderiv : ∀ u : ℝ, 0 ≤ u → HasDerivWithinAt
        (fun t => Real.exp (2 * t) * (y t - x t)) 0 (Set.Ici 0) u := by
      intro u hu
      have hexp : HasDerivWithinAt (fun t => Real.exp (2 * t))
          (Real.exp (2 * u) * 2) (Set.Ici 0) u := by
        have h1 : HasDerivAt (fun t => (2 : ℝ) * t) 2 u := by
          simpa using (hasDerivAt_id u).const_mul (2 : ℝ)
        exact h1.exp.hasDerivWithinAt
      have hmul := hexp.mul (hw1 u hu)
      refine hmul.congr_deriv ?_
      rw [hBA]
      linear_combination -(Real.exp (2 * u) * (y u - x u)) * hτA
    have hfcont : ContinuousOn (fun t => Real.exp (2 * t) * (y t - x t))
        (Set.Ici 0) := fun u hu => (hfderiv u hu).continuousWithinAt
    have hmono : MonotoneOn (fun t => Real.exp (2 * t) * (y t - x t))
        (Set.Ici 0) := by
      apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0) hfcont
      · intro u hu
        rw [interior_Ici] at hu ⊢
        exact (hfderiv u (le_of_lt hu)).mono Set.Ioi_subset_Ici_self
      · intro u hu
        exact le_refl 0
    have hanti : AntitoneOn (fun t => Real.exp (2 * t) * (y t - x t))
        (Set.Ici 0) := by
      apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0) hfcont
      · intro u hu
        rw [interior_Ici] at hu ⊢
        exact (hfderiv u (le_of_lt hu)).mono Set.Ioi_subset_Ici_self
      · intro u hu
        exact le_refl 0
    intro t ht
    have hf0 : Real.exp (2 * (0 : ℝ)) * (y 0 - x 0) = 0 := by simp [hx0, hy0]
    have h1 : Real.exp (2 * (0 : ℝ)) * (y 0 - x 0) ≤
        Real.exp (2 * t) * (y t - x t) :=
      hmono (Set.mem_Ici.mpr (le_refl 0)) (Set.mem_Ici.mpr ht) ht
    have h2 : Real.exp (2 * t) * (y t - x t) ≤
        Real.exp (2 * (0 : ℝ)) * (y 0 - x 0) :=
      hanti (Set.mem_Ici.mpr (le_refl 0)) (Set.mem_Ici.mpr ht) ht
    rw [hf0] at h1 h2
    have hft0 : Real.exp (2 * t) * (y t - x t) = 0 := le_antisymm h2 h1
    have hw0 : y t - x t = 0 := by
      rcases mul_eq_zero.mp hft0 with h | h
      · exact absurd h (ne_of_gt (Real.exp_pos _))
      · exact h
    linarith [hw0]
  · have hABlt : (b : ℝ) < (a : ℝ) := hBA
    have hcpos : 0 < (1 / Real.sqrt ((a : ℝ) * (b : ℝ))) * ((a : ℝ) - (b : ℝ)) :=
      mul_pos hτpos (sub_pos.mpr hABlt)
    have hgderiv := w1_second_derivWithin_zero a b ha hb x y hx0 hy0 hx hy
    have hg0 : derivWithin (fun t => y t - x t) (Set.Ici 0) 0 = 0 :=
      w1_derivWithin_zero a b ha hb x y hx0 hy0 hx hy
    have hslope : Filter.Tendsto
        (slope (derivWithin (fun t => y t - x t) (Set.Ici 0)) 0)
        (nhdsWithin 0 (Set.Ici 0 \ {0}))
        (nhds ((1 / Real.sqrt ((a : ℝ) * (b : ℝ))) * ((a : ℝ) - (b : ℝ)))) :=
      hasDerivWithinAt_iff_tendsto_slope.mp hgderiv
    obtain ⟨δ₁, hδ₁pos, hδ₁⟩ :=
      (Metric.tendsto_nhdsWithin_nhds.mp hslope)
        ((1 / Real.sqrt ((a : ℝ) * (b : ℝ))) * ((a : ℝ) - (b : ℝ)) / 2)
        (half_pos hcpos)
    have hgpos : ∀ t : ℝ, t ∈ Set.Ioo (0 : ℝ) δ₁ →
        0 < derivWithin (fun t => y t - x t) (Set.Ici 0) t := by
      intro t ht
      have hmem : t ∈ Set.Ici (0 : ℝ) \ {0} :=
        ⟨le_of_lt ht.1, by rw [Set.mem_singleton_iff]; exact ht.1.ne'⟩
      have hdist : dist t 0 < δ₁ := by
        rw [Real.dist_eq, sub_zero, abs_of_pos ht.1]; exact ht.2
      have hclose := hδ₁ hmem hdist
      rw [Real.dist_eq] at hclose
      have hslope_eq : slope (derivWithin (fun t => y t - x t) (Set.Ici 0)) 0 t =
          t⁻¹ * derivWithin (fun t => y t - x t) (Set.Ici 0) t := by
        simp [slope, hg0, smul_eq_mul]
      rw [hslope_eq] at hclose
      have hlt : (1 / Real.sqrt ((a : ℝ) * (b : ℝ))) * ((a : ℝ) - (b : ℝ)) -
            ((1 / Real.sqrt ((a : ℝ) * (b : ℝ))) * ((a : ℝ) - (b : ℝ))) / 2 <
          t⁻¹ * derivWithin (fun t => y t - x t) (Set.Ici 0) t := by
        have habs := abs_lt.mp hclose
        linarith [habs.1]
      have hpos2 : 0 < t⁻¹ * derivWithin (fun t => y t - x t) (Set.Ici 0) t := by
        linarith [hcpos, hlt]
      exact pos_of_mul_pos_right hpos2 (le_of_lt (inv_pos.mpr ht.1))
    have hw1pos : ∀ t : ℝ, t ∈ Set.Ioo (0 : ℝ) δ₁ → 0 < y t - x t := by
      intro t ht
      have hcont : ContinuousOn (fun t => y t - x t) (Set.Icc 0 t) := by
        intro u hu
        exact ((hw1 u hu.1).continuousWithinAt).mono Set.Icc_subset_Ici_self
      have hderivAt : ∀ u ∈ Set.Ioo (0 : ℝ) t, HasDerivAt (fun t => y t - x t)
          (derivWithin (fun t => y t - x t) (Set.Ici 0) u) u := by
        intro u hu
        have hAt := (hw1 u (le_of_lt hu.1)).hasDerivAt (Ici_mem_nhds hu.1)
        have hgu : derivWithin (fun t => y t - x t) (Set.Ici 0) u =
            -(y u - x u) + (1 / Real.sqrt ((a : ℝ) * (b : ℝ))) *
              ((a : ℝ) * x u - (b : ℝ) * y u) -
              (1 / Real.sqrt ((a : ℝ) * (b : ℝ))) * ((a : ℝ) - (b : ℝ)) * (x u * y u) :=
          (hw1 u (le_of_lt hu.1)).derivWithin
            (uniqueDiffWithinAt_convex (convex_Ici 0)
              ⟨1, by rw [interior_Ici]; exact Set.mem_Ioi.mpr one_pos⟩
              (by rw [isClosed_Ici.closure_eq]; exact le_of_lt hu.1))
        rw [hgu]
        exact hAt
      obtain ⟨c, hc, hceq⟩ := exists_hasDerivAt_eq_slope (fun t => y t - x t)
        (derivWithin (fun t => y t - x t) (Set.Ici 0)) ht.1 hcont hderivAt
      have hposc : 0 < derivWithin (fun t => y t - x t) (Set.Ici 0) c :=
        hgpos c ⟨hc.1, lt_trans hc.2 ht.2⟩
      have hceq2 : derivWithin (fun t => y t - x t) (Set.Ici 0) c =
          (y t - x t) / t := by
        rw [hceq]; simp [hx0, hy0]
      rw [hceq2] at hposc
      have hposc2 : 0 < t⁻¹ * (y t - x t) := by
        rwa [div_eq_inv_mul] at hposc
      exact pos_of_mul_pos_right hposc2 (le_of_lt (inv_pos.mpr ht.1))
    obtain ⟨δ, hδpos, hδhw1, hδlt⟩ : ∃ δ : ℝ, 0 < δ ∧
        (∀ t : ℝ, t ∈ Set.Ioo (0 : ℝ) δ₁ → 0 < y t - x t) ∧ δ < δ₁ :=
      ⟨δ₁ / 2, half_pos hδ₁pos, hw1pos, by linarith [hδ₁pos]⟩
    intro t ht
    by_contra hcon
    push Not at hcon
    have htpos : 0 < t := by
      rcases ht.eq_or_lt with h | h
      · exfalso
        rw [← h] at hcon
        simp [hx0, hy0] at hcon
      · exact h
    have hδlet : δ ≤ t := by
      by_contra hlt
      push Not at hlt
      linarith [hδhw1 t ⟨htpos, lt_trans hlt hδlt⟩, hcon]
    set S : Set ℝ := {u ∈ Set.Icc δ t | y u - x u ≤ 0}
    have hSne : S.Nonempty :=
      ⟨t, ⟨⟨hδlet, le_refl t⟩, le_of_lt hcon⟩⟩
    have hSbdd : BddBelow S := ⟨δ, fun u hu => hu.1.1⟩
    set t0 : ℝ := sInf S with ht0def
    have ht0ge : δ ≤ t0 := le_csInf hSne (fun u hu => hu.1.1)
    have ht0le : t0 ≤ t :=
      csInf_le hSbdd ⟨⟨hδlet, le_refl t⟩, le_of_lt hcon⟩
    have ht0pos : 0 < t0 := lt_of_lt_of_le hδpos ht0ge
    have hpos_before : ∀ u : ℝ, u ∈ Set.Ioo (0 : ℝ) t0 → 0 < y u - x u := by
      intro u hu
      by_cases huδ : u < δ
      · exact hδhw1 u ⟨hu.1, lt_trans huδ hδlt⟩
      · push Not at huδ
        have huS : u ∉ S := by
          intro huS
          have hle : t0 ≤ u := csInf_le hSbdd huS
          exact (not_le_of_gt hu.2) hle
        have huIcc : u ∈ Set.Icc δ t :=
          ⟨huδ, le_trans (le_of_lt hu.2) ht0le⟩
        have hnot : ¬ (y u - x u ≤ 0) := fun hle => huS ⟨huIcc, hle⟩
        exact lt_of_not_ge hnot
    have hw1t0_le : y t0 - x t0 ≤ 0 := by
      by_contra hgt
      push Not at hgt
      have hcontAt : ContinuousAt (fun t => y t - x t) t0 :=
        ((hw1 t0 (le_of_lt ht0pos)).hasDerivAt
          (Ici_mem_nhds ht0pos)).continuousAt
      have hev : ∀ᶠ u in nhds t0, (0 : ℝ) < y u - x u :=
        hcontAt.eventually (eventually_gt_nhds hgt)
      obtain ⟨ε, hεpos, hε⟩ := Metric.eventually_nhds_iff.mp hev
      have hlt : sInf S < t0 + ε := by
        rw [← ht0def]; linarith [hεpos]
      obtain ⟨u, huS, huε⟩ := exists_lt_of_csInf_lt hSne hlt
      have ht0leu : t0 ≤ u := csInf_le hSbdd huS
      have huε2 : dist u t0 < ε := by
        rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht0leu)]
        linarith [huε]
      have hposu : 0 < y u - x u := hε huε2
      linarith [huS.2, hposu]
    have hw1t0_ge : 0 ≤ y t0 - x t0 := by
      by_contra hlt
      push Not at hlt
      have hcontAt : ContinuousAt (fun t => y t - x t) t0 :=
        ((hw1 t0 (le_of_lt ht0pos)).hasDerivAt
          (Ici_mem_nhds ht0pos)).continuousAt
      have hev : ∀ᶠ u in nhds t0, y u - x u < 0 :=
        hcontAt.eventually (eventually_lt_nhds hlt)
      have hevIio : ∀ᶠ u in nhdsWithin t0 (Set.Iio t0), y u - x u < 0 :=
        eventually_nhdsWithin_of_eventually_nhds hev
      have hevpos : ∀ᶠ u in nhdsWithin t0 (Set.Iio t0), (0 : ℝ) < u :=
        eventually_nhdsWithin_of_eventually_nhds (eventually_gt_nhds ht0pos)
      have hevlt : ∀ᶠ u in nhdsWithin t0 (Set.Iio t0), u < t0 := self_mem_nhdsWithin
      obtain ⟨u, hu⟩ := ((hevIio.and hevpos).and hevlt).exists
      linarith [hpos_before u ⟨hu.1.2, hu.2⟩, hu.1.1]
    have hw1t0 : y t0 - x t0 = 0 := le_antisymm hw1t0_le hw1t0_ge
    have hAt : HasDerivAt (fun t => y t - x t)
        (-(y t0 - x t0) + (1 / Real.sqrt ((a : ℝ) * (b : ℝ))) *
          ((a : ℝ) * x t0 - (b : ℝ) * y t0) -
          (1 / Real.sqrt ((a : ℝ) * (b : ℝ))) * ((a : ℝ) - (b : ℝ)) * (x t0 * y t0))
        t0 :=
      (hw1 t0 (le_of_lt ht0pos)).hasDerivAt (Ici_mem_nhds ht0pos)
    have hslopeT : Filter.Tendsto (slope (fun t => y t - x t) t0) (nhdsWithin t0 (Set.Iio t0))
        (nhds (-(y t0 - x t0) + (1 / Real.sqrt ((a : ℝ) * (b : ℝ))) *
          ((a : ℝ) * x t0 - (b : ℝ) * y t0) -
          (1 / Real.sqrt ((a : ℝ) * (b : ℝ))) * ((a : ℝ) - (b : ℝ)) *
            (x t0 * y t0))) :=
      (hasDerivAt_iff_tendsto_slope.mp hAt).mono_left
        (nhdsWithin_mono t0
          (fun u hu => Set.mem_compl_singleton_iff.mpr (ne_of_lt hu)))
    have hslope_le : ∀ᶠ u in nhdsWithin t0 (Set.Iio t0),
        slope (fun t => y t - x t) t0 u ≤ 0 := by
      have hevpos : ∀ᶠ u in nhdsWithin t0 (Set.Iio t0), (0 : ℝ) < u :=
        eventually_nhdsWithin_of_eventually_nhds (eventually_gt_nhds ht0pos)
      have hevlt : ∀ᶠ u in nhdsWithin t0 (Set.Iio t0), u < t0 := self_mem_nhdsWithin
      filter_upwards [hevpos, hevlt] with u hu0 hult
      have hupu : 0 < y u - x u := hpos_before u ⟨hu0, hult⟩
      have hslope_eq : slope (fun t => y t - x t) t0 u =
          (u - t0)⁻¹ * (y u - x u) := by
        simp [slope, hw1t0, smul_eq_mul]
      rw [hslope_eq]
      exact le_of_lt (mul_neg_of_neg_of_pos
        (inv_lt_zero'.mpr (sub_neg.mpr hult)) hupu)
    have hderiv_le : -(y t0 - x t0) +
          (1 / Real.sqrt ((a : ℝ) * (b : ℝ))) *
            ((a : ℝ) * x t0 - (b : ℝ) * y t0) -
          (1 / Real.sqrt ((a : ℝ) * (b : ℝ))) * ((a : ℝ) - (b : ℝ)) *
            (x t0 * y t0) ≤ 0 :=
      le_of_tendsto_of_tendsto hslopeT tendsto_const_nhds hslope_le
    have hdiag : y t0 = x t0 := sub_eq_zero.mp hw1t0
    have hs01 := hbox.2 t0 ht0pos
    have hvalpos : 0 < -(y t0 - x t0) +
          (1 / Real.sqrt ((a : ℝ) * (b : ℝ))) *
            ((a : ℝ) * x t0 - (b : ℝ) * y t0) -
          (1 / Real.sqrt ((a : ℝ) * (b : ℝ))) * ((a : ℝ) - (b : ℝ)) *
            (x t0 * y t0) := by
      have heq : -(y t0 - x t0) +
            (1 / Real.sqrt ((a : ℝ) * (b : ℝ))) *
              ((a : ℝ) * x t0 - (b : ℝ) * y t0) -
            (1 / Real.sqrt ((a : ℝ) * (b : ℝ))) * ((a : ℝ) - (b : ℝ)) *
              (x t0 * y t0) =
          (1 / Real.sqrt ((a : ℝ) * (b : ℝ))) * ((a : ℝ) - (b : ℝ)) *
            (x t0 * (1 - x t0)) := by
        rw [hw1t0, hdiag]; ring
      rw [heq]
      exact mul_pos (mul_pos hτpos (sub_pos.mpr hABlt))
        (mul_pos hs01.1 (sub_pos.mpr hs01.2.1))
    linarith [hderiv_le, hvalpos]

theorem w2_nonneg (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) (x y : ℝ → ℝ)
    (hx0 : x 0 = 1) (hy0 : y 0 = 1)
    (hx : ∀ t : ℝ, 0 ≤ t → HasDerivWithinAt x
      (-x t + (1 / Real.sqrt ((a : ℝ) * (b : ℝ))) * (1 - x t) * (b : ℝ) * y t)
      (Set.Ici 0) t)
    (hy : ∀ t : ℝ, 0 ≤ t → HasDerivWithinAt y
      (-y t + (1 / Real.sqrt ((a : ℝ) * (b : ℝ))) * (1 - y t) * (a : ℝ) * x t)
      (Set.Ici 0) t)
    (hab : (b : ℝ) ≤ (a : ℝ)) :
    ∀ t : ℝ, 0 ≤ t → 0 ≤ (a : ℝ) * x t - (b : ℝ) * y t := by
  obtain ⟨hA, hB, hAB, hspos, hτpos, hSpos⟩ := aux_pos a b ha hb
  have hw1nn := w1_nonneg a b ha hb x y hx0 hy0 hx hy hab
  have hw2 := w2_hasDeriv a b ha hb x y hx0 hy0 hx hy
  have hfderiv : ∀ u : ℝ, 0 ≤ u → HasDerivWithinAt
      (fun t => Real.exp t * ((a : ℝ) * x t - (b : ℝ) * y t))
      (Real.exp u * ((a : ℝ) * x u - (b : ℝ) * y u) +
        Real.exp u * (-((a : ℝ) * x u - (b : ℝ) * y u) +
          (1 / Real.sqrt ((a : ℝ) * (b : ℝ))) * ((a : ℝ) * (b : ℝ)) * (y u - x u)))
      (Set.Ici 0) u := by
    intro u hu
    exact (Real.hasDerivAt_exp u).hasDerivWithinAt.mul (hw2 u hu)
  have hfcont : ContinuousOn
      (fun t => Real.exp t * ((a : ℝ) * x t - (b : ℝ) * y t)) (Set.Ici 0) :=
    fun u hu => (hfderiv u hu).continuousWithinAt
  have hmono : MonotoneOn
      (fun t => Real.exp t * ((a : ℝ) * x t - (b : ℝ) * y t)) (Set.Ici 0) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0) hfcont
    · intro u hu
      rw [interior_Ici] at hu ⊢
      exact (hfderiv u (le_of_lt hu)).mono Set.Ioi_subset_Ici_self
    · intro u hu
      rw [interior_Ici] at hu
      show (0 : ℝ) ≤ Real.exp u * ((a : ℝ) * x u - (b : ℝ) * y u) +
        Real.exp u * (-((a : ℝ) * x u - (b : ℝ) * y u) +
          (1 / Real.sqrt ((a : ℝ) * (b : ℝ))) * ((a : ℝ) * (b : ℝ)) * (y u - x u))
      have hge : (0 : ℝ) ≤ Real.exp u *
          ((1 / Real.sqrt ((a : ℝ) * (b : ℝ))) * ((a : ℝ) * (b : ℝ)) * (y u - x u)) :=
        mul_nonneg (le_of_lt (Real.exp_pos u))
          (mul_nonneg (mul_nonneg (le_of_lt hτpos) (le_of_lt hAB))
            (hw1nn u (le_of_lt hu)))
      have heq : Real.exp u * ((a : ℝ) * x u - (b : ℝ) * y u) +
          Real.exp u * (-((a : ℝ) * x u - (b : ℝ) * y u) +
            (1 / Real.sqrt ((a : ℝ) * (b : ℝ))) * ((a : ℝ) * (b : ℝ)) * (y u - x u)) =
          Real.exp u * ((1 / Real.sqrt ((a : ℝ) * (b : ℝ))) *
            ((a : ℝ) * (b : ℝ)) * (y u - x u)) := by ring
      rw [heq]
      exact hge
  intro t ht
  have hge : Real.exp (0 : ℝ) * ((a : ℝ) * x 0 - (b : ℝ) * y 0) ≤
      Real.exp t * ((a : ℝ) * x t - (b : ℝ) * y t) :=
    hmono (Set.mem_Ici.mpr (le_refl 0)) (Set.mem_Ici.mpr ht) ht
  have hf0 : Real.exp (0 : ℝ) * ((a : ℝ) * x 0 - (b : ℝ) * y 0) =
      (a : ℝ) - (b : ℝ) := by simp [hx0, hy0]
  rw [hf0] at hge
  have hft : (0 : ℝ) ≤ Real.exp t * ((a : ℝ) * x t - (b : ℝ) * y t) :=
    le_trans (sub_nonneg.mpr hab) hge
  exact nonneg_of_mul_nonneg_right hft (Real.exp_pos t)

theorem z_le (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) (x y : ℝ → ℝ)
    (hx0 : x 0 = 1) (hy0 : y 0 = 1)
    (hx : ∀ t : ℝ, 0 ≤ t → HasDerivWithinAt x
      (-x t + (1 / Real.sqrt ((a : ℝ) * (b : ℝ))) * (1 - x t) * (b : ℝ) * y t)
      (Set.Ici 0) t)
    (hy : ∀ t : ℝ, 0 ≤ t → HasDerivWithinAt y
      (-y t + (1 / Real.sqrt ((a : ℝ) * (b : ℝ))) * (1 - y t) * (a : ℝ) * x t)
      (Set.Ici 0) t)
    (hab : (b : ℝ) ≤ (a : ℝ)) :
    ∀ t : ℝ, 0 ≤ t →
      (Real.sqrt (a : ℝ) / (Real.sqrt (a : ℝ) + Real.sqrt (b : ℝ))) * x t +
        (Real.sqrt (b : ℝ) / (Real.sqrt (a : ℝ) + Real.sqrt (b : ℝ))) * y t ≤
      1 / (1 + t) := by
  obtain ⟨hA, hB, hAB, hspos, hτpos, hSpos⟩ := aux_pos a b ha hb
  have hbox := box_bounds a b ha hb x y hx0 hy0 hx hy
  have hzder := z_hasDeriv a b ha hb x y hx0 hy0 hx hy
  have hw1nn := w1_nonneg a b ha hb x y hx0 hy0 hx hy hab
  have hw2nn := w2_nonneg a b ha hb x y hx0 hy0 hx hy hab
  have hxy := xy_sub_z_sq a b ha hb x y hx0 hy0 hx hy
  have hp : 0 < Real.sqrt (a : ℝ) := Real.sqrt_pos.mpr hA
  have hq : 0 < Real.sqrt (b : ℝ) := Real.sqrt_pos.mpr hB
  have hα : 0 < Real.sqrt (a : ℝ) / (Real.sqrt (a : ℝ) + Real.sqrt (b : ℝ)) :=
    div_pos hp hSpos
  have hβ : 0 < Real.sqrt (b : ℝ) / (Real.sqrt (a : ℝ) + Real.sqrt (b : ℝ)) :=
    div_pos hq hSpos
  have hzpos : ∀ t : ℝ, 0 ≤ t → 0 <
      (Real.sqrt (a : ℝ) / (Real.sqrt (a : ℝ) + Real.sqrt (b : ℝ))) * x t +
        (Real.sqrt (b : ℝ) / (Real.sqrt (a : ℝ) + Real.sqrt (b : ℝ))) * y t := by
    intro t ht
    rcases ht.eq_or_lt with h0 | h0
    · rw [← h0, hx0, hy0]
      have hsum : (Real.sqrt (a : ℝ) /
            (Real.sqrt (a : ℝ) + Real.sqrt (b : ℝ))) * 1 +
          (Real.sqrt (b : ℝ) /
            (Real.sqrt (a : ℝ) + Real.sqrt (b : ℝ))) * 1 = 1 := by
        rw [mul_one, mul_one, ← add_div]
        exact div_self (ne_of_gt hSpos)
      rw [hsum]
      exact one_pos
    · have hb1 := hbox.2 t h0
      exact add_pos (mul_pos hα hb1.1) (mul_pos hβ hb1.2.2.1)
  have hhderiv : ∀ t : ℝ, 0 ≤ t → HasDerivWithinAt
      (fun t => ((Real.sqrt (a : ℝ) /
          (Real.sqrt (a : ℝ) + Real.sqrt (b : ℝ))) * x t +
        (Real.sqrt (b : ℝ) /
          (Real.sqrt (a : ℝ) + Real.sqrt (b : ℝ))) * y t)⁻¹ - t)
      ((x t * y t) / ((Real.sqrt (a : ℝ) /
          (Real.sqrt (a : ℝ) + Real.sqrt (b : ℝ))) * x t +
        (Real.sqrt (b : ℝ) /
          (Real.sqrt (a : ℝ) + Real.sqrt (b : ℝ))) * y t) ^ 2 - 1)
      (Set.Ici 0) t := by
    intro t ht
    have hinv := (hzder t ht).inv (ne_of_gt (hzpos t ht))
    have hid : HasDerivWithinAt (fun t : ℝ => t) (1 : ℝ) (Set.Ici 0) t :=
      (hasDerivAt_id' t).hasDerivWithinAt
    have hsub := hinv.sub hid
    refine hsub.congr_deriv ?_
    ring
  have hhcont : ContinuousOn
      (fun t => ((Real.sqrt (a : ℝ) /
          (Real.sqrt (a : ℝ) + Real.sqrt (b : ℝ))) * x t +
        (Real.sqrt (b : ℝ) /
          (Real.sqrt (a : ℝ) + Real.sqrt (b : ℝ))) * y t)⁻¹ - t) (Set.Ici 0) :=
    fun u hu => (hhderiv u hu).continuousWithinAt
  have hmono : MonotoneOn
      (fun t => ((Real.sqrt (a : ℝ) /
          (Real.sqrt (a : ℝ) + Real.sqrt (b : ℝ))) * x t +
        (Real.sqrt (b : ℝ) /
          (Real.sqrt (a : ℝ) + Real.sqrt (b : ℝ))) * y t)⁻¹ - t) (Set.Ici 0) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0) hhcont
    · intro u hu
      rw [interior_Ici] at hu ⊢
      exact (hhderiv u (le_of_lt hu)).mono Set.Ioi_subset_Ici_self
    · intro u hu
      rw [interior_Ici] at hu
      show (0 : ℝ) ≤ (x u * y u) / ((Real.sqrt (a : ℝ) /
          (Real.sqrt (a : ℝ) + Real.sqrt (b : ℝ))) * x u +
        (Real.sqrt (b : ℝ) /
          (Real.sqrt (a : ℝ) + Real.sqrt (b : ℝ))) * y u) ^ 2 - 1
      have hz2pos : (0 : ℝ) < ((Real.sqrt (a : ℝ) /
          (Real.sqrt (a : ℝ) + Real.sqrt (b : ℝ))) * x u +
        (Real.sqrt (b : ℝ) /
          (Real.sqrt (a : ℝ) + Real.sqrt (b : ℝ))) * y u) ^ 2 :=
        pow_pos (hzpos u (le_of_lt hu)) 2
      have hdiff : (0 : ℝ) ≤ x u * y u -
          ((Real.sqrt (a : ℝ) /
            (Real.sqrt (a : ℝ) + Real.sqrt (b : ℝ))) * x u +
          (Real.sqrt (b : ℝ) /
            (Real.sqrt (a : ℝ) + Real.sqrt (b : ℝ))) * y u) ^ 2 := by
        have h := hxy u
        rw [h]
        exact div_nonneg
          (mul_nonneg (hw1nn u (le_of_lt hu)) (hw2nn u (le_of_lt hu)))
          (le_of_lt (pow_pos hSpos 2))
      have hge : (1 : ℝ) ≤ (x u * y u) / ((Real.sqrt (a : ℝ) /
          (Real.sqrt (a : ℝ) + Real.sqrt (b : ℝ))) * x u +
        (Real.sqrt (b : ℝ) /
          (Real.sqrt (a : ℝ) + Real.sqrt (b : ℝ))) * y u) ^ 2 := by
        rw [le_div_iff₀ hz2pos]
        linarith [hdiff]
      linarith [hge]
  intro t ht
  have hge : ((Real.sqrt (a : ℝ) /
        (Real.sqrt (a : ℝ) + Real.sqrt (b : ℝ))) * x 0 +
      (Real.sqrt (b : ℝ) /
        (Real.sqrt (a : ℝ) + Real.sqrt (b : ℝ))) * y 0)⁻¹ - 0 ≤
      ((Real.sqrt (a : ℝ) /
        (Real.sqrt (a : ℝ) + Real.sqrt (b : ℝ))) * x t +
      (Real.sqrt (b : ℝ) /
        (Real.sqrt (a : ℝ) + Real.sqrt (b : ℝ))) * y t)⁻¹ - t :=
    hmono (Set.mem_Ici.mpr (le_refl 0)) (Set.mem_Ici.mpr ht) ht
  have hz0 : (Real.sqrt (a : ℝ) /
        (Real.sqrt (a : ℝ) + Real.sqrt (b : ℝ))) * x 0 +
      (Real.sqrt (b : ℝ) /
        (Real.sqrt (a : ℝ) + Real.sqrt (b : ℝ))) * y 0 = 1 := by
    rw [hx0, hy0, mul_one, mul_one, ← add_div]
    exact div_self (ne_of_gt hSpos)
  rw [hz0] at hge
  simp only [inv_one, sub_zero] at hge
  have h1t : (0 : ℝ) < 1 + t := by linarith [ht]
  have hle : 1 + t ≤ ((Real.sqrt (a : ℝ) /
        (Real.sqrt (a : ℝ) + Real.sqrt (b : ℝ))) * x t +
      (Real.sqrt (b : ℝ) /
        (Real.sqrt (a : ℝ) + Real.sqrt (b : ℝ))) * y t)⁻¹ := by
    linarith [hge]
  have hinv := (inv_le_inv₀ (inv_pos.mpr (hzpos t ht)) h1t).mpr hle
  rw [inv_inv] at hinv
  rw [one_div]
  exact hinv

theorem mean_le_z (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) (x y : ℝ → ℝ)
    (hx0 : x 0 = 1) (hy0 : y 0 = 1)
    (hx : ∀ t : ℝ, 0 ≤ t → HasDerivWithinAt x
      (-x t + (1 / Real.sqrt ((a : ℝ) * (b : ℝ))) * (1 - x t) * (b : ℝ) * y t)
      (Set.Ici 0) t)
    (hy : ∀ t : ℝ, 0 ≤ t → HasDerivWithinAt y
      (-y t + (1 / Real.sqrt ((a : ℝ) * (b : ℝ))) * (1 - y t) * (a : ℝ) * x t)
      (Set.Ici 0) t)
    (hab : (b : ℝ) ≤ (a : ℝ)) :
    ∀ t : ℝ, 0 ≤ t →
      ((a : ℝ) * x t + (b : ℝ) * y t) / ((a : ℝ) + (b : ℝ)) ≤
      (Real.sqrt (a : ℝ) / (Real.sqrt (a : ℝ) + Real.sqrt (b : ℝ))) * x t +
        (Real.sqrt (b : ℝ) / (Real.sqrt (a : ℝ) + Real.sqrt (b : ℝ))) * y t := by
  have hw1nn := w1_nonneg a b ha hb x y hx0 hy0 hx hy hab
  have hzm := z_sub_mean a b ha hb x y hx0 hy0 hx hy
  have hα := alpha_m_sub_nonneg a b ha hb x y hx0 hy0 hx hy hab
  intro t ht
  have h := hzm t
  have hnn : (0 : ℝ) ≤ ((a : ℝ) / ((a : ℝ) + (b : ℝ)) -
      Real.sqrt (a : ℝ) / (Real.sqrt (a : ℝ) + Real.sqrt (b : ℝ))) *
      (y t - x t) :=
    mul_nonneg hα (hw1nn t ht)
  linarith [h, hnn]

theorem nimfa_mean_le_of_le (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) (x y : ℝ → ℝ)
    (hx0 : x 0 = 1) (hy0 : y 0 = 1)
    (hx : ∀ t : ℝ, 0 ≤ t → HasDerivWithinAt x
      (-x t + (1 / Real.sqrt ((a : ℝ) * (b : ℝ))) * (1 - x t) * (b : ℝ) * y t) (Set.Ici 0) t)
    (hy : ∀ t : ℝ, 0 ≤ t → HasDerivWithinAt y
      (-y t + (1 / Real.sqrt ((a : ℝ) * (b : ℝ))) * (1 - y t) * (a : ℝ) * x t) (Set.Ici 0) t)
    (hab : (b : ℝ) ≤ (a : ℝ)) :
    ∀ t : ℝ, 0 ≤ t → ((a : ℝ) * x t + (b : ℝ) * y t) / ((a : ℝ) + (b : ℝ)) ≤ 1 / (1 + t) :=
  fun t ht => (mean_le_z a b ha hb x y hx0 hy0 hx hy hab t ht).trans
    (z_le a b ha hb x y hx0 hy0 hx hy hab t ht)

theorem statement_proof_body :
    ∀ (a b : ℕ), 1 ≤ a → 1 ≤ b →
      ∀ x y : ℝ → ℝ,
        x 0 = 1 →
        y 0 = 1 →
        (∀ t : ℝ, 0 ≤ t →
          HasDerivWithinAt x
            (-x t + (1 / Real.sqrt ((a : ℝ) * (b : ℝ))) * (1 - x t) * (b : ℝ) * y t)
            (Set.Ici 0) t) →
        (∀ t : ℝ, 0 ≤ t →
          HasDerivWithinAt y
            (-y t + (1 / Real.sqrt ((a : ℝ) * (b : ℝ))) * (1 - y t) * (a : ℝ) * x t)
            (Set.Ici 0) t) →
        ∀ t : ℝ, 0 ≤ t →
          ((a : ℝ) * x t + (b : ℝ) * y t) / ((a : ℝ) + (b : ℝ)) ≤ 1 / (1 + t) := by
  intro a b ha hb x y hx0 hy0 hx hy
  rcases le_total (b : ℝ) (a : ℝ) with hab | hab
  · exact nimfa_mean_le_of_le a b ha hb x y hx0 hy0 hx hy hab
  · have hx' : ∀ t : ℝ, 0 ≤ t → HasDerivWithinAt y
        (-y t + (1 / Real.sqrt ((b : ℝ) * (a : ℝ))) * (1 - y t) * (a : ℝ) * x t)
        (Set.Ici 0) t := by
      intro t ht
      rw [mul_comm (b : ℝ) (a : ℝ)]
      exact hy t ht
    have hy' : ∀ t : ℝ, 0 ≤ t → HasDerivWithinAt x
        (-x t + (1 / Real.sqrt ((b : ℝ) * (a : ℝ))) * (1 - x t) * (b : ℝ) * y t)
        (Set.Ici 0) t := by
      intro t ht
      rw [mul_comm (b : ℝ) (a : ℝ)]
      exact hx t ht
    intro t ht
    rw [add_comm ((a : ℝ) * x t) ((b : ℝ) * y t), add_comm (a : ℝ) (b : ℝ)]
    exact nimfa_mean_le_of_le b a hb ha y x hy0 hx0 hx' hy' hab t ht


theorem proof : type_of% @Bio.nimfa_sis_decay_complete_graph_bound.statement :=
  statement_proof_body

end Bio.nimfa_sis_decay_complete_graph_bound
