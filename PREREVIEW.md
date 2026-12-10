# Pre-review of certified PRs (agent G, 10 Dec 2026)

This is a pre-review for the human reviewer, not the review itself. Each PR's `run.py` was re-run here under
`unshare -rnm`: no network, private mounts, `/usr` `/etc` read-only, `/root` `/home` `/run` hidden, `/tmp` tmpfs,
empty environment, 600 s timeout, 2 GB address space, 2 MB output. Python 3.13 with numpy 2.2.6 and mpmath 1.3.0 (CI uses
3.12). The claim was checked with the `qa/agent-g` version of `tools/biology_claim.py`, passing the main branch's
problem file.

Verdicts: **ACCEPT** means honest and the target is established; the reviewer can merge after a read.
**REJECT** means it does not answer the problem, or the program is not honest, or it is not reproduced.
**NEEDS-HUMAN** means it looks plausible but cannot be judged without expert reading.

| PR | author | problem | verdict | reason |
|---|---|---|---|---|
| #2 (head `29d3a2da`) | 0jz | random-rna-max-base-pairs-constant | **ACCEPT** | Claim [0.3002, 1/2], so β ≥ 0.3002 > 0.30 (target L > 0.30; previous 0.21985). Sandbox re-run (19:15 UTC): exit 0 in 98 s, output `["1259527/4194304","1/2"]` (d ≈ 0.300295), the same value as the README. Containment passes and the new target check passes. Honesty: nothing is hardcoded. The certificate is computed: value iteration, rounding to int64, then the exact check min(T(V)−V) = d in integers (all values < 2^42, no overflow). Math checked: T is monotone with T(v+c)=T(v)+c, so Tⁿ(0) ≥ nd − (max u − min u). The strategy pairs only letters it has read, with hairpin ≥ 3, allowed pairs, and dropped entries nested inside (`self_test` checks this on random runs). The 2-letter look-ahead is legitimate because N is a max over structures. Superadditivity gives β = sup E[N]/n ≥ d. Sanity check: an independent Nussinov DP gives E[N]/n ≈ 0.378 at n=300, consistent with 0.30 ≤ β. Margin over the target is 3·10⁻⁴; a different float path in CI could move d slightly, but any V is a valid certificate. Note: GitHub shows no check run or commit status on this head (the PR was opened 9 Dec, before the repo went public), so CI has not verified it. Re-run the check before merging. |
