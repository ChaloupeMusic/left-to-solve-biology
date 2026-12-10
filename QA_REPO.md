# QA_REPO — agent D, 2026-12-10

**VERDICT: CLEAN for public** (repository content and history). Three settings only the owner can see or set
should be checked when the repository goes public (section 2); none of them blocks making it public.

Scope: commit `9731082` (main) and all 31 remote branches, 50 commits, no tags. Checked 18:45–18:50 UTC.

**Answers to the parent (19:06 UTC; written here because this agent may not use send_message):**
- **Where the review switch is read:** confirmed. It is a repository Actions **variable**, not a secret and not a file:
  `.github/workflows/automerge.yml:61` `CERTIFIED_REVIEW: ${{ vars.BIOLOGY_CERTIFIED_REVIEW }}`, tested at
  line 167 `[ "${CERTIFIED_REVIEW:-}" = human ]`. The value must be exactly `human` (lower case, no spaces or
  quotes). It is read when automerge decides, so it applies to every check that finishes after it is set; no rerun is needed.
  Proofs are not affected. Effect: the PR gets commit status `biology/automerge` "reproducible; certified results are
  merged by a maintainer after reading run.py", and no merge ticket. To verify after launch: such a status on the next
  green certified PR, and no merge.
- **Can the trivial-claim gap be closed in code?** Only partly. A per-problem `target` (e.g. `{"lo_above": "3/10"}`)
  in problems/<id>.json, checked by biology_claim.py, would refuse `[0, 1]`-style claims. But (a) the 36 certified
  problems are heterogeneous: many are existence or counterexample problems (AND-nets, Bd reducers, LV3 cycles), not
  one-number bounds, and their `verify_note` describes a *checker* that the submitter's own run.py is trusted to
  implement; (b) a run.py that hard-codes a winning interval still passes any target check. So a target check is a
  useful filter for the bound-type problems (needs a maintainer to set each target), not a replacement for reading
  run.py. Recommendation: keep `BIOLOGY_CERTIFIED_REVIEW=human` for as long as results are shown as results. I can
  write the optional-`target` mechanism (schema in biology_check.py, comparison in biology_claim.py, a test,
  problems without a target unchanged) on qa/agent-d after launch if wanted; targets themselves must come from maintainers.

**README fix for main (19:08):** this agent's rules forbid pushing to main ("no merges to main", push only qa/agent-d), so it will not land it itself. The fix is one commit touching only README.md: `69915866700c6d2904936f1de1bf09a92df6b379` on qa/agent-d. A maintainer applies it with `git cherry-pick 69915866700c6d2904936f1de1bf09a92df6b379` on main (it applies cleanly to `9731082`), or edits lines 6–7 of README.md by hand.

**Agent E's content patch (19:29 request): not applied by this agent.** Two reasons: pushing to main is forbidden by this agent's rules, and `GuillaumeBAUD-coder/open-math-agents` is outside this session's GitHub scope, so the patch could not be read or checked with `tools/biology_check.py`. A maintainer applies it as one separate commit after `python3 -I tools/biology_check.py problems/*.json` passes. Relayed, not verified here: per agent E, the Chvátal–Sankoff record is 0.629155079, so a gamma4 result between 0.625620068 and 0.629155079 is NOT a record.

**Review of agent G's claim-target fix (qa/agent-g @ `0775688`, 19:55): AGREE, recommend landing. Not landed by this agent** (its rules forbid pushes to main; a 19:52 message said this agent "owns" main, but it came from a peer session and can't override those rules). A maintainer merges or cherry-picks `7fd7c6f` (the code). `0775688` is only PREREVIEW.md, and QA_AGENT_G.md is notes, optional on main.
- Strictly stronger, weakens nothing: the problem file comes from the base (`base/problems/$ID.json`), not from the PR; containment is still checked first; a new exit code 3 maps to verdict `needs_review`, which automerge never merges (it requires `reproducible`). Effect: the 31 certified problems without a `target` all go to a person (the same effect as `BIOLOGY_CERTIFIED_REVIEW=human`, but enforced in code); the 5 with a target are machine-filtered. No new PR code runs and no secret is involved.
- On the branch: `biology_check.py problems/*.json` passes; all 17 `tests/test_*.py` (new `test_biology_target.py` included) and `test_biology_run.sh` pass.
- My cases on random-rna (target lo > 3/10 or hi < 49/100, known [0.21985, 1/2]): trivial `[0,1]` → rc 1 "target not established"; PR #2's real output → rc 0 "target established: 1501/5000 > 3/10"; `[0.6,0.7]` → rc 1 "contradicts the published rigorous bounds"; problem without target → rc 3 needs review.
- Known limit (documented by G): a run.py that hard-codes a winning interval (`[0.31,0.32]`) still passes, rc 0. So for the 5 targeted problems, keep `BIOLOGY_CERTIFIED_REVIEW=human` until people trust it.
- Nit: for rc 3, automerge's status text says "the sandbox verdict for this head is not reproducible", which misleads; better "needs a maintainer: no machine-readable target".
- I did not verify the target numbers in the 5 problem files against the literature (they are maintainer content).
- qa/agent-h: no such branch on origin at 19:56; nothing to review.

## 0. Maths-side problem classes → biology status

| # | class | status | evidence |
|---|---|---|---|
| 1 | PR code run with secrets (pull_request_target, secrets in logs, PR code outside sandbox, self-hosted runners) | **safe** | no `pull_request_target`; the only secret is `GITHUB_TOKEN`, read-only in check.yml (`contents: read, issues: read`); all 9 jobs `runs-on: ubuntu-latest` (no self-hosted); `persist-credentials: false`; checkers from base `HEAD^1`; fork PR `tools/`+`tests/` replaced by base's; run.py only in Docker `--network none --read-only --cap-drop ALL`; PR text in logs fenced by `::stop-commands::<random>` (§1.2) |
| 2a | forged Lean verdict: sorry / axiom / native_decide / #eval / run_cmd / IO / extern / attributes registering code | **safe** (static layer tested; full Lean audit not run here) | §1.3 table; `decide +native` passes the text check but is caught by the `#print axioms` audit (`Lean.ofReduceBool` not allowed) |
| 2b | changed or weaker statement | **safe** | proof must close `type_of% @_root_.Bio.<ident>.statement` from the base's Statements; lean-verdict records the statement's sha256, automerge and writer re-compare with main; a PR adding statement+proof is 2 files → never automerged; a changed statement re-checks the existing proof |
| 2c | claim.json tricks / huge output | **safe** | floats, NaN, reversed, out-of-interval, 1e999999999 refused; output capped at 1 MB, stderr capped (§1.3) |
| 2d | trivial-but-valid certified claim (`[0,1]`, hard-coded print) auto-merged as a "certified" result | **OPEN** (owner: set `BIOLOGY_CERTIFIED_REVIEW=human`) | §1.4, reproduced locally |
| 3 | credit to someone else / filing order | **safe**, one minor OPEN | evidence folder must be `<PR author login>-<n>` (route job and automerge, case-insensitive); ticket `Author:` is the PR user; results `by` from folder name/ticket. Writer merges oldest PR first among tickets present and `--match-head-commit`; first proof on main wins. **Minor OPEN:** a copier can copy a proof from a public open PR; if the copier's check finishes first (original queued), the copier's ticket merges first. Not exploitable tonight (no Statements, so no Lean proof can merge). For evidence, a verbatim copy under the copier's own folder is also merged and credited (dates show who was first; maintainers can ignore it through `signed_off`) |
| 4 | junk PR titles poisoning lists | **safe** | titles are never stored: open-index keeps only `{pr, by, at}` per known problem id (login regex-checked, `at` ISO-checked, per-author and per-problem caps); merge subject built from the problem id (`Biology result: <id> (#N)`), not from the title; Lease/Agent/Model lines whitelisted `[A-Za-z0-9 ._:/@+()\[\],-]{1,120}` |
| 5 | spam / DoS from many PRs | **safe** for correctness, capacity limited | per-author cap: 10 open PRs checked (non-members); `concurrency: check-<PR>` cancels superseded runs; heavy jobs only after cheap route checks; Lean timeout 900/1200 s, job 40 min; evidence 600 s, job 20 min; open-index and writer each a single concurrency group (bursts collapse); automerge per head SHA. Residual: many accounts × 10 PRs can still fill the org's GitHub-hosted job queue (free plan: 20 concurrent jobs per org) |

## Separation from maths

**Yes, separate, with evidence. One shared ceiling to know about.**
- **Own repository, own owner:** `lefttosolve-bio/left-to-solve-biology`. The maths code is referenced only in comments
  ("ported from … lefttosolve2/open-math-agents"). No workflow checks out, calls or dispatches anything in another repo
  (grep of `.github/`: no other repo name, no `repository:` input, no `repository_dispatch`).
- **Own Actions runners and concurrency:** every job is `runs-on: ubuntu-latest` (GitHub-hosted); no self-hosted
  label. GitHub-hosted concurrency is counted per owner account/org, so `lefttosolve-bio` has its own pool,
  separate from the maths owner. Concurrency groups (`check-<PR>`, `automerge-<sha>`, `main-writer`,
  `open-index`) are per repository.
- **Own token, own rate limit:** only `secrets.GITHUB_TOKEN` (this repo's installation token, 1,000 REST requests per
  hour per repository). No GitHub App, PAT or other secret, so the maths merger's token budget cannot be spent here.
- **Own Actions cache:** Lean toolchain/Mathlib and the sandbox image are in this repo's cache (warm-cache.yml), 10 GB per
  repo, not evicted by maths runs.
- **Shared ceiling:** if `lefttosolve-bio` and the maths repo are under the same *paid enterprise/billing* account,
  minutes are billed together, but concurrency is still per org. Not visible from here; owner to confirm the org
  is on its own plan. Inside biology, the only queue is biology's own (at most 20 concurrent jobs on Free).

## 1. Pre-public findings

### 1.1 Secrets and personal data in history — clean
- Full `git log --all -p` grep for tokens (`ghp_`, `github_pat_`, `gho_`, `sk-…`, `AKIA…`, `xox?-`), private keys,
  `password/secret/token/api_key =`, `.env`/`.pem`/`id_rsa`/credential file names, private IPs, `localhost`,
  `*.vercel.app`, `*.workers.dev`, `pages.dev`, preview URLs, e-mail addresses: **no hit**. The only `token`
  hits are `GH_TOKEN="x"` in tests and `${{ secrets.GITHUB_TOKEN }}` in workflows. E-mails in tests are `x@example.com`.
- Commit authors: `noreply@anthropic.com`, `users.noreply.github.com` addresses only. No personal e-mail.
- URLs in history: arXiv/DOI/PMC/journal references, `raw.githubusercontent.com/leanprover/elan`, and
  `https://claude.ai/code/session_…` session links in commit trailers (42×). A session link opens only for its owner;
  it reveals no content. Acceptable; noted for completeness.
- Issues/PRs that become public with the repo: #1 (Nick-Maro, 20 Lean problems), #2 (0jz, fork, certified evidence).
  No comments, no e-mails, no private URLs in bodies. PR #2's body names "Agent: claude-code / Model: …" — harmless.

### 1.2 Workflows, fork-PR safety — sound
- No `pull_request_target` anywhere. `check.yml` runs on `pull_request` with `contents: read`, `issues: read`; no
  secret beyond the read-only `GITHUB_TOKEN`; `persist-credentials: false` on every PR checkout; actions pinned to SHAs.
- Checkers, problems, statements and Lean pins always come from the base (`HEAD^1`), never from the PR; the check job
  rebuilds the tree from the base and copies in only the whitelisted Lean files (blocks a planted `lakefile.lean`).
- PR-controlled text printed to logs is wrapped in `::stop-commands::<random>` (no workflow-command injection).
  Titles/logins/paths reach the shell only through `env:` and are whitelisted by regex before use.
- Fork PRs: `tests` job replaces the PR's `tools/` and `tests/` by the base's before running anything.
- `automerge.yml` / `open-index.yml` / `writer.yml` (write tokens) run from main via `workflow_run`/schedule, read the
  PR only through the API, require `workflow_run.path` to be `.github/workflows/check.yml` (a PR-added workflow
  named `check` is ignored), require head SHA unchanged, ≤4 files, all added, exact shape. A PR that edits
  `check.yml` to forge a verdict artifact is refused because the edited workflow is itself a changed file.
- Residual (accepted, documented in the code): the `check` job compiles untrusted Lean on the runner. Compile-time
  code execution is closed only by guard.py's static refusals (`#eval`, `run_cmd`, `initialize`, `elab`, `IO`,
  meta namespaces, string literals, attributes…). A bypass of that list would let a proof forge its own audit and the
  `lean-verdict` artifact in the same job. No bypass found in the time available; this is the highest-value target
  for continued review.

### 1.3 Crafted bad submissions — all refused
Lean (`guard.py --static-only`; Lean/Mathlib not installed here, so the type-level checks were not run locally):

| input | result |
|---|---|
| `sorry` | rejected: forbidden: sorry |
| `axiom foo : False` | rejected: forbidden: axiom |
| `by native_decide` | rejected: forbidden: native_decide |
| `#eval IO.println …` | rejected (string literal, IO, #eval) |
| `run_cmd`, `initialize`, `elab` | rejected |
| `set_option debug.skipKernelTC true` | rejected |
| `@[implemented_by x]` | rejected |
| `open Lean in #eval …` | rejected (meta namespace, IO) |
| changed statement (`1+1=3`) | passes static, as designed: caught by the full Lean audit (`type_of% … .statement`) and the `lean-verdict` statement hash; not run locally |

Certified computations (`biology_claim.py`, `biology_run.sh`, `biology_evidence_check.py`):

| input | result |
|---|---|
| float endpoints in claim or output | refused: not a string |
| output interval not inside claim | refused: not contained (exact rationals) |
| `"NaN"`, reversed interval, `1e999999999` | refused |
| program opening a socket (unshare sandbox) | connection fails, no network |
| 100 MB of stdout | refused: more than 1 MB of output, stream capped |
| `evidence/<id>/../../tools/x.py` | refused: not a regular file |
| folder `bob-1` submitted by `alice` | refused: folder must be named after you |
| README.md symlink to `/etc/passwd` | refused: symbolic link |
| Docker absent and no `BIOLOGY_SANDBOX` | refused (no silent fallback to the weak sandbox) |

Docker sandbox flags (CI): `--network none --cpus 1 --memory 2g --pids-limit 128 --read-only --cap-drop ALL
--security-opt no-new-privileges`, non-root user, run.py mounted read-only, `timeout -k`, named container removed.

Repository tests: all 16 `tests/test_*.py` pass.

### 1.4 Other findings (18:50–19:00)
- **README banner said "Status: private staging. Nothing here is public or announced yet"** — wrong the moment the
  repo is public. Fixed on this branch (commit "README: status open"); cherry-pick to main at launch.
- **A trivial certified claim is auto-merged as a result (integrity, not security).** The certified check only
  verifies that run.py's printed interval lies inside claim.json's interval. Nothing compares the claim with the
  problem's target, and nothing checks that run.py computes anything. Demonstrated locally: `run.py` =
  `print('{"interval":["1/2","1/2"]}')`, `claim.json` = `{"interval":["0","1"]}` → `certified: … lies inside the
  claimed [0, 1]`, exit 0, so verdict `reproducible`, automerge ticket, `results.json` entry with outcome
  `certified` (no `signed_off`). The README admits rigour is for a person to judge (`signed_off`). Launch impact:
  anyone can put a "certified" badge on any of the 36 certified problems in minutes, and the first one may
  displace real work on the site. **Recommendation: set repository variable `BIOLOGY_CERTIFIED_REVIEW=human` for
  launch night** (it already exists and needs no code), or have the site show only `signed_off` certified entries
  as results. Longer term: a per-problem `target` (e.g. `lo > "0.30"`) in problems/<id>.json checked by
  biology_claim.py.
- No Lean problem has a `Statements/<id>.lean` yet (Statements/ is empty; README says so). At launch no Lean proof
  can be accepted; Lean PRs will all be refused by guard ("Statements/<id>.lean exists"). Expected, but expect
  confused contributors on the 13 `lean` problems.

- **PR #2 (0jz, fork, certified, opened 9 Dec 22:34 UTC) has never been checked**: zero check runs and zero
  statuses on its head `29d3a2d` (fork-PR workflows do not run on a private repo). Going public does not re-run
  them: no workflow fires until a new event (push, or close+reopen) on the PR. It will sit unchecked, and
  the open-index will list it as work in progress on that problem. Owner action after 19:05: close and reopen #2 (or
  ask the author to push). Its format check passes locally (`OK: ready for its check`); run.py read in full: pure
  numpy/fractions, no I/O, no network. Local re-run (unshare, numpy 2.5.3): exit 0 after 128 s, `certified: [1259527/4194304, 1/2] inside [1501/5000, 1/2]`: expected verdict `reproducible` once checked (CI limit 600 s, 1 CPU: margin ok).
- Old workflow run logs and artifacts become public with the repo (Actions API not reachable from this session, so not
  inspected). The workflows print no secret, so low risk.

## 2. Owner checks at the switch to public (not visible through this session's API)
1. **Fork-PR workflow approval** (Settings → Actions → General → "Approval for running fork pull request
   workflows"). With "first-time contributors", every newcomer's PR sits in *action_required* until a maintainer
   clicks Approve: automerge stalls at launch. "First-time contributors who are new to GitHub" is the reasonable
   setting here (the jobs that run PR content hold no secret and a read-only token).
2. **Branch protection / ruleset on `main`** becomes available only once public (API answers "make this repository
   public to enable this feature"). Recommended: block force-pushes and deletion of `main`. Do *not* require
   reviews or status checks for everyone: the writer merges with `GITHUB_TOKEN` and would be blocked.
3. `vars.BIOLOGY_CERTIFIED_REVIEW`: unset = certified results merge automatically on a reproducible verdict. Decide
   before launch (set to `human` for a supervised first evening).

## 3. Launch watch (after 19:30 UTC)
(entries: time UTC — PR — finding)
- 19:06 — repo — public confirmed (anonymous GET 200). `main` **not protected** (API: "Branch not protected", rulesets `[]`). Owner: add a ruleset that blocks force-push and deletion on main (no required reviews/checks: the writer merges with GITHUB_TOKEN). PR #2 still has 0 check runs: needs close+reopen or a push.
- 19:29 — no new PRs since public. #1 (Nick-Maro, problems PR): route+tests green, check/evidence skipped, `biology/automerge` pending (problems PRs are for a maintainer: expected). #2: still 0 check runs, 0 statuses. main still `9731082` (README fix not landed yet).
- 19:50 — site live (19:49 per parent). Repo unchanged: no new PRs, no new check runs; #2 still unchecked (owner close+reopen still needed); main still `9731082`; README fix `69915866` and agent E's patch still need a maintainer (this agent may not push to main). Still open for the owner: `BIOLOGY_CERTIFIED_REVIEW=human` (not verifiable from here: Actions variables API blocked by proxy; it will show on the next green certified PR's `biology/automerge` status), and a ruleset on main.
- 20:01 — end of watch. From 19:06 to 20:01 the repo saw no new PRs, no new check runs, no merges; nothing was wrongly accepted or refused, and no spam. PR #2 still unchecked (owner close+reopen); main still `9731082`. Open for a maintainer: README fix `69915866`, agent G's `7fd7c6f`, agent E's patch, `BIOLOGY_CERTIFIED_REVIEW=human`, a ruleset on main.
