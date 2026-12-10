# QA_REPO — agent D, 2026-12-10

**VERDICT: CLEAN for public** (repository content and history). Three settings only the owner can see or set
should be checked when the repository goes public (section 2); none of them blocks making it public.

Scope: commit `9731082` (main) and all 31 remote branches, 50 commits, no tags. Checked 18:45–18:50 UTC.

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
