# Sub-`7 / 48` Asymptotic, Explicit All-`n`, and Corank-Gap Reset-Threshold Bounds for Synchronizing Automata (Lean 4)

A standalone Lean 4.35.0 formalization over Mathlib proving seven headline theorems on reset thresholds $\operatorname{rt}(A)$ and corank-length gaps $\delta(r) = \lambda(r + 1) - \lambda(r)$ of complete synchronizing deterministic finite automata (DFAs) over arbitrary alphabets.

All proofs in `Solution.lean` are built from first principles over Mathlib with zero `sorry` outside `Challenge.lean`, zero `native_decide`, zero `_private` constants in `Challenge`, and only the three standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Headline Verified Theorems (`comparator.json`)

| # | Lean declaration in `Challenge.lean` | Statement summary |
|---|--------------------------------------|-------------------|
| 1 | `CernyCubicResetBound.exists_quad_resetThreshold_le_sub_121_ten_pow_fifteen` | $\exists C \in \mathbb{N}$ such that every synchronizing $n$-state DFA ($n \ge 1$) satisfies $\operatorname{rt}(A) \le (\frac{7}{48} - \frac{121}{10^{15}}) n^3 + C n^2$. |
| 2 | `CernyCubicResetBound.exists_threshold_resetThreshold_le_sub_ten_pow_thirteen` | $\exists N_0 \in \mathbb{N}$ such that every synchronizing $n$-state DFA with $n \ge N_0$ satisfies $\operatorname{rt}(A) \le (\frac{7}{48} - \frac{1}{10^{13}}) n^3$. |
| 3 | `CernyCubicResetBound.Automaton.stronglyConnected_resetThreshold_le_fortyOne_twoFifty` | Every strongly connected synchronizing $n$-state DFA ($n \ge 1$) satisfies $\operatorname{rt}(A) \le \frac{41}{250} n^3 + 41 n^2$. |
| 4 | `CernyCubicResetBound.Automaton.resetThreshold_le_fortyOne_twoFifty` | Every synchronizing $n$-state DFA ($n \ge 1$, no strong connectivity assumption) satisfies $\operatorname{rt}(A) \le \frac{41}{250} n^3 + 42 n^2 = 0.164\,n^3 + 42\,n^2$. |
| 5 | `CernyCubicResetBound.Automaton.corankGap_le_minCorankLength_add_sub_sourceDefect` | For every synchronizing $n$-state DFA and every $1 \le r$ with $r + 1 < n$, $\delta(r) \le \lambda(r) + \max(r - d_1(A), 0) + 1$ (written in Lean using natural-number subtraction `r - A.sourceDefect` truncated at $0$), where $d_1(A) = n - |U_1(A)|$ counts in-degree-zero source states. |
| 6 | `CernyCubicResetBound.exists_automaton_strict_sourceDefect_improvement` | For every $d \ge 1$, the $(d + 4)$-state binary synchronizing DFA `sourceExtendedCernyFour d` has $d_1(A) = d$, $\lambda(d + 1) = 1$, and at $r = d + 1 > d$ attains exact equality $\delta(r) = 3 = \lambda(r) + \max(r - d_1(A), 0) + 1$, strictly improving $\lambda(r) + r + 1 = 3 + d$ by $d$. |
| 7 | `CernyCubicResetBound.Automaton.corankGap_le_minCorankLength_add_nonSingletonDefect` | For every synchronizing $n$-state DFA, every target corank $1 \le r$ with $r + 1 < n$, every $\tau$ with $\tau + 1 < n$, and any length-$\lambda(r)$ word $v$ of corank at least $r$ satisfying $|\operatorname{singletonFibers}(v)| \ge 2$ and $k = n - |\operatorname{singletonFibers}(v)| < \delta(\tau)$, $\delta(r) \le \lambda(\tau) + k$. |

## Prior Art, Provenance, and Attribution

This repository is a source-based formalization that adapts and strengthens prior mathematical results in synchronizing automata theory, written independently in Lean 4.35.0 over Mathlib. We explicitly distinguish three layers: (a) the prior mathematical results adapted or used as background, (b) our independently written Lean 4.35.0 codebase, and (c) the new bounds and explicit witness family proved here relative to the named prior results.

### (a) Prior Results Adapted and Background Literature

Ján Černý (1964) introduced the extremal $n$-state automata with reset threshold $(n - 1)^2$ and posed the conjecture $\operatorname{rt}(A) \le (n - 1)^2$ (verified exhaustively for small binary automata by Kisielewicz, Kowalski, and Szykuła, [`arXiv:1607.04025`](https://doi.org/10.48550/arXiv.1607.04025)).

**Directly adapted prior sources (`relationship: adapts` in `formalization.yaml`):**

- **Hexagon preprint [`2611.00932v1`](https://hexagonmath.org/works/2611.00932v1) (November 2026, unrefereed, listed as `no-human-author-claimed`, sponsor Anton Borisov; accompanied by the Lean 4.36.0 repository `cerny-lean` v1.0.0, [`doi:10.5281/zenodo.24463928`](https://doi.org/10.5281/zenodo.24463928))**: introduces the singularity-free whole-block compression cap, rational Bernstein payment polynomials, common-neighbor preimage lifting, and the global exact-transversal bound $\delta(r) \le \lambda(r) + r + 1$, proving:
  1. an existential sub-$\frac{7}{48}$ asymptotic bound $(\frac{7}{48} - \delta) n^3$ (witnessed internally in `cerny-lean` v1.0.0 at $\delta = 1 / (4000 \cdot 50 \cdot 10^{14} \cdot 2^{10^8})$),
  2. the explicit all-$n$ bound $\frac{24646}{149769} n^3 + 50 n^2 \approx 0.164560\,n^3 + 50 n^2$, and
  3. $\delta(r) \le \lambda(r) + r + 1$ for $1 \le r$ with $r + 1 < n$ (retained internally with attribution as a corollary in `PinFranklAndAvoiding.lean` and not selected in `comparator.json`).
- **Shitov (2019, [`arXiv:1901.06542`](https://doi.org/10.48550/arXiv.1901.06542))**: proves the cheap-gap inequality $\delta(r) \le \lambda(\tau) + 2r$ (for $1 \le r$, $2r + 2 \le n$, $\tau + 1 < n$, and $2r < \delta(\tau)$) and the cubic bound $\frac{8257}{49923} n^3 + o(n^3) \approx 0.165395\,n^3$.

**Background sources and related formalizations:**

- **Frankl (1982, [`doi:10.1016/s0195-6698(82)80025-5`](https://doi.org/10.1016/s0195-6698%2882%2980025-5)) and Pin (1983, [`doi:10.1016/s0304-0208(08)73432-7`](https://doi.org/10.1016/s0304-0208%2808%2973432-7))**: $\operatorname{rt}(A) \le \frac{n^3 - n}{6}$ via $\delta(r) \le \binom{r + 2}{2}$. Proved internally from first principles over $\mathbb{Q}$ in `CernyCubicResetBound/PinFranklAndAvoiding.lean` (not selected in `comparator.json`).
- **Szykuła (2018, [`arXiv:1702.05455`](https://doi.org/10.48550/arXiv.1702.05455))**: avoiding-word technique yielding $\frac{114}{685} n^3 + O(n^2) \approx 0.1664\,n^3$ (and $\frac{85059}{511104} n^3 + o(n^3)$).
- **Hexagon preprints [`2611.00172v1`](https://hexagonmath.org/works/2611.00172v1) and [`2611.00506v1`](https://hexagonmath.org/works/2611.00506v1) (November 2026, unrefereed, listed as `no-human-author-claimed`, sponsor Sungbin Hong)**: merge-graph degree transport giving $\frac{8242}{49923} n^3 + O(n^2) \approx 0.165094\,n^3$ and arithmetic-progression plateau telescoping giving $\frac{7}{48} n^3 + o(n^3) \approx 0.145833\,n^3$.
- **Related formalizations**: `cerny-lean` v1.0.0 ([`doi:10.5281/zenodo.24463928`](https://doi.org/10.5281/zenodo.24463928), Lean 4.36.0) accompanies `2611.00932v1`; `PALOMAR-2026-12-06-000045` formalizes $\lfloor \frac{8257}{49923} n^3 + \frac{1}{5} n^2 \rfloor$ conditional on Frankl (1982) as an axiom alongside exact small-$n$ bounds; `PALOMAR-2026-11-29-000015` proves Černý's conjecture for quasi-Eulerian automata of degree one.

### (b) Independently Written Lean 4.35.0 Codebase

All Lean 4.35.0 definitions, auxiliary lemmas, and proofs in this repository are written independently from scratch over Mathlib without reusing Lean code from `cerny-lean` v1.0.0 or from the related Palomar Registry entries. All supporting ingredients (Pin–Frankl over $\mathbb{Q}$, Szykuła's avoiding-word lemma, merge-graph degree transport, AP plateau telescoping, block-compression caps, Bernstein payment certificates, and common-neighbor preimage lifting) are proved internally under only the three standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

### (c) New Bounds and Explicit Witness Family Proved Here

Relative specifically to the explicitly cited benchmarks above (with no claim regarding unindexed or uncited works), the seven selected theorems in `comparator.json` establish:

- **Explicit sub-`7 / 48` asymptotic saving (Theorems 1–2, strengthening `2611.00932v1`)**: replaces the existential $\delta > 0$ (witnessed internally in `cerny-lean` v1.0.0 at $1 / (4000 \cdot 50 \cdot 10^{14} \cdot 2^{10^8})$) with concrete rational savings $\frac{121}{10^{15}}$ (with $O(n^2)$ remainder) and $\frac{1}{10^{13}}$ (pure cubic for $n \ge N_0$) directly in the theorem statements by lowering `linearScale` to $Q = 5 \times 10^{11}$, tightening the linear Bernstein payment slope to $\frac{31}{500} c$, extending Branch B's near-bijective preimage-lift band to $c_0 < \frac{61}{250} = 0.244$, and certifying a 23-step (`118`-sub-bin) adaptive dyadic strip schedule.
- **Explicit all-state bound (Theorems 3–4, strengthening `2611.00932v1`)**: establishes $\frac{41}{250} n^3 + 41 n^2$ (strongly connected) and $\frac{41}{250} n^3 + 42 n^2$ (general synchronizing DFAs). Theorem 4 is strictly smaller than `2611.00932v1`'s $\frac{24646}{149769} n^3 + 50 n^2$ for **every** $n \ge 1$ (verified in `ExplicitSmallRemainderBound.lean` as `explicit_bound_lt_borisov_for_all_pos`), strictly below Pin–Frankl $\frac{n^3 - n}{6}$ for all $n \ge 15{,}751$, strictly below Shitov's leading cubic term $\frac{8257}{49923} n^3$ for all $n \ge 30{,}114$ (vs. $59{,}908$ for `2611.00932v1`), and strictly below Hong's `2611.00172v1` leading term $\frac{8242}{49923} n^3$ for all $n \ge 38{,}383$ (vs. $93{,}606$).
- **Source-defect corank-gap inequality and explicit witness family (Theorems 5–6, strengthening `2611.00932v1`)**: replaces $r$ in `2611.00932v1`'s $\delta(r) \le \lambda(r) + r + 1$ with the truncated difference $\max(r - d_1(A), 0)$ (natural-number subtraction of the global source defect $d_1(A)$ truncated at $0$) for all $1 \le r$ with $r + 1 < n$, and constructs the explicit infinite binary synchronizing family `sourceExtendedCernyFour d` ($d \ge 1$) which at $r = d + 1 > d$ attains exact equality $\delta(r) = 3 = \lambda(r) + \max(r - d_1(A), 0) + 1$ with arbitrarily large separation $d$ below $\lambda(r) + r + 1 = 3 + d$.
- **Fiber-multiplicity corank-gap extension (Theorem 7, extending Shitov 2019)**: for every synchronizing $n$-state DFA, every target corank $1 \le r$ with $r + 1 < n$, and every $\tau$ with $\tau + 1 < n$, refines Shitov's $2r$ defect term in $\delta(r) \le \lambda(\tau) + 2r$ to the exact non-singleton fiber state count $k = n - |\operatorname{singletonFibers}(v)|$ of any length-$\lambda(r)$ word $v$ of corank at least $r$ satisfying $|\operatorname{singletonFibers}(v)| \ge 2$ and $k < \delta(\tau)$, removing the $2r + 2 \le n$ half-rank restriction whenever $|\operatorname{singletonFibers}(v)| \ge 2$.

## Scope Boundaries and Effective-Domain Disclosure

- **Magnitude of existential constants in Theorems 1–2**: `quadConst` and `thresholdStates` are existential in `Challenge.lean` and witnessed explicitly in `CernyCubicResetBound/BelowSevenFortyEight.lean` by `stronglyConnectedQuadConst + 1` and `asymptoticStateThreshold = 10^15 * (stronglyConnectedQuadConst + 1)`. Because Branch A uses a dyadic calm-step pigeonhole selection over $10^{31}$ steps, both constants are astronomically large ($\ge 2^{10^{31}}$). Practical finite state counts are addressed separately by Theorems 3–4 ($\frac{41}{250} n^3 + 42 n^2$ for all $n \ge 1$).
- **Totalized invariants**: `resetThreshold`, `minCorankLength`, and `corankGap` are defined via `Nat.sInf` on arbitrary finite automata so that `Challenge.lean` contains zero proof terms in its definitions and zero `_private` constants. Every theorem assumes `A.IsSynchronizing` and `[Fintype Q] [Nonempty Q]`, ensuring the infimum sets are nonempty and attained.
- **Natural-number truncated subtraction**: Lean's `ℕ` subtraction `r - A.sourceDefect` in Theorem 5 is truncated at $0$, i.e., $\max(r - d_1(A), 0)$. When $r < d_1(A)$, this term equals $0$ and Theorem 5 yields $\delta(r) \le \lambda(r) + 1$ (ordinary integer subtraction would not hold for $r < d_1(A)$).
- **Open problems outside scope**: Černý's quadratic conjecture $\operatorname{rt}(A) \le (n - 1)^2$ and any general subcubic bound $o(n^3)$ remain open and outside the scope of this repository.

## Repository Layout

- `Challenge.lean`: self-contained statement file importing only Mathlib (`ChallengeDefs` core definitions + the seven `sorry`-stubbed headline theorems).
- `Solution.lean`: entry point re-exporting `CernyCubicResetBound`.
- `CernyCubicResetBound/ChallengeDefs.lean`: shared core definitions (byte-identical header and definition prefix with `Challenge.lean`).
- `CernyCubicResetBound/AutomataAndCorank.lean`: word evaluation, subset image/preimage calculus, strongly connected shortest paths, sink-SCC reduction, and corank sequences.
- `CernyCubicResetBound/PinFranklAndAvoiding.lean`: Pin–Frankl polynomial-tensor proof over $\mathbb{Q}$, linear pushforward stabilization obstruction, source-defect exact-transversal bound, infinite family `sourceExtendedCernyFour`, Szykuła avoiding words, and fiber-multiplicity cheap-gap theorem.
- `CernyCubicResetBound/MergeGraphsAndBlockCap.lean`: calm-step pigeonhole lemma, $t$-merge graphs, Hong's degree transport, AP plateau inequality, 38-bin dyadic prefix bound, and singularity-free whole-block compression cap.
- `CernyCubicResetBound/WordCapAndPreimageLift.lean`: rational Bernstein payment certificates at `linearScale = 5 * 10^11`, unified word-cap saving, Branch A bound, common-neighbor preimage lifting, and extended `61 / 250` Branch B bound.
- `CernyCubicResetBound/BelowSevenFortyEight.lean`: 23-step (`118`-sub-bin) adaptive moderate-corank schedule and Theorems 1–2.
- `CernyCubicResetBound/ExplicitSmallRemainderBound.lean`: crossover prefix + 103-leaf adaptive decision tree proving Theorems 3–4 plus explicit rational comparison lemmas.
- `comparator.json`, `formalization.yaml`, `.zenodo.json`, `.github/workflows/palomar-preflight.yml`: Palomar Registry and Zenodo metadata and mechanical preflight configuration.

## Local Build and Verification

```bash
lake build Challenge Solution
```

With Lean 4.35.0's built-in comparator (`lake comparator`):

```bash
lake comparator --config comparator.json
```

## License

MIT — see [`LICENSE`](LICENSE).
