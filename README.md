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
| 5 | `CernyCubicResetBound.Automaton.corankGap_le_minCorankLength_add_sub_sourceDefect` | For every synchronizing $n$-state DFA and $1 \le r \le n - 2$, $\delta(r) \le \lambda(r) + (r - d_1(A)) + 1$, where $d_1(A) = n - |U_1(A)|$ counts in-degree-zero source states. |
| 6 | `CernyCubicResetBound.exists_automaton_strict_sourceDefect_improvement` | For every $d \ge 1$, the $(d + 4)$-state binary synchronizing DFA `sourceExtendedCernyFour d` has $d_1 = d$, $\lambda(d + 1) = 1$, and exact equality $\delta(d + 1) = 3 = \lambda(d + 1) + ((d + 1) - d) + 1$, strictly improving $\lambda(r) + r + 1 = 3 + d$ by $d$. |
| 7 | `CernyCubicResetBound.Automaton.corankGap_le_minCorankLength_add_nonSingletonDefect` | For any length-$\lambda(r)$ corank-$r$ word $v$ with $|\operatorname{singletonFibers}(v)| \ge 2$ and $k = n - |\operatorname{singletonFibers}(v)| < \delta(\tau)$, $\delta(r) \le \lambda(\tau) + k$. |

## Prior Art, Attribution, and Cited Benchmark Comparisons

Ján Černý (1964) introduced the extremal $n$-state automata with reset threshold $(n - 1)^2$ and posed the conjecture $\operatorname{rt}(A) \le (n - 1)^2$ (verified exhaustively for small binary automata by Kisielewicz, Kowalski, and Szykuła, [`arXiv:1607.04025`](https://doi.org/10.48550/arXiv.1607.04025)). Our formalization builds mathematically on the following explicitly cited line of cubic upper bounds and corank-gap methods:

- **Frankl (1982, [`doi:10.1016/s0195-6698(82)80025-5`](https://doi.org/10.1016/s0195-6698%2882%2980025-5)) and Pin (1983, [`doi:10.1016/s0304-0208(08)73432-7`](https://doi.org/10.1016/s0304-0208%2808%2973432-7))**: $\operatorname{rt}(A) \le \frac{n^3 - n}{6}$ via $\delta(r) \le \binom{r + 2}{2}$. Proved internally from first principles over $\mathbb{Q}$ in `CernyCubicResetBound/PinFranklAndAvoiding.lean` (not selected in `comparator.json`).
- **Szykuła (2018, [`arXiv:1702.05455`](https://doi.org/10.48550/arXiv.1702.05455))**: avoiding-word technique yielding $\frac{114}{685} n^3 + O(n^2) \approx 0.1664\,n^3$ (and $\frac{85059}{511104} n^3 + o(n^3)$).
- **Shitov (2019, [`arXiv:1901.06542`](https://doi.org/10.48550/arXiv.1901.06542))**: cheap-gap inequality $\delta(r) \le \lambda(\tau) + 2r$ (for $2r + 2 \le n$, $2r < \delta(\tau)$) yielding $\frac{8257}{49923} n^3 + o(n^3) \approx 0.165395\,n^3$.
- **Hong (November 2026, unrefereed Hexagon preprints [`2611.00172v1`](https://hexagonmath.org/works/2611.00172v1) and [`2611.00506v1`](https://hexagonmath.org/works/2611.00506v1), listed as `no-human-author-claimed`, sponsor Sungbin Hong)**: merge-graph degree transport giving $\frac{8242}{49923} n^3 + O(n^2) \approx 0.165094\,n^3$ and arithmetic-progression plateau telescoping giving $\frac{7}{48} n^3 + o(n^3) \approx 0.145833\,n^3$.
- **Borisov (November 2026, unrefereed Hexagon preprint [`2611.00932v1`](https://hexagonmath.org/works/2611.00932v1), sponsor Anton Borisov; Lean 4.36.0 formalization [`doi:10.5281/zenodo.24463928`](https://doi.org/10.5281/zenodo.24463928))**: introduces the singularity-free whole-block compression cap, rational Bernstein payment polynomials, common-neighbor preimage lifting, and the global exact-transversal bound $\delta(r) \le \lambda(r) + r + 1$, proving:
  1. an existential sub-$\frac{7}{48}$ asymptotic bound $(\frac{7}{48} - \delta) n^3$ (witnessed internally in `cerny-lean` v1.0.0 at $\delta = 1 / (4000 \cdot 50 \cdot 10^{14} \cdot 2^{10^8})$),
  2. the explicit all-$n$ bound $\frac{24646}{149769} n^3 + 50 n^2 \approx 0.164560\,n^3 + 50 n^2$, and
  3. $\delta(r) \le \lambda(r) + r + 1$ for $1 \le r \le n - 2$ (retained internally with attribution as a corollary in `PinFranklAndAvoiding.lean` and not selected in `comparator.json`).
- **Related Palomar Registry entries**: `PALOMAR-2026-12-06-000045` formalizes $\lfloor \frac{8257}{49923} n^3 + \frac{1}{5} n^2 \rfloor$ conditional on Frankl (1982) as an axiom alongside exact small-$n$ bounds; `PALOMAR-2026-11-29-000015` proves Černý's conjecture for quasi-Eulerian automata of degree one.

Compared specifically against the explicitly cited benchmarks above (with no claim regarding unindexed or uncited works):

- **Asymptotic sub-`7 / 48` margin**: Theorems 1–2 establish concrete rational savings $\frac{121}{10^{15}}$ (with $O(n^2)$ remainder) and $\frac{1}{10^{13}}$ (pure cubic for $n \ge N_0$) directly in the theorem statements by lowering `linearScale` to $Q = 5 \times 10^{11}$, tightening the linear Bernstein payment slope to $\frac{31}{500} c$, extending Branch B's near-bijective preimage-lift band to $c_0 < \frac{61}{250} = 0.244$, and certifying a 23-step (`118`-sub-bin) adaptive dyadic strip schedule.
- **Explicit all-`n` bound**: Theorem 4 ($\frac{41}{250} n^3 + 42 n^2$) is strictly smaller than Borisov's $\frac{24646}{149769} n^3 + 50 n^2$ for **every** $n \ge 1$ (verified in `ExplicitSmallRemainderBound.lean` as `explicit_bound_lt_borisov_for_all_pos`), strictly below Pin–Frankl $\frac{n^3 - n}{6}$ for all $n \ge 15{,}751$, strictly below Shitov's leading cubic term $\frac{8257}{49923} n^3$ for all $n \ge 30{,}114$ (vs. $59{,}908$ for Borisov's all-$n$ bound), and strictly below Hong's `2611.00172v1` leading term $\frac{8242}{49923} n^3$ for all $n \ge 38{,}383$ (vs. $93{,}606$).
- **Corank-gap sharpenings**: Theorems 5–6 subtract the global source defect $d_1(A)$ from Borisov's $\lambda(r) + r + 1$ and certify exact equality with arbitrarily large separation $d \ge 1$ on `sourceExtendedCernyFour d`; Theorem 7 refines Shitov's $2r$ defect term to the exact non-singleton fiber state count $n - |\operatorname{singletonFibers}(v)|$ and removes the $2r + 2 \le n$ half-rank restriction whenever $|\operatorname{singletonFibers}(v)| \ge 2$.

## Scope Boundaries and Effective-Domain Disclosure

- **Magnitude of existential constants in Theorems 1–2**: `quadConst` and `thresholdStates` are existential in `Challenge.lean` and witnessed explicitly in `CernyCubicResetBound/BelowSevenFortyEight.lean` by `stronglyConnectedQuadConst + 1` and `asymptoticStateThreshold = 10^15 * (stronglyConnectedQuadConst + 1)`. Because Branch A uses a dyadic calm-step pigeonhole selection over $10^{31}$ steps, both constants are astronomically large ($\ge 2^{10^{31}}$). Practical finite state counts are addressed separately by Theorems 3–4 ($\frac{41}{250} n^3 + 42 n^2$ for all $n \ge 1$).
- **Totalized invariants**: `resetThreshold`, `minCorankLength`, and `corankGap` are defined via `Nat.sInf` on arbitrary finite automata so that `Challenge.lean` contains zero proof terms in its definitions and zero `_private` constants. Every theorem assumes `A.IsSynchronizing` and `[Fintype Q] [Nonempty Q]`, ensuring the infimum sets are nonempty and attained.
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

With [Palomar Comparator](https://github.com/leanprover/comparator) installed:

```bash
lake comparator comparator.json
```

## License

MIT — see [`LICENSE`](LICENSE).
