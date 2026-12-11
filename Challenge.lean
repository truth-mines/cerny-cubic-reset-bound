module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Image
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Order.Lattice.Nat

/-!
# Sub-`7 / 48` Asymptotic, Explicit All-`n`, and Corank-Gap Reset-Threshold Bounds for Synchronizing Automata

This challenge file states seven machine-checked theorems on reset thresholds and corank-length
gaps of complete synchronizing deterministic finite automata (DFAs) over arbitrary alphabets:

1. **Asymptotic sub-`7 / 48` quadratic-remainder bound**
   (`exists_quad_resetThreshold_le_sub_121_ten_pow_fifteen`): there exists `quadConst : ℕ` such
   that every synchronizing DFA on `n ≥ 1` states satisfies
   `rt(A) ≤ (7 / 48 - 121 / 10^15) n^3 + quadConst * n^2`.
2. **Asymptotic sub-`7 / 48` pure cubic bound**
   (`exists_threshold_resetThreshold_le_sub_ten_pow_thirteen`): there exists `thresholdStates : ℕ`
   such that every synchronizing DFA on `n ≥ thresholdStates` states satisfies
   `rt(A) ≤ (7 / 48 - 1 / 10^13) n^3`.
3. **Explicit all-`n` small-remainder bound (strongly connected case)**
   (`Automaton.stronglyConnected_resetThreshold_le_fortyOne_twoFifty`): every strongly connected
   synchronizing DFA on `n ≥ 1` states satisfies `rt(A) ≤ (41 / 250) n^3 + 41 n^2`.
4. **Explicit all-`n` small-remainder bound (general case)**
   (`Automaton.resetThreshold_le_fortyOne_twoFifty`): every synchronizing DFA on `n ≥ 1` states
   satisfies `rt(A) ≤ (41 / 250) n^3 + 42 n^2`.
5. **Source-defect exact-transversal corank-gap bound**
   (`Automaton.corankGap_le_minCorankLength_add_sub_sourceDefect`): for every synchronizing DFA on
   `n` states and every `1 ≤ r` with `r + 1 < n`, `δ(r) ≤ λ(r) + max(r - d₁(A), 0) + 1` (written
   in Lean via natural-number subtraction `r - A.sourceDefect` truncated at `0`), where
   `d₁(A) = n - |U₁(A)|` counts in-degree-zero source states.
6. **Exact tightness and arbitrarily large separation for the source-defect bound**
   (`exists_automaton_strict_sourceDefect_improvement`): for every `d ≥ 1`, the `(d + 4)`-state
   binary synchronizing DFA `sourceExtendedCernyFour d` has `d₁(A) = d`, `λ(d + 1) = 1`, and at
   `r = d + 1 > d` attains exact equality `δ(r) = 3 = λ(r) + max(r - d₁(A), 0) + 1`, strictly
   improving `λ(r) + r + 1 = 3 + d` by `d` (and simultaneously witnessing non-vacuity of the DFA
   definitions at every state count `d + 4`).
7. **Fiber-multiplicity cheap-gap theorem**
   (`Automaton.corankGap_le_minCorankLength_add_nonSingletonDefect`): for every synchronizing DFA
   on `n` states, every target corank `1 ≤ r` with `r + 1 < n`, every `τ` with `τ + 1 < n`, and
   any length-`λ(r)` word `v` of corank at least `r` satisfying `|singletonFibers(v)| ≥ 2` and
   `k = n - |singletonFibers(v)| < δ(τ)`, `δ(r) ≤ λ(τ) + k`.

## Scope and definition notes

- `resetThreshold`, `minCorankLength`, and `corankGap` are totalized via `Nat.sInf` on arbitrary
  finite automata; every theorem restricts to genuine synchronizing DFAs (`A.IsSynchronizing`) on
  nonempty finite state sets (`[Fintype Q] [Nonempty Q]`), where the infimum sets are nonempty and
  attained by minimal-length words.
- Natural-number subtraction (`-` on `ℕ`) is truncated at `0`; in particular, the term
  `r - A.sourceDefect` in Theorem 5 denotes `max(r - d₁(A), 0)` (when `r < d₁(A)`, it evaluates to
  `0`, giving `δ(r) ≤ λ(r) + 1`).
- In Theorems 1 and 2, `quadConst` and `thresholdStates` are existential in the challenge statement;
  the proof constructs explicit witnesses via a dyadic calm-step pigeonhole selection, whose values
  are astronomically large (`≥ 2^(10^31)`). Practical finite state counts are addressed separately
  by Theorems 3 and 4 (`(41 / 250) n^3 + 42 n^2` for all `n ≥ 1`).
- Černý's quadratic conjecture `rt(A) ≤ (n - 1)^2` and any general subcubic bound `o(n^3)` remain
  open and outside scope.
-/

@[expose] public section

namespace CernyCubicResetBound

/-- A complete deterministic finite automaton on state type `Q` over input alphabet `α`. -/
structure Automaton (Q α : Type*) where
  /-- Single-letter transition function. -/
  step : Q → α → Q

namespace Automaton

/-- Extend `A.step` to words `w : List α` acting from the right on states. -/
def eval {Q α : Type*} (A : Automaton Q α) (q : Q) (w : List α) : Q :=
  w.foldl A.step q

/-- Image of a finite state set `S` under a word `w`. -/
def image {Q α : Type*} [DecidableEq Q] (A : Automaton Q α) (S : Finset Q) (w : List α) :
    Finset Q :=
  S.image (fun q => A.eval q w)

/-- A word `w` resets `A` if it sends every state to a single common state. -/
def IsResetWord {Q α : Type*} (A : Automaton Q α) (w : List α) : Prop :=
  ∃ target : Q, ∀ q : Q, A.eval q w = target

/-- `A` is synchronizing if it admits at least one reset word. -/
def IsSynchronizing {Q α : Type*} (A : Automaton Q α) : Prop :=
  ∃ w : List α, A.IsResetWord w

/-- `A` is strongly connected if every state reaches every state by some word. -/
def IsStronglyConnected {Q α : Type*} (A : Automaton Q α) : Prop :=
  ∀ src dst : Q, ∃ w : List α, A.eval src w = dst

/-- Minimum length of a reset word of `A`. -/
noncomputable def resetThreshold {Q α : Type*} [Fintype Q] [DecidableEq Q]
    (A : Automaton Q α) : ℕ :=
  sInf {len : ℕ | ∃ w : List α, w.length = len ∧ (A.image Finset.univ w).card ≤ 1}

/-- Minimum length of a word whose image has corank at least `r` (size at most `card Q - r`). -/
noncomputable def minCorankLength {Q α : Type*} [Fintype Q] [DecidableEq Q]
    (A : Automaton Q α) (r : ℕ) : ℕ :=
  sInf {len : ℕ | ∃ w : List α, w.length = len ∧ (A.image Finset.univ w).card + r ≤ Fintype.card Q}

/-- Consecutive corank-length gap `δ(r) = λ(r + 1) - λ(r)`. -/
noncomputable def corankGap {Q α : Type*} [Fintype Q] [DecidableEq Q]
    (A : Automaton Q α) (r : ℕ) : ℕ :=
  A.minCorankLength (r + 1) - A.minCorankLength r

/-- One-step reachable states `U₁(A)`: states occurring in the image of at least one single-letter
transition. -/
noncomputable def oneStepImage {Q α : Type*} [Fintype Q] (A : Automaton Q α) : Finset Q :=
  open Classical in
  Finset.univ.filter (fun dst => ∃ src : Q, ∃ sym : α, A.step src sym = dst)

/-- Global one-step source defect `d₁(A) = card Q - card (oneStepImage A)`: number of states with
in-degree zero across all letters. -/
noncomputable def sourceDefect {Q α : Type*} [Fintype Q] (A : Automaton Q α) : ℕ :=
  Fintype.card Q - A.oneStepImage.card

/-- Union of all singleton fibers of `A.eval · w`: states `q ∈ Q` with no other `p ≠ q`
mapping to `A.eval q w`. -/
def singletonFibers {Q α : Type*} [Fintype Q] [DecidableEq Q]
    (A : Automaton Q α) (w : List α) : Finset Q :=
  Finset.univ.filter (fun q => (Finset.univ.filter (fun p => A.eval p w = A.eval q w)).card = 1)

end Automaton

/-- Source-extended four-state Černý automaton on `Fin (d + 4)` over `Bool`:
states `0, …, d - 1` are in-degree-zero source states sent to `d + 1` under both letters (`false`
and `true`), while the four states `{d, d + 1, d + 2, d + 3}` form the classical 4-state Černý
automaton `𝒞₄` (`false` merges `0, …, d ↦ d + 1` and fixes `d + 1, d + 2, d + 3`; `true` sends
`0, …, d - 1 ↦ d + 1` and cyclically shifts `d ↦ d + 1 ↦ d + 2 ↦ d + 3 ↦ d`). -/
def sourceExtendedCernyFour (d : ℕ) : Automaton (Fin (d + 4)) Bool where
  step q sym :=
    if sym then
      ⟨d + ((q.val - d + 1) % 4), Nat.add_lt_add_left (Nat.mod_lt _ (Nat.zero_lt_succ 3)) d⟩
    else
      if q.val ≤ d then ⟨d + 1, Nat.add_lt_add_left (Nat.succ_lt_succ (Nat.zero_lt_succ 2)) d⟩
      else q

/-- **General sub-`7 / 48` cubic bound with quadratic remainder**: there exists `quadConst : ℕ`
such that every synchronizing DFA on `n ≥ 1` states over an arbitrary alphabet satisfies
`resetThreshold(A) ≤ (7 / 48 - 121 / 10^15) n^3 + quadConst * n^2`. -/
theorem exists_quad_resetThreshold_le_sub_121_ten_pow_fifteen :
    ∃ quadConst : ℕ,
      ∀ {Q α : Type*} [Fintype Q] [DecidableEq Q] [Nonempty Q]
        (A : Automaton Q α),
        A.IsSynchronizing →
        (A.resetThreshold : ℚ) ≤
          (7 / 48 - 121 / 10 ^ 15 : ℚ) * (Fintype.card Q : ℚ) ^ 3 +
            (quadConst : ℚ) * (Fintype.card Q : ℚ) ^ 2 := by
  sorry

/-- **Asymptotic sub-`7 / 48` cubic reset-threshold theorem (`1 / 10^13` saving)**: there exists
`thresholdStates : ℕ` such that every synchronizing DFA on `n ≥ thresholdStates` states over an
arbitrary alphabet satisfies `resetThreshold(A) ≤ (7 / 48 - 1 / 10^13) n^3`. -/
theorem exists_threshold_resetThreshold_le_sub_ten_pow_thirteen :
    ∃ thresholdStates : ℕ,
      ∀ {Q α : Type*} [Fintype Q] [DecidableEq Q] [Nonempty Q]
        (A : Automaton Q α),
        A.IsSynchronizing →
        thresholdStates ≤ Fintype.card Q →
        (A.resetThreshold : ℚ) ≤
          (7 / 48 - 1 / 10 ^ 13 : ℚ) * (Fintype.card Q : ℚ) ^ 3 := by
  sorry

namespace Automaton

/-- **Explicit all-`n` small-remainder cubic bound (strongly connected case)**: every strongly
connected synchronizing DFA on `n ≥ 1` states over an arbitrary alphabet satisfies
`resetThreshold(A) ≤ (41 / 250) n^3 + 41 n^2`. -/
theorem stronglyConnected_resetThreshold_le_fortyOne_twoFifty {Q α : Type*}
    [Fintype Q] [DecidableEq Q] [Nonempty Q]
    (A : Automaton Q α) (hSC : A.IsStronglyConnected) (hSync : A.IsSynchronizing) :
    (A.resetThreshold : ℚ) ≤
      (41 / 250 : ℚ) * (Fintype.card Q : ℚ) ^ 3 + 41 * (Fintype.card Q : ℚ) ^ 2 := by
  sorry

/-- **Explicit all-`n` small-remainder cubic bound (general case)**: every synchronizing DFA on
`n ≥ 1` states over an arbitrary alphabet satisfies
`resetThreshold(A) ≤ (41 / 250) n^3 + 42 n^2`. -/
theorem resetThreshold_le_fortyOne_twoFifty {Q α : Type*}
    [Fintype Q] [DecidableEq Q] [Nonempty Q]
    (A : Automaton Q α) (hSync : A.IsSynchronizing) :
    (A.resetThreshold : ℚ) ≤
      (41 / 250 : ℚ) * (Fintype.card Q : ℚ) ^ 3 + 42 * (Fintype.card Q : ℚ) ^ 2 := by
  sorry

/-- **Source-defect exact-transversal corank-gap bound**: for every synchronizing DFA `A` on `n`
states and every `1 ≤ r` with `r + 1 < n`, `δ(r) ≤ λ(r) + max(r - sourceDefect A, 0) + 1`, where
`r - A.sourceDefect` uses natural-number subtraction truncated at `0`. -/
theorem corankGap_le_minCorankLength_add_sub_sourceDefect {Q α : Type*}
    [Fintype Q] [DecidableEq Q] [Nonempty Q]
    (A : Automaton Q α) (hSync : A.IsSynchronizing)
    {r : ℕ} (hrPos : 1 ≤ r) (hrLt : r + 1 < Fintype.card Q) :
    A.corankGap r ≤ A.minCorankLength r + (r - A.sourceDefect) + 1 := by
  sorry

/-- **Fiber-multiplicity cheap-gap theorem**: for every synchronizing DFA `A` on `n = card Q`
states, every target corank `1 ≤ r` with `r + 1 < n`, every `tau` with `tau + 1 < n`, and any word
`targetWord` of length `λ(r)` and corank at least `r` with at least two singleton fibers and
non-singleton fiber state count `k = n - card (singletonFibers A targetWord) < δ(tau)`,
`δ(r) ≤ λ(tau) + k`. -/
theorem corankGap_le_minCorankLength_add_nonSingletonDefect {Q α : Type*}
    [Fintype Q] [DecidableEq Q] [Nonempty Q]
    (A : Automaton Q α) (hSync : A.IsSynchronizing)
    {r tau : ℕ} (hrPos : 1 ≤ r) (hrLt : r + 1 < Fintype.card Q)
    (hTauLt : tau + 1 < Fintype.card Q)
    (targetWord : List α)
    (hTargetLen : targetWord.length = A.minCorankLength r)
    (hTargetCard : (A.image Finset.univ targetWord).card + r ≤ Fintype.card Q)
    (hSingGeTwo : 2 ≤ (A.singletonFibers targetWord).card)
    (hLargeGap : Fintype.card Q - (A.singletonFibers targetWord).card < A.corankGap tau) :
    A.corankGap r ≤
      A.minCorankLength tau + (Fintype.card Q - (A.singletonFibers targetWord).card) := by
  sorry

end Automaton

/-- **Tightness and arbitrarily large strict separation for the source-defect bound**: for every
`d ≥ 1`, the `(d + 4)`-state synchronizing binary automaton `sourceExtendedCernyFour d` has
`sourceDefect = d` and at corank `r = d + 1 > d` satisfies
`δ(r) = 3 = λ(r) + max(r - sourceDefect, 0) + 1` (with `r - d = 1` in `ℕ`), attaining equality
while strictly improving `λ(r) + r + 1 = 3 + d` by `d`. -/
theorem exists_automaton_strict_sourceDefect_improvement (d : ℕ) (hdPos : 1 ≤ d) :
    let A := sourceExtendedCernyFour d
    let r := d + 1
    A.IsSynchronizing ∧
    1 ≤ r ∧
    r + 1 < Fintype.card (Fin (d + 4)) ∧
    A.sourceDefect = d ∧
    A.minCorankLength r = 1 ∧
    A.corankGap r = 3 ∧
    A.corankGap r = A.minCorankLength r + (r - A.sourceDefect) + 1 ∧
    A.minCorankLength r + (r - A.sourceDefect) + 1 + d = A.minCorankLength r + r + 1 ∧
    A.minCorankLength r + (r - A.sourceDefect) + 1 < A.minCorankLength r + r + 1 := by
  sorry

end CernyCubicResetBound
