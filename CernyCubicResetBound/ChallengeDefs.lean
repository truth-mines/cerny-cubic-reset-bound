module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Image
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Order.Lattice.Nat

/-!
# Shared Definitions for Cubic Reset-Threshold and Corank-Gap Bounds

Core definitions shared between `Challenge.lean` and the proof modules under
`CernyCubicResetBound`: complete deterministic finite automata, word evaluation, subset image,
reset words, strong connectivity, reset threshold, minimum corank-length sequence `λ(r)`,
corank gaps `δ(r)`, one-step reachable image and source defect `d₁(A)`, singleton fibers of a
word, and the infinite source-extended 4-state Černý family `sourceExtendedCernyFour`.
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

end CernyCubicResetBound
