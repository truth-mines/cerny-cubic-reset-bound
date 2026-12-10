module

public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Algebra.Polynomial.Degree.Lemmas
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Data.Finset.Powerset
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Dimension.LinearMap
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.LinearIndependent.Basic
public import Mathlib.LinearAlgebra.StdBasis
public import CernyCubicResetBound.AutomataAndCorank
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Pin–Frankl Polynomial-Tensor Compression, Source-Defect Exact-Transversal Bounds, and Fiber-Multiplicity Avoiding

This module establishes foundational and sharpened corank-gap inequalities for synchronizing DFAs:
1. **Pin–Frankl corank-gap bound** (Frankl 1982; Pin 1983): `δ(r) ≤ (r + 2).choose 2` via symmetric
   univariate Vandermonde polynomial forms over `ℚ`, together with exact binomial telescoping
   `6 * ∑_{r ∈ [a, b)} (r + 2).choose 2 = b (b + 1) (b + 2) - a (a + 1) (a + 2)` and the
   classical cubic bound `6 * rt(A) ≤ n^3 - n`.
2. **Source-defect exact-transversal corank-gap theorem**: adapting and strengthening the global
   exact-transversal bound `δ(r) ≤ λ(r) + r + 1` of Hexagon preprint `2611.00932v1` (Result (3),
   accompanied by `doi:10.5281/zenodo.24463928`) via the global one-step source defect
   `d₁(A) = card Q - card (oneStepImage A)`, we prove
   `δ(r) ≤ λ(r) + max(r - d₁(A), 0) + 1` (written in Lean via natural-number subtraction
   `r - A.sourceDefect` truncated at `0`) unconditionally for every `1 ≤ r` with `r + 1 < n`,
   together with an explicit infinite family of source-extended binary synchronizing automata
   attaining exact equality at `r = d + 1 > d`, `δ(r) = 3 = λ(r) + max(r - d₁(A), 0) + 1` for
   every `d ≥ 1` (strictly improving `λ(r) + r + 1 = 3 + d` by `d`).
3. **Szykuła avoiding-word lemma and fiber-multiplicity cheap-gap theorem**: adapting and extending
   Shitov's cheap-gap bound `δ(r) ≤ λ(τ) + 2 r` (Shitov 2019, `arXiv:1901.06542`; Szykuła 2018),
   for every synchronizing `n`-state DFA, every target corank `1 ≤ r` with `r + 1 < n`, every `τ`
   with `τ + 1 < n`, and any length-`λ(r)` word `v` of corank at least `r` with non-singleton fiber
   state count `k(v) = n - card (singletonFibers A v)` (which satisfies `k(v) ≤ 2 r` whenever `v`
   has exact corank `r`), we prove `δ(r) ≤ λ(τ) + k(v)` whenever `2 ≤ card (singletonFibers A v)`
   and `k(v) < δ(τ)` (removing Shitov's `2 r + 2 ≤ n` half-rank restriction whenever
   `2 ≤ card (singletonFibers A v)`).
-/

@[expose] public section

namespace CernyCubicResetBound

open scoped BigOperators
open Polynomial

/-! ### Exact binomial telescoping for Pin–Frankl sums -/

lemma two_mul_choose_two (m : ℕ) : 2 * m.choose 2 = m * (m - 1) := by
  rw [Nat.choose_two_right]
  have hEven : Even (m * (m - 1)) := Nat.even_mul_pred_self m
  rcases hEven with ⟨halfVal, hHalf⟩
  omega

lemma six_mul_choose_add_two (r : ℕ) :
    6 * (r + 2).choose 2 = (r + 1) * (r + 2) * (r + 3) - r * (r + 1) * (r + 2) := by
  have hTwo := two_mul_choose_two (r + 2)
  have hSub : r + 2 - 1 = r + 1 := by omega
  rw [hSub] at hTwo
  have hSix : 6 * (r + 2).choose 2 = 3 * (2 * (r + 2).choose 2) := by ring
  rw [hSix, hTwo]
  have hExpand :
      (r + 1) * (r + 2) * (r + 3) = r * (r + 1) * (r + 2) + 3 * ((r + 2) * (r + 1)) := by ring
  omega

lemma six_mul_sum_choose_add_two {low high : ℕ} (hLe : low ≤ high) :
    6 * ∑ r ∈ Finset.Ico low high, (r + 2).choose 2 =
      high * (high + 1) * (high + 2) - low * (low + 1) * (low + 2) := by
  induction high with
  | zero =>
      have hZero : low = 0 := Nat.eq_zero_of_le_zero hLe
      subst hZero
      simp
  | succ prev ih =>
      rcases eq_or_lt_of_le hLe with rfl | hLt
      · simp
      · have hLowLe : low ≤ prev := Nat.le_of_lt_succ hLt
        rw [Finset.sum_Ico_succ_top hLowLe, Nat.mul_add, ih hLowLe, six_mul_choose_add_two prev]
        have hMono : low * (low + 1) * (low + 2) ≤ prev * (prev + 1) * (prev + 2) := by
          gcongr
        have hMonoNext :
            prev * (prev + 1) * (prev + 2) ≤ (prev + 1) * (prev + 2) * (prev + 3) := by
          gcongr <;> omega
        have hTop : (prev + 1) * (prev + 1 + 1) * (prev + 1 + 2) =
            (prev + 1) * (prev + 2) * (prev + 3) := by ring
        rw [hTop]
        omega

/-! ### Ordered index pairs and skew set-pair linear independence over `ℚ` -/

/-- Upper-triangular index pairs `(first, second)` in `Fin (r + 1) × Fin (r + 1)`. -/
abbrev UpperIndexPair (r : ℕ) :=
  {pair : Fin (r + 1) × Fin (r + 1) // pair.1.val ≤ pair.2.val}

lemma card_upperIndexPair (r : ℕ) :
    Fintype.card (UpperIndexPair r) = (r + 2).choose 2 := by
  let twoSubsets :=
    {sub : Finset (Fin (r + 2)) // sub ∈ (Finset.univ : Finset (Fin (r + 2))).powersetCard 2}
  have hPowCard : Fintype.card twoSubsets = (r + 2).choose 2 := by
    rw [Fintype.card_coe, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  rw [← hPowCard]
  refine Fintype.card_of_bijective (f := fun pair : UpperIndexPair r =>
    ⟨{pair.val.1.castSucc, pair.val.2.succ}, ?_⟩) ?_
  · rw [Finset.mem_powersetCard]
    refine ⟨Finset.subset_univ _, ?_⟩
    apply Finset.card_pair
    intro hEq
    have hVal : pair.val.1.val = pair.val.2.val + 1 := congrArg Fin.val hEq
    have hLe := pair.property
    omega
  · constructor
    · intro firstPair secondPair hEq
      have hSetEq :
          ({firstPair.val.1.castSucc, firstPair.val.2.succ} : Finset (Fin (r + 2))) =
          {secondPair.val.1.castSucc, secondPair.val.2.succ} :=
        congrArg Subtype.val hEq
      have hFirstLt : firstPair.val.1.val < firstPair.val.2.val + 1 :=
        Nat.lt_succ_of_le firstPair.property
      have hSecondLt : secondPair.val.1.val < secondPair.val.2.val + 1 :=
        Nat.lt_succ_of_le secondPair.property
      have hMemLeft :
          firstPair.val.1.castSucc ∈
            ({secondPair.val.1.castSucc, secondPair.val.2.succ} : Finset (Fin (r + 2))) := by
        rw [← hSetEq]
        simp
      have hMemRight :
          firstPair.val.2.succ ∈
            ({secondPair.val.1.castSucc, secondPair.val.2.succ} : Finset (Fin (r + 2))) := by
        rw [← hSetEq]
        simp
      have hMemLeftRev :
          secondPair.val.1.castSucc ∈
            ({firstPair.val.1.castSucc, firstPair.val.2.succ} : Finset (Fin (r + 2))) := by
        rw [hSetEq]
        simp
      have hMemRightRev :
          secondPair.val.2.succ ∈
            ({firstPair.val.1.castSucc, firstPair.val.2.succ} : Finset (Fin (r + 2))) := by
        rw [hSetEq]
        simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hMemLeft hMemRight hMemLeftRev
      simp only [Finset.mem_insert, Finset.mem_singleton] at hMemRightRev
      have hValLeft : firstPair.val.1.val = secondPair.val.1.val := by
        rcases hMemLeft with hA | hB
        · exact congrArg Fin.val (Fin.castSucc_inj.mp hA)
        · have hV : firstPair.val.1.val = secondPair.val.2.val + 1 := congrArg Fin.val hB
          rcases hMemLeftRev with hC | hD
          · exact (congrArg Fin.val (Fin.castSucc_inj.mp hC)).symm
          · have hW : secondPair.val.1.val = firstPair.val.2.val + 1 := congrArg Fin.val hD
            omega
      have hValRight : firstPair.val.2.val = secondPair.val.2.val := by
        rcases hMemRight with hA | hB
        · have hV : firstPair.val.2.val + 1 = secondPair.val.1.val := congrArg Fin.val hA
          omega
        · have hV : firstPair.val.2.val + 1 = secondPair.val.2.val + 1 := congrArg Fin.val hB
          omega
      apply Subtype.ext
      exact Prod.ext (Fin.ext hValLeft) (Fin.ext hValRight)
    · rintro ⟨sub, hSub⟩
      rw [Finset.mem_powersetCard] at hSub
      rcases Finset.card_eq_two.mp hSub.2 with ⟨elemA, elemB, hNe, rfl⟩
      have construct_from_lt :
          ∀ lowElem highElem : Fin (r + 2),
            lowElem.val < highElem.val →
            ∃ pair : UpperIndexPair r,
              ({pair.val.1.castSucc, pair.val.2.succ} : Finset (Fin (r + 2))) =
                {lowElem, highElem} := by
        intro lowElem highElem hLt
        have hLowLt : lowElem.val < r + 1 := by omega
        have hHighPos : 1 ≤ highElem.val := by omega
        have hHighPredLt : highElem.val - 1 < r + 1 := by omega
        let firstFin : Fin (r + 1) := ⟨lowElem.val, hLowLt⟩
        let secondFin : Fin (r + 1) := ⟨highElem.val - 1, hHighPredLt⟩
        refine ⟨⟨(firstFin, secondFin), by dsimp [firstFin, secondFin]; omega⟩, ?_⟩
        have hCast : firstFin.castSucc = lowElem := Fin.ext rfl
        have hSucc : secondFin.succ = highElem := Fin.ext (by dsimp [secondFin]; omega)
        rw [hCast, hSucc]
      rcases lt_trichotomy elemA.val elemB.val with hLt | hEqVal | hGt
      · rcases construct_from_lt elemA elemB hLt with ⟨pair, hPair⟩
        exact ⟨pair, Subtype.ext hPair⟩
      · exact absurd (Fin.ext hEqVal) hNe
      · rcases construct_from_lt elemB elemA hGt with ⟨pair, hPair⟩
        refine ⟨pair, Subtype.ext ?_⟩
        dsimp
        rw [hPair, Finset.pair_comm]

/-- Triangular biorthogonality bound: if vectors `vec : Fin count → (Idx → ℚ)` and linear forms
`form : Fin count → ((Idx → ℚ) →ₗ[ℚ] ℚ)` satisfy `form i (vec i) ≠ 0` and
`form i (vec j) = 0` whenever `j < i`, then `count ≤ Fintype.card Idx`. -/
lemma card_le_of_triangular_forms {Idx : Type*} [Fintype Idx] {count : ℕ}
    (vec : Fin count → (Idx → ℚ))
    (form : Fin count → ((Idx → ℚ) →ₗ[ℚ] ℚ))
    (hDiag : ∀ idx : Fin count, form idx (vec idx) ≠ 0)
    (hLower : ∀ low high : Fin count, low < high → form high (vec low) = 0) :
    count ≤ Fintype.card Idx := by
  have hLinInd : LinearIndependent ℚ vec := by
    rw [linearIndependent_iff']
    intro supp coeff hSumZero elem hElemMem
    by_contra hElemNe
    classical
    let active := supp.filter (fun j => coeff j ≠ 0)
    have hActiveNonempty : active.Nonempty :=
      ⟨elem, Finset.mem_filter.mpr ⟨hElemMem, hElemNe⟩⟩
    let topIdx := active.max' hActiveNonempty
    have hTopActive : topIdx ∈ active := Finset.max'_mem active hActiveNonempty
    have hTopInSupp : topIdx ∈ supp := (Finset.mem_filter.mp hTopActive).1
    have hTopCoeffNe : coeff topIdx ≠ 0 := (Finset.mem_filter.mp hTopActive).2
    have hEvalZero : (form topIdx) (∑ j ∈ supp, coeff j • vec j) = 0 := by
      rw [hSumZero, map_zero]
    rw [map_sum] at hEvalZero
    have hCollapse :
        (∑ j ∈ supp, (form topIdx) (coeff j • vec j)) =
          coeff topIdx * (form topIdx) (vec topIdx) := by
      rw [Finset.sum_eq_single topIdx]
      · simp [map_smul, smul_eq_mul]
      · intro other hOtherInSupp hOtherNe
        simp only [map_smul, smul_eq_mul]
        rcases lt_trichotomy other topIdx with hLt | hEq | hGt
        · rw [hLower other topIdx hLt, mul_zero]
        · exact absurd hEq hOtherNe
        · have hNotActive : other ∉ active := by
            intro hInAct
            exact not_le_of_gt hGt (Finset.le_max' active other hInAct)
          have hCoeffZero : coeff other = 0 := by
            by_contra hNeZ
            exact hNotActive (Finset.mem_filter.mpr ⟨hOtherInSupp, hNeZ⟩)
          rw [hCoeffZero, zero_mul]
      · intro hNotIn
        exact absurd hTopInSupp hNotIn
    rw [hCollapse] at hEvalZero
    exact mul_ne_zero hTopCoeffNe (hDiag topIdx) hEvalZero
  have hCardLe := hLinInd.fintype_card_le_finrank
  simpa [Fintype.card_fin, Module.finrank_pi] using hCardLe

/-- Frankl's skew set-pairs inequality for `2`-element sets `A_i = {leftPt i, rightPt i}` and
`r`-element sets `B_j`: if `{leftPt i, rightPt i}` is disjoint from `B_i` and meets `B_j` for
every `j < i`, then the length of the sequence is at most `(r + 2).choose 2`. -/
lemma frankl_two_uniform_skew_bound {Q : Type*} [Fintype Q] [DecidableEq Q]
    {r count : ℕ}
    (leftPt rightPt : Fin count → Q)
    (compSet : Fin count → Finset Q)
    (hCardComp : ∀ idx : Fin count, (compSet idx).card = r)
    (hDisjointDiag : ∀ idx : Fin count, leftPt idx ∉ compSet idx ∧ rightPt idx ∉ compSet idx)
    (hMeetLower : ∀ low high : Fin count, low < high →
      leftPt high ∈ compSet low ∨ rightPt high ∈ compSet low) :
    count ≤ (r + 2).choose 2 := by
  let equivFin := Fintype.equivFin Q
  let coord : Q → ℚ := fun q => ((equivFin q).val : ℚ)
  have hCoordInj : Function.Injective coord := by
    intro p q hEq
    have hNat : (equivFin p).val = (equivFin q).val := Nat.cast_injective hEq
    exact equivFin.injective (Fin.ext hNat)
  let rootPoly : Fin count → Polynomial ℚ :=
    fun j => ∏ b ∈ compSet j, (Polynomial.X - Polynomial.C (coord b))
  have hPolyDeg : ∀ j : Fin count, (rootPoly j).natDegree = r := by
    intro j
    rw [Polynomial.natDegree_prod_of_monic]
    · simp [hCardComp j]
    · intro b _
      exact Polynomial.monic_X_sub_C (coord b)
  have hPolyEvalEqSum : ∀ (j : Fin count) (t : ℚ),
      (rootPoly j).eval t = ∑ degIdx : Fin (r + 1), (rootPoly j).coeff degIdx.val * t ^ degIdx.val := by
    intro j t
    have hDegLt : (rootPoly j).natDegree < r + 1 := by
      rw [hPolyDeg j]
      omega
    rw [Polynomial.eval_eq_sum_range' hDegLt, ← Fin.sum_univ_eq_sum_range]
  have hPolyEvalZeroIff : ∀ (j : Fin count) (q : Q),
      (rootPoly j).eval (coord q) = 0 ↔ q ∈ compSet j := by
    intro j q
    rw [Polynomial.eval_prod]
    simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, Finset.prod_eq_zero_iff,
      sub_eq_zero]
    constructor
    · rintro ⟨b, hbMem, hCoordEq⟩
      exact (hCoordInj hCoordEq) ▸ hbMem
    · intro hqMem
      exact ⟨q, hqMem, rfl⟩
  let vec : Fin count → (UpperIndexPair r → ℚ) :=
    fun j pair => (rootPoly j).coeff pair.val.1.val * (rootPoly j).coeff pair.val.2.val
  let weight : Fin count → UpperIndexPair r → ℚ :=
    fun i pair =>
      if pair.val.1 = pair.val.2 then
        (coord (leftPt i)) ^ pair.val.1.val * (coord (rightPt i)) ^ pair.val.2.val
      else
        (coord (leftPt i)) ^ pair.val.1.val * (coord (rightPt i)) ^ pair.val.2.val +
          (coord (leftPt i)) ^ pair.val.2.val * (coord (rightPt i)) ^ pair.val.1.val
  let form : Fin count → ((UpperIndexPair r → ℚ) →ₗ[ℚ] ℚ) :=
    fun i =>
      { toFun := fun z => ∑ pair : UpperIndexPair r, z pair * weight i pair
        map_add' := fun z w => by
          simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
        map_smul' := fun c z => by
          simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum, RingHom.id_apply] }
  have hFormEval : ∀ i j : Fin count,
      form i (vec j) =
        (rootPoly j).eval (coord (leftPt i)) * (rootPoly j).eval (coord (rightPt i)) := by
    intro i j
    rw [hPolyEvalEqSum j (coord (leftPt i)), hPolyEvalEqSum j (coord (rightPt i)),
      Finset.sum_mul_sum, ← Fintype.sum_prod_type']
    change (∑ pair : UpperIndexPair r, vec j pair * weight i pair) = _
    let term : Fin (r + 1) × Fin (r + 1) → ℚ := fun p =>
      ((rootPoly j).coeff p.1.val * (coord (leftPt i)) ^ p.1.val) *
        ((rootPoly j).coeff p.2.val * (coord (rightPt i)) ^ p.2.val)
    change _ = ∑ p : Fin (r + 1) × Fin (r + 1), term p
    have hSplit :
        (∑ p : Fin (r + 1) × Fin (r + 1), term p) =
          (∑ p ∈ Finset.univ.filter (fun p : Fin (r + 1) × Fin (r + 1) => p.1.val ≤ p.2.val),
            term p) +
          (∑ p ∈ Finset.univ.filter (fun p : Fin (r + 1) × Fin (r + 1) => ¬ p.1.val ≤ p.2.val),
            term p) :=
      (Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun p : Fin (r + 1) × Fin (r + 1) => p.1.val ≤ p.2.val) term).symm
    have hSwapLower :
        (∑ p ∈ Finset.univ.filter (fun p : Fin (r + 1) × Fin (r + 1) => ¬ p.1.val ≤ p.2.val),
          term p) =
        (∑ p ∈ Finset.univ.filter (fun p : Fin (r + 1) × Fin (r + 1) => p.1.val ≤ p.2.val),
          if p.1 = p.2 then 0 else term p.swap) := by
      have hSubSplit :
          (∑ p ∈ Finset.univ.filter (fun p : Fin (r + 1) × Fin (r + 1) => p.1.val ≤ p.2.val),
            if p.1 = p.2 then (0 : ℚ) else term p.swap) =
          (∑ p ∈ Finset.univ.filter (fun p : Fin (r + 1) × Fin (r + 1) => p.1.val < p.2.val),
            term p.swap) := by
        rw [Finset.sum_ite, Finset.sum_const_zero, zero_add]
        refine Finset.sum_congr ?_ (fun _ _ => rfl)
        ext p
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨hLe, hNe⟩
          exact lt_of_le_of_ne hLe (fun hVal => hNe (Fin.ext hVal))
        · intro hLt
          exact ⟨le_of_lt hLt, fun hEq => Nat.ne_of_lt hLt (congrArg Fin.val hEq)⟩
      rw [hSubSplit]
      refine Finset.sum_bij (fun p _ => p.swap) ?_ ?_ ?_ ?_
      · intro p hp
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Prod.fst_swap, Prod.snd_swap]
          at hp ⊢
        omega
      · intro firstPt _ secondPt _ hEq
        exact Prod.swap_injective hEq
      · intro p hp
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
        refine ⟨p.swap, ?_, Prod.swap_swap p⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Prod.fst_swap, Prod.snd_swap]
        omega
      · intro p _
        simp
    rw [hSplit, hSwapLower, ← Finset.sum_add_distrib]
    rw [Finset.sum_subtype (Finset.univ.filter
      (fun p : Fin (r + 1) × Fin (r + 1) => p.1.val ≤ p.2.val))
      (p := fun p : Fin (r + 1) × Fin (r + 1) => p.1.val ≤ p.2.val)
      (fun p => by simp)]
    refine Finset.sum_congr rfl ?_
    intro pair _
    by_cases hEq : pair.val.1 = pair.val.2
    · simp only [vec, weight, term, hEq, ↓reduceIte, add_zero]
      ring
    · simp only [vec, weight, term, hEq, ↓reduceIte, Prod.fst_swap, Prod.snd_swap]
      ring
  have hCountLe := card_le_of_triangular_forms vec form
    (fun idx => by
      rw [hFormEval]
      rcases hDisjointDiag idx with ⟨hNotL, hNotR⟩
      exact mul_ne_zero
        ((hPolyEvalZeroIff idx (leftPt idx)).not.mpr hNotL)
        ((hPolyEvalZeroIff idx (rightPt idx)).not.mpr hNotR))
    (fun low high hLt => by
      rw [hFormEval]
      rcases hMeetLower low high hLt with hInL | hInR
      · rw [(hPolyEvalZeroIff low (leftPt high)).mpr hInL, zero_mul]
      · rw [(hPolyEvalZeroIff low (rightPt high)).mpr hInR, mul_zero])
  simpa [card_upperIndexPair] using hCountLe

/-- **Pin–Frankl corank-gap theorem**: every consecutive corank gap satisfies
`δ(r) ≤ (r + 2).choose 2`. -/
theorem Automaton.corankGap_le_choose_add_two {Q α : Type*} [Fintype Q] [DecidableEq Q]
    [Nonempty Q] (A : Automaton Q α) (hSync : A.IsSynchronizing)
    {r : ℕ} (hr : r + 1 < Fintype.card Q) :
    A.corankGap r ≤ (r + 2).choose 2 := by
  by_cases hZeroGap : A.corankGap r = 0
  · rw [hZeroGap]
    exact Nat.zero_le _
  have hGapPos : 0 < A.corankGap r := Nat.pos_of_ne_zero hZeroGap
  rcases A.exists_word_minCorankLength hSync (Nat.lt_of_succ_lt hr) with
    ⟨baseWord, hBaseLen, hBaseCard⟩
  have hBaseExact : (A.image Finset.univ baseWord).card = Fintype.card Q - r := by
    by_contra hNe
    have hStrict : (A.image Finset.univ baseWord).card + (r + 1) ≤ Fintype.card Q := by omega
    have hNextLe := A.minCorankLength_le_of_card_add_le hStrict
    have hEqAdd := A.minCorankLength_succ_eq_add_corankGap hSync hr
    omega
  -- Find a shortest suffix `extWord` extending `baseWord` to corank ≥ r + 1.
  let extSet : Set ℕ :=
    {len : ℕ | ∃ ext : List α,
      ext.length = len ∧
      (A.image (A.image Finset.univ baseWord) ext).card + (r + 1) ≤ Fintype.card Q}
  have hExtNonempty : extSet.Nonempty := by
    rcases hSync with ⟨resetW, hReset⟩
    have hResetCard : (A.image Finset.univ resetW).card ≤ 1 :=
      (A.isResetWord_iff_card_image_univ_le_one resetW).mp hReset
    have hSub : A.image (A.image Finset.univ baseWord) resetW ⊆ A.image Finset.univ resetW :=
      A.image_subset_image (Finset.subset_univ _) resetW
    have hLeOne : (A.image (A.image Finset.univ baseWord) resetW).card ≤ 1 :=
      (Finset.card_le_card hSub).trans hResetCard
    exact ⟨resetW.length, resetW, rfl, by omega⟩
  rcases Nat.sInf_mem hExtNonempty with ⟨extWord, hExtLen, hExtCard⟩
  have hGapLeExt : A.corankGap r ≤ extWord.length := by
    have hComb : (A.image Finset.univ (baseWord ++ extWord)).card + (r + 1) ≤ Fintype.card Q := by
      simpa [A.image_append] using hExtCard
    have hNextLe := A.minCorankLength_le_of_card_add_le hComb
    have hEqAdd := A.minCorankLength_succ_eq_add_corankGap hSync hr
    rw [List.length_append, hBaseLen] at hNextLe
    omega
  refine hGapLeExt.trans ?_
  set stepCount := extWord.length
  let stateSet : Fin stepCount → Finset Q :=
    fun idx => A.image (A.image Finset.univ baseWord) (extWord.take idx.val)
  have hStateSetCard : ∀ idx : Fin stepCount, (stateSet idx).card = Fintype.card Q - r := by
    intro idx
    have hLe : (stateSet idx).card ≤ Fintype.card Q - r :=
      (A.card_image_le _ _).trans (le_of_eq hBaseExact)
    by_contra hNe
    have hStrict : (stateSet idx).card + (r + 1) ≤ Fintype.card Q := by omega
    have hTakeLen : (extWord.take idx.val).length < extWord.length := by
      rw [List.length_take_of_le (Nat.le_of_lt idx.isLt)]
      exact idx.isLt
    have hMinLe : sInf extSet ≤ (extWord.take idx.val).length :=
      Nat.sInf_le ⟨extWord.take idx.val, rfl, hStrict⟩
    omega
  let compSet : Fin stepCount → Finset Q := fun idx => Finset.univ \ stateSet idx
  have hCompCard : ∀ idx : Fin stepCount, (compSet idx).card = r := by
    intro idx
    dsimp [compSet]
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, hStateSetCard idx]
    omega
  -- For each `idx`, `extWord.drop idx.val` shrinks `stateSet idx` below size `n - r`, so by
  -- pigeonhole there exist distinct `x, y ∈ stateSet idx` merged by `extWord.drop idx.val`.
  have hMergedPair : ∀ idx : Fin stepCount,
      ∃ leftState rightState : Q,
        leftState ∈ stateSet idx ∧ rightState ∈ stateSet idx ∧ leftState ≠ rightState ∧
        A.eval leftState (extWord.drop idx.val) = A.eval rightState (extWord.drop idx.val) := by
    intro idx
    have hAfterEq :
        A.image (stateSet idx) (extWord.drop idx.val) =
          A.image (A.image Finset.univ baseWord) extWord := by
      dsimp [stateSet]
      rw [← A.image_append, List.take_append_drop]
    have hAfterLt : (A.image (stateSet idx) (extWord.drop idx.val)).card < (stateSet idx).card := by
      rw [hAfterEq, hStateSetCard idx]
      omega
    by_contra hNoMerge
    have hInjOn : Set.InjOn (fun q => A.eval q (extWord.drop idx.val)) (stateSet idx : Set Q) := by
      intro p hp q hq hEq
      by_contra hNe
      exact hNoMerge ⟨p, q, hp, hq, hNe, hEq⟩
    have hEqCard := Finset.card_image_of_injOn hInjOn
    change (A.image (stateSet idx) (extWord.drop idx.val)).card = (stateSet idx).card at hEqCard
    omega
  choose leftPt rightPt hLeftMem hRightMem hPairNe hPairMerged using hMergedPair
  refine frankl_two_uniform_skew_bound leftPt rightPt compSet hCompCard ?_ ?_
  · intro idx
    dsimp [compSet]
    exact ⟨fun h => (Finset.mem_sdiff.mp h).2 (hLeftMem idx),
      fun h => (Finset.mem_sdiff.mp h).2 (hRightMem idx)⟩
  · intro low high hLt
    by_contra hNeither
    have hLeftInLow : leftPt high ∈ stateSet low := by
      by_contra hNotIn
      exact hNeither (Or.inl (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hNotIn⟩))
    have hRightInLow : rightPt high ∈ stateSet low := by
      by_contra hNotIn
      exact hNeither (Or.inr (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hNotIn⟩))
    let spliced : List α := extWord.take low.val ++ extWord.drop high.val
    have hHighLe : high.val ≤ extWord.length := Nat.le_of_lt high.isLt
    have hLowLe : low.val ≤ extWord.length := Nat.le_of_lt (lt_of_lt_of_le hLt hHighLe)
    have hSplicedLen : spliced.length < extWord.length := by
      simp only [spliced, List.length_append, List.length_take_of_le hLowLe, List.length_drop]
      omega
    -- On `stateSet low`, `extWord.drop high.val` merges `leftPt high ≠ rightPt high`, so
    -- `(A.image (stateSet low) (extWord.drop high.val)).card ≤ (stateSet low).card - 1`.
    have hShrink :
        (A.image (stateSet low) (extWord.drop high.val)).card < (stateSet low).card := by
      have hSubErase :
          A.image (stateSet low) (extWord.drop high.val) ⊆
            A.image ((stateSet low).erase (rightPt high)) (extWord.drop high.val) := by
        intro dst hDst
        rcases A.mem_image.mp hDst with ⟨src, hSrcMem, rfl⟩
        by_cases hEqR : src = rightPt high
        · subst hEqR
          rw [← hPairMerged high]
          exact A.mem_image.mpr
            ⟨leftPt high, Finset.mem_erase.mpr ⟨hPairNe high, hLeftInLow⟩, rfl⟩
        · exact A.mem_image.mpr ⟨src, Finset.mem_erase.mpr ⟨hEqR, hSrcMem⟩, rfl⟩
      have hEraseLt : ((stateSet low).erase (rightPt high)).card < (stateSet low).card :=
        Finset.card_erase_lt_of_mem hRightInLow
      exact lt_of_le_of_lt
        ((Finset.card_le_card hSubErase).trans (A.card_image_le _ _)) hEraseLt
    have hSplicedCard :
        (A.image (A.image Finset.univ baseWord) spliced).card + (r + 1) ≤ Fintype.card Q := by
      dsimp [spliced]
      rw [A.image_append]
      change (A.image (stateSet low) (extWord.drop high.val)).card + (r + 1) ≤ Fintype.card Q
      have hLowCard := hStateSetCard low
      omega
    have hMinLe : sInf extSet ≤ spliced.length := Nat.sInf_le ⟨spliced, rfl, hSplicedCard⟩
    omega

/-- Classical Pin–Frankl cubic upper bound `6 * rt(A) ≤ n^3 - n` for every synchronizing DFA. -/
theorem Automaton.six_mul_resetThreshold_le_cube_sub {Q α : Type*} [Fintype Q] [DecidableEq Q]
    [Nonempty Q] (A : Automaton Q α) (hSync : A.IsSynchronizing) :
    6 * A.resetThreshold ≤ (Fintype.card Q) ^ 3 - Fintype.card Q := by
  set n := Fintype.card Q
  have hPos : 1 ≤ n := Fintype.card_pos
  rw [← A.minCorankLength_pred_card_eq_resetThreshold]
  rw [A.minCorankLength_eq_add_sum_corankGap hSync (Nat.zero_le (n - 1)) (by omega)]
  rw [A.minCorankLength_zero, zero_add]
  have hSumLe :
      ∑ r ∈ Finset.Ico 0 (n - 1), A.corankGap r ≤
        ∑ r ∈ Finset.Ico 0 (n - 1), (r + 2).choose 2 := by
    refine Finset.sum_le_sum ?_
    intro r hr
    have hrLt : r < n - 1 := (Finset.mem_Ico.mp hr).2
    exact A.corankGap_le_choose_add_two hSync (by omega)
  have hSixLe :
      6 * ∑ r ∈ Finset.Ico 0 (n - 1), A.corankGap r ≤
        6 * ∑ r ∈ Finset.Ico 0 (n - 1), (r + 2).choose 2 :=
    Nat.mul_le_mul_left 6 hSumLe
  rw [six_mul_sum_choose_add_two (Nat.zero_le (n - 1))] at hSixLe
  have hCubeEq : (n - 1) * (n - 1 + 1) * (n - 1 + 2) - 0 = n ^ 3 - n := by
    rcases Nat.exists_eq_add_of_le' hPos with ⟨predN, hN⟩
    have hSubOne : n - 1 = predN := by omega
    rw [hSubOne, hN]
    have hExpand : (predN + 1) ^ 3 = (predN + 1) + predN * (predN + 1) * (predN + 2) := by ring
    omega
  simpa [hCubeEq] using hSixLe

/-! ### Linear pushforward stabilization, Global Exact-Transversal, and Shitov avoiding -/

section LinearPushforward

variable {Q α : Type*} [Fintype Q] [DecidableEq Q]

/-- Rational indicator vector of a state subset `S ⊆ Q`. -/
def indicatorVec (S : Finset Q) : Q → ℚ :=
  fun q => if q ∈ S then 1 else 0

/-- Linear pushforward operator `P_w : (Q → ℚ) →ₗ[ℚ] (Q → ℚ)` induced by `A.eval · w`. -/
def Automaton.pushMap (A : Automaton Q α) (w : List α) : (Q → ℚ) →ₗ[ℚ] (Q → ℚ) where
  toFun z dst := ∑ src ∈ Finset.univ.filter (fun p => A.eval p w = dst), z src
  map_add' zL zR := by
    ext dst
    simp [Finset.sum_add_distrib]
  map_smul' scalar z := by
    ext dst
    simp [smul_eq_mul, Finset.mul_sum]

@[simp]
lemma Automaton.pushMap_nil (A : Automaton Q α) (z : Q → ℚ) :
    A.pushMap [] z = z := by
  ext dst
  change (∑ src ∈ Finset.univ.filter (fun p : Q => p = dst), z src) = z dst
  rw [Finset.sum_eq_single dst]
  · intro other hMem hNe
    exact absurd (Finset.mem_filter.mp hMem).2 hNe
  · intro hNotIn
    simp at hNotIn

lemma Automaton.pushMap_append (A : Automaton Q α) (firstWord secondWord : List α) (z : Q → ℚ) :
    A.pushMap (firstWord ++ secondWord) z = A.pushMap secondWord (A.pushMap firstWord z) := by
  ext finalDst
  change (∑ src ∈ Finset.univ.filter (fun p => A.eval p (firstWord ++ secondWord) = finalDst),
      z src) =
    ∑ mid ∈ Finset.univ.filter (fun m => A.eval m secondWord = finalDst),
      ∑ src ∈ Finset.univ.filter (fun p => A.eval p firstWord = mid), z src
  rw [← Finset.sum_biUnion]
  · refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext src
    simp [Automaton.eval_append]
  · intro midA _ midB _ hNe
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro src hInA hInB
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hInA hInB
    exact hNe (hInA.symm.trans hInB)

lemma Automaton.pushMap_indicatorVec_of_card_eq (A : Automaton Q α) (S : Finset Q) (w : List α)
    (hCard : (A.image S w).card = S.card) :
    A.pushMap w (indicatorVec S) = indicatorVec (A.image S w) := by
  have hInjOn : Set.InjOn (fun q => A.eval q w) (S : Set Q) :=
    Finset.injOn_of_card_image_eq hCard
  ext dst
  change (∑ src ∈ Finset.univ.filter (fun p => A.eval p w = dst), indicatorVec S src) =
    indicatorVec (A.image S w) dst
  by_cases hInImg : dst ∈ A.image S w
  · rcases A.mem_image.mp hInImg with ⟨witness, hWitnessInS, hWitnessEval⟩
    rw [Finset.sum_eq_single witness]
    · simp [indicatorVec, hWitnessInS, hInImg]
    · intro other hOtherFilter hOtherNe
      have hOtherEval : A.eval other w = dst := (Finset.mem_filter.mp hOtherFilter).2
      have hOtherNotInS : other ∉ S := by
        intro hOtherInS
        exact hOtherNe (hInjOn hOtherInS hWitnessInS (hOtherEval.trans hWitnessEval.symm))
      simp [indicatorVec, hOtherNotInS]
    · intro hNotInFilter
      exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ witness, hWitnessEval⟩) hNotInFilter
  · simp only [indicatorVec, hInImg, ↓reduceIte]
    apply Finset.sum_eq_zero
    intro src hSrcFilter
    have hSrcEval : A.eval src w = dst := (Finset.mem_filter.mp hSrcFilter).2
    have hSrcNotInS : src ∉ S :=
      fun hSrcInS => hInImg (A.mem_image.mpr ⟨src, hSrcInS, hSrcEval⟩)
    simp [hSrcNotInS]

lemma Automaton.pushMap_indicatorVec_of_reset (A : Automaton Q α) (S : Finset Q) (w : List α)
    {target : Q} (hTarget : ∀ q : Q, A.eval q w = target) :
    A.pushMap w (indicatorVec S) = fun q => if q = target then (S.card : ℚ) else 0 := by
  ext dst
  change (∑ src ∈ Finset.univ.filter (fun p => A.eval p w = dst), indicatorVec S src) = _
  by_cases hEq : dst = target
  · subst hEq
    have hUniv : Finset.univ.filter (fun p : Q => A.eval p w = dst) = Finset.univ := by
      ext p
      simp [hTarget p]
    rw [hUniv]
    simp [indicatorVec, Finset.univ_inter]
  · have hEmpty : Finset.univ.filter (fun p : Q => A.eval p w = dst) = ∅ := by
      ext p
      simp [hTarget p, Ne.symm hEq]
    simp [hEmpty, hEq]

/-- **Subspace stabilization principle**: if a subspace `W ≤ (Q → ℚ)` has dimension at most
`dimBound`, and every word `w` of length at most `dimBound + 1` acts injectively on `S` while
keeping `indicatorVec (A.image S w) - indicatorVec S ∈ W`, then `A.pushMap w (indicatorVec S) -
indicatorVec S ∈ W` holds for *every* word `w : List α`. -/
lemma Automaton.subspace_stabilization_obstruction (A : Automaton Q α)
    (S : Finset Q) (W : Submodule ℚ (Q → ℚ)) (dimBound : ℕ)
    (hDimLe : Module.finrank ℚ W ≤ dimBound)
    (hShortCard : ∀ w : List α, w.length ≤ dimBound + 1 → (A.image S w).card = S.card)
    (hShortMem : ∀ w : List α, w.length ≤ dimBound + 1 →
      indicatorVec (A.image S w) - indicatorVec S ∈ W) :
    ∀ w : List α, A.pushMap w (indicatorVec S) - indicatorVec S ∈ W := by
  let genSet : ℕ → Set (Q → ℚ) := fun len =>
    {vec | ∃ p : List α, p.length ≤ len ∧ vec = indicatorVec (A.image S p) - indicatorVec S}
  let chain : ℕ → Submodule ℚ (Q → ℚ) := fun len => Submodule.span ℚ (genSet len)
  have hChainMono : ∀ len : ℕ, chain len ≤ chain (len + 1) := by
    intro len
    apply Submodule.span_mono
    rintro _ ⟨p, hpLen, rfl⟩
    exact ⟨p, Nat.le_succ_of_le hpLen, rfl⟩
  have hChainZero : chain 0 = ⊥ := by
    rw [Submodule.span_eq_bot]
    rintro _ ⟨p, hpZero, rfl⟩
    have hNil : p = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hpZero)
    subst hNil
    simp
  have hChainLeW : chain (dimBound + 1) ≤ W := by
    rw [Submodule.span_le]
    rintro _ ⟨p, hpLen, rfl⟩
    exact hShortMem p hpLen
  have hExistsStable : ∃ step ≤ dimBound, chain (step + 1) = chain step := by
    by_contra hAllStrict
    have hGrowth : ∀ k ≤ dimBound + 1, k ≤ Module.finrank ℚ (chain k) := by
      intro k
      induction k with
      | zero => intro _; exact Nat.zero_le _
      | succ prev ih =>
          intro hSuccLe
          have hPrevLe : prev ≤ dimBound := by omega
          have hNe : chain (prev + 1) ≠ chain prev :=
            fun hEq => hAllStrict ⟨prev, hPrevLe, hEq⟩
          have hStrictLt : chain prev < chain (prev + 1) :=
            lt_of_le_of_ne (hChainMono prev) hNe.symm
          have hRankLt : Module.finrank ℚ (chain prev) < Module.finrank ℚ (chain (prev + 1)) :=
            Submodule.finrank_lt_finrank_of_lt hStrictLt
          have hPrevRank := ih (by omega)
          omega
    have hTopRank := hGrowth (dimBound + 1) le_rfl
    have hSubRank : Module.finrank ℚ (chain (dimBound + 1)) ≤ Module.finrank ℚ W :=
      Submodule.finrank_mono hChainLeW
    omega
  rcases hExistsStable with ⟨stableStep, hStableLe, hStableEq⟩
  have hStableLeW : chain stableStep ≤ W := by
    have hMonoSteps : ∀ k : ℕ, stableStep ≤ k → chain stableStep ≤ chain k := by
      intro k hk
      induction k with
      | zero =>
          have hZ : stableStep = 0 := Nat.eq_zero_of_le_zero hk
          subst hZ
          exact le_rfl
      | succ prev ih =>
          rcases eq_or_lt_of_le hk with rfl | hLt
          · exact le_rfl
          · exact (ih (Nat.le_of_lt_succ hLt)).trans (hChainMono prev)
    exact (hMonoSteps (dimBound + 1) (by omega)).trans hChainLeW
  have hInvLetter : ∀ (sym : α) (z : Q → ℚ),
      z ∈ chain stableStep → A.pushMap [sym] z ∈ chain stableStep := by
    intro sym z hz
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hz
    · rintro _ ⟨p, hpLen, rfl⟩
      have hNextLen : (p ++ [sym]).length ≤ dimBound + 1 := by
        rw [List.length_append, List.length_singleton]
        omega
      have hOneLen : ([sym] : List α).length ≤ dimBound + 1 := by simp
      have hCardP : (A.image S p).card = S.card := hShortCard p (by omega)
      have hCardPSym : (A.image (A.image S p) [sym]).card = (A.image S p).card := by
        rw [← A.image_append, hShortCard (p ++ [sym]) hNextLen, hCardP]
      have hCardSym : (A.image S [sym]).card = S.card := hShortCard [sym] hOneLen
      rw [map_sub, A.pushMap_indicatorVec_of_card_eq (A.image S p) [sym] hCardPSym,
        A.pushMap_indicatorVec_of_card_eq S [sym] hCardSym, ← A.image_append]
      have hRewrite :
          indicatorVec (A.image S (p ++ [sym])) - indicatorVec S -
            (indicatorVec (A.image S [sym]) - indicatorVec S) =
          indicatorVec (A.image S (p ++ [sym])) - indicatorVec (A.image S [sym]) := by
        ext q; simp
      rw [← hRewrite, ← hStableEq]
      refine sub_mem (Submodule.subset_span ⟨p ++ [sym], ?_, rfl⟩)
        (Submodule.subset_span ⟨[sym], by simp, rfl⟩)
      rw [List.length_append, List.length_singleton]
      omega
    · simp
    · intro x y _ _ hx hy
      rw [map_add]
      exact add_mem hx hy
    · intro c x _ hx
      rw [map_smul]
      exact Submodule.smul_mem _ c hx
  intro w
  suffices hInChain : A.pushMap w (indicatorVec S) - indicatorVec S ∈ chain stableStep from
    hStableLeW hInChain
  induction w using List.reverseRecOn with
  | nil => simp
  | append_singleton prev sym ih =>
      rw [A.pushMap_append]
      have hCardSym : (A.image S [sym]).card = S.card := hShortCard [sym] (by simp)
      have hSplitEq :
          A.pushMap [sym] (A.pushMap prev (indicatorVec S)) - indicatorVec S =
            A.pushMap [sym] (A.pushMap prev (indicatorVec S) - indicatorVec S) +
              (indicatorVec (A.image S [sym]) - indicatorVec S) := by
        rw [map_sub, A.pushMap_indicatorVec_of_card_eq S [sym] hCardSym]
        ext q; simp
      rw [hSplitEq]
      refine add_mem (hInvLetter sym _ ih) ?_
      rw [← hStableEq]
      exact Submodule.subset_span ⟨[sym], by simp, rfl⟩

omit [DecidableEq Q] in
lemma Automaton.mem_oneStepImage {A : Automaton Q α} {dst : Q} :
    dst ∈ A.oneStepImage ↔ ∃ src : Q, ∃ sym : α, A.step src sym = dst := by
  classical
  simp [Automaton.oneStepImage]

omit [DecidableEq Q] in
lemma Automaton.eval_mem_oneStepImage_of_ne_nil (A : Automaton Q α) (q : Q)
    {w : List α} (hw : w ≠ []) :
    A.eval q w ∈ A.oneStepImage := by
  induction w using List.reverseRecOn with
  | nil => exact absurd rfl hw
  | append_singleton prev sym _ =>
      rw [A.eval_append, A.eval_singleton, A.mem_oneStepImage]
      exact ⟨A.eval q prev, sym, rfl⟩

lemma Automaton.image_subset_oneStepImage_of_ne_nil (A : Automaton Q α) (S : Finset Q)
    {w : List α} (hw : w ≠ []) :
    A.image S w ⊆ A.oneStepImage := by
  intro dst hDst
  rcases A.mem_image.mp hDst with ⟨src, _, rfl⟩
  exact A.eval_mem_oneStepImage_of_ne_nil src hw

/-- **Source-Defect Exact-Transversal Corank-Gap Theorem**: for every synchronizing DFA `A` on
`n` states and every `1 ≤ r` with `r + 1 < n`,
`δ(r) ≤ λ(r) + max(r - sourceDefect A, 0) + 1` (written in Lean with natural-number subtraction
`r - A.sourceDefect` truncated at `0`), adapting and strengthening `δ(r) ≤ λ(r) + r + 1`
(`hexagon:2611.00932v1` Result (3)) via the global one-step source defect `sourceDefect A`. -/
theorem Automaton.corankGap_le_minCorankLength_add_sub_sourceDefect [Nonempty Q]
    (A : Automaton Q α) (hSync : A.IsSynchronizing)
    {r : ℕ} (hrPos : 1 ≤ r) (hrLt : r + 1 < Fintype.card Q) :
    A.corankGap r ≤ A.minCorankLength r + (r - A.sourceDefect) + 1 := by
  have hAlphaNonempty : Nonempty α := by
    rcases hSync with ⟨resetW, hReset⟩
    cases resetW with
    | nil =>
        have hCard := (A.isResetWord_iff_card_image_univ_le_one []).mp hReset
        rw [A.image_nil, Finset.card_univ] at hCard
        omega
    | cons sym _ => exact ⟨sym⟩
  rcases hAlphaNonempty with ⟨sym₀⟩
  have hOneStepLe : A.oneStepImage.card ≤ Fintype.card Q := Finset.card_le_univ _
  have hDefectCard : A.oneStepImage.card + A.sourceDefect = Fintype.card Q := by
    unfold Automaton.sourceDefect; omega
  by_cases hRLtDef : r < A.sourceDefect
  · have hSingleSub : A.image Finset.univ [sym₀] ⊆ A.oneStepImage :=
      A.image_subset_oneStepImage_of_ne_nil Finset.univ (by simp)
    have hSingleCard : (A.image Finset.univ [sym₀]).card + (r + 1) ≤ Fintype.card Q := by
      have hLe := Finset.card_le_card hSingleSub
      omega
    have hNextLeOne : A.minCorankLength (r + 1) ≤ 1 := by
      simpa using A.minCorankLength_le_of_card_add_le hSingleCard
    have hAddEq := A.minCorankLength_succ_eq_add_corankGap hSync hrLt
    omega
  have hDefLeR : A.sourceDefect ≤ r := not_lt.mp hRLtDef
  rcases A.exists_word_minCorankLength hSync (Nat.lt_of_succ_lt hrLt) with
    ⟨baseWord, hBaseLen, hBaseCard⟩
  set imgSet := A.image Finset.univ baseWord
  by_cases hAlreadySmall : imgSet.card + (r + 1) ≤ Fintype.card Q
  · have hNextLe := A.minCorankLength_le_of_card_add_le hAlreadySmall
    have hAddEq := A.minCorankLength_succ_eq_add_corankGap hSync hrLt
    omega
  have hExactCard : imgSet.card = Fintype.card Q - r := by omega
  have hCardGeTwo : 2 ≤ imgSet.card := by omega
  have hBaseNeNil : baseWord ≠ [] := by
    intro hNil
    have hEqUniv : imgSet = Finset.univ := by dsimp [imgSet]; rw [hNil, A.image_nil]
    have hCardUniv : imgSet.card = Fintype.card Q := by rw [hEqUniv, Finset.card_univ]
    omega
  have hImgSubOne : imgSet ⊆ A.oneStepImage :=
    A.image_subset_oneStepImage_of_ne_nil Finset.univ hBaseNeNil
  by_contra hExceeds
  have hExceeds' : A.minCorankLength r + (r - A.sourceDefect) + 1 < A.corankGap r :=
    not_le.mp hExceeds
  have hAddEq := A.minCorankLength_succ_eq_add_corankGap hSync hrLt
  set effDim := r - A.sourceDefect
  have hNoCompress : ∀ w : List α, w.length ≤ effDim + 1 →
      (A.image imgSet w).card = imgSet.card ∧
      (A.image (A.image imgSet w) baseWord).card = imgSet.card := by
    intro w hw
    have hFirstEq : (A.image imgSet w).card = imgSet.card := by
      have hLe := A.card_image_le imgSet w
      by_contra hNe
      have hComb : (A.image Finset.univ (baseWord ++ w)).card + (r + 1) ≤ Fintype.card Q := by
        rw [A.image_append]
        change (A.image imgSet w).card + (r + 1) ≤ Fintype.card Q
        omega
      have hNextLe := A.minCorankLength_le_of_card_add_le hComb
      rw [List.length_append, hBaseLen] at hNextLe
      omega
    refine ⟨hFirstEq, ?_⟩
    have hLe := (A.card_image_le (A.image imgSet w) baseWord).trans (le_of_eq hFirstEq)
    by_contra hNe
    have hComb :
        (A.image Finset.univ (baseWord ++ w ++ baseWord)).card + (r + 1) ≤ Fintype.card Q := by
      rw [A.image_append, A.image_append]
      change (A.image (A.image imgSet w) baseWord).card + (r + 1) ≤ Fintype.card Q
      omega
    have hNextLe := A.minCorankLength_le_of_card_add_le hComb
    rw [List.length_append, List.length_append, hBaseLen] at hNextLe
    omega
  -- Since `1 + λ(r) < λ(r + 1)`, prepending `sym₀` preserves image cardinality `n - r`,
  -- so every `y ∈ imgSet` admits a `baseWord`-preimage inside `A.oneStepImage`.
  have hPrependEq : A.image A.oneStepImage baseWord = imgSet := by
    have hSub : A.image A.oneStepImage baseWord ⊆ imgSet :=
      A.image_subset_image (Finset.subset_univ _) baseWord
    have hSymSub : A.image Finset.univ [sym₀] ⊆ A.oneStepImage :=
      A.image_subset_oneStepImage_of_ne_nil Finset.univ (by simp)
    have hSymBaseSub : A.image Finset.univ ([sym₀] ++ baseWord) ⊆
        A.image A.oneStepImage baseWord := by
      rw [A.image_append]
      exact A.image_subset_image hSymSub baseWord
    have hSymBaseCard : (A.image Finset.univ ([sym₀] ++ baseWord)).card = imgSet.card := by
      have hLe := (Finset.card_le_card hSymBaseSub).trans (Finset.card_le_card hSub)
      by_contra hNe
      have hComb : (A.image Finset.univ ([sym₀] ++ baseWord)).card + (r + 1) ≤ Fintype.card Q := by
        omega
      have hNextLe := A.minCorankLength_le_of_card_add_le hComb
      rw [List.length_append, List.length_singleton, hBaseLen] at hNextLe
      omega
    refine Finset.eq_of_subset_of_card_le hSub ?_
    rw [← hSymBaseCard]
    exact Finset.card_le_card hSymBaseSub
  let srcSet := Finset.univ \ A.oneStepImage
  have hSrcCard : srcSet.card = A.sourceDefect := by
    dsimp [srcSet]
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ]
    rfl
  -- Joint linear map recording fiber sums over `imgSet` and coordinates on `srcSet`.
  let fiberAndSrcMap :
      (Q → ℚ) →ₗ[ℚ] (({y : Q // y ∈ imgSet} → ℚ) × ({q : Q // q ∈ srcSet} → ℚ)) :=
    { toFun := fun z =>
        (fun y => ∑ p ∈ Finset.univ.filter (fun q => A.eval q baseWord = y.val), z p,
         fun q => z q.val)
      map_add' := fun zL zR => by
        apply Prod.ext
        · ext y; simp [Finset.sum_add_distrib]
        · ext q; simp
      map_smul' := fun c z => by
        apply Prod.ext
        · ext y; simp [smul_eq_mul, Finset.mul_sum]
        · ext q; simp }
  have hJointSurj : Function.Surjective fiberAndSrcMap := by
    rintro ⟨targetY, targetSrc⟩
    have hHasPre : ∀ y : {y : Q // y ∈ imgSet},
        ∃ src ∈ A.oneStepImage, A.eval src baseWord = y.val := by
      intro y
      have hyIn : y.val ∈ A.image A.oneStepImage baseWord := hPrependEq.symm ▸ y.property
      exact A.mem_image.mp hyIn
    choose preState hPreInOne hPreEval using hHasPre
    let srcVec : Q → ℚ := fun q =>
      if hMem : q ∈ srcSet then targetSrc ⟨q, hMem⟩ else 0
    let corrY : {y : Q // y ∈ imgSet} → ℚ := fun y =>
      targetY y - ∑ p ∈ Finset.univ.filter (fun q => A.eval q baseWord = y.val), srcVec p
    let preVec : Q → ℚ := fun q =>
      srcVec q + ∑ y : {y : Q // y ∈ imgSet}, if q = preState y then corrY y else 0
    refine ⟨preVec, ?_⟩
    apply Prod.ext
    · ext yGoal
      have hInner :
          (∑ x : {y : Q // y ∈ imgSet},
            ∑ p ∈ Finset.univ.filter (fun q => A.eval q baseWord = yGoal.val),
              if p = preState x then corrY x else 0) = corrY yGoal := by
        rw [Finset.sum_eq_single yGoal]
        · rw [Finset.sum_eq_single (preState yGoal)]
          · simp
          · intro other _ hNe; simp [hNe]
          · intro hNotIn
            exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ (preState yGoal), hPreEval yGoal⟩)
              hNotIn
        · intro yOther _ hNeY
          apply Finset.sum_eq_zero
          intro p hpFilter
          have hpEval : A.eval p baseWord = yGoal.val := (Finset.mem_filter.mp hpFilter).2
          have hNePre : p ≠ preState yOther := by
            intro hEqP
            rw [hEqP, hPreEval yOther] at hpEval
            exact hNeY (Subtype.ext hpEval)
          simp [hNePre]
        · intro hNotUniv
          exact absurd (Finset.mem_univ yGoal) hNotUniv
      change (∑ p ∈ Finset.univ.filter (fun q => A.eval q baseWord = yGoal.val),
        (srcVec p + ∑ y : {y : Q // y ∈ imgSet}, if p = preState y then corrY y else 0)) =
        targetY yGoal
      rw [Finset.sum_add_distrib, Finset.sum_comm, hInner]
      change (∑ p ∈ Finset.univ.filter (fun q => A.eval q baseWord = yGoal.val), srcVec p) +
        (targetY yGoal -
          ∑ p ∈ Finset.univ.filter (fun q => A.eval q baseWord = yGoal.val), srcVec p) =
        targetY yGoal
      ring
    · ext qSrc
      have hNotInOne : qSrc.val ∉ A.oneStepImage := (Finset.mem_sdiff.mp qSrc.property).2
      have hSumZero :
          (∑ y : {y : Q // y ∈ imgSet}, if qSrc.val = preState y then corrY y else 0) = 0 := by
        apply Finset.sum_eq_zero
        intro y _
        have hNe : qSrc.val ≠ preState y := fun hEq => hNotInOne (hEq ▸ hPreInOne y)
        simp [hNe]
      change srcVec qSrc.val +
        (∑ y : {y : Q // y ∈ imgSet}, if qSrc.val = preState y then corrY y else 0) =
        targetSrc qSrc
      rw [hSumZero, add_zero]
      simp [srcVec, qSrc.property]
  have hKerDim : Module.finrank ℚ (LinearMap.ker fiberAndSrcMap) = effDim := by
    have hRankNull := LinearMap.finrank_range_add_finrank_ker fiberAndSrcMap
    rw [LinearMap.range_eq_top.mpr hJointSurj, finrank_top] at hRankNull
    simp only [Module.finrank_prod, Module.finrank_pi, Fintype.card_coe, hExactCard, hSrcCard]
      at hRankNull
    omega
  have hTransversalFiber :
      ∀ T : Finset Q, T.card = imgSet.card → (A.image T baseWord).card = imgSet.card →
        ∀ y : {y : Q // y ∈ imgSet}, (fiberAndSrcMap (indicatorVec T)).1 y = 1 := by
    intro T hTCard hTImgCard y
    have hSub : A.image T baseWord ⊆ imgSet :=
      A.image_subset_image (Finset.subset_univ T) baseWord
    have hImgEq : A.image T baseWord = imgSet :=
      Finset.eq_of_subset_of_card_le hSub (by omega)
    have hInjOn : Set.InjOn (fun q => A.eval q baseWord) (T : Set Q) :=
      Finset.injOn_of_card_image_eq (hTImgCard.trans hTCard.symm)
    have hyIn : y.val ∈ A.image T baseWord := hImgEq.symm ▸ y.property
    rcases A.mem_image.mp hyIn with ⟨src, hSrcInT, hSrcEval⟩
    change (∑ p ∈ Finset.univ.filter (fun q => A.eval q baseWord = y.val),
      indicatorVec T p) = 1
    rw [Finset.sum_eq_single src]
    · simp [indicatorVec, hSrcInT]
    · intro other hOtherFilter hOtherNe
      have hOtherEval : A.eval other baseWord = y.val := (Finset.mem_filter.mp hOtherFilter).2
      have hOtherNotInT : other ∉ T :=
        fun hInT => hOtherNe (hInjOn hInT hSrcInT (hOtherEval.trans hSrcEval.symm))
      simp [indicatorVec, hOtherNotInT]
    · intro hNotInFilter
      exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ src, hSrcEval⟩) hNotInFilter
  have hBaseSelfCard : (A.image imgSet baseWord).card = imgSet.card := by
    simpa using (hNoCompress [] (Nat.zero_le _)).2
  have hImgWSubOne : ∀ w : List α, A.image imgSet w ⊆ A.oneStepImage := by
    intro w
    by_cases hwNil : w = []
    · subst hwNil; simpa using hImgSubOne
    · exact A.image_subset_oneStepImage_of_ne_nil imgSet hwNil
  have hAllWords := A.subspace_stabilization_obstruction imgSet
    (LinearMap.ker fiberAndSrcMap) effDim (le_of_eq hKerDim)
    (fun w hw => (hNoCompress w hw).1)
    (fun w hw => by
      rw [LinearMap.mem_ker, map_sub]
      apply Prod.ext
      · ext y
        change (fiberAndSrcMap (indicatorVec (A.image imgSet w))).1 y -
          (fiberAndSrcMap (indicatorVec imgSet)).1 y = 0
        rw [hTransversalFiber (A.image imgSet w) (hNoCompress w hw).1 (hNoCompress w hw).2,
          hTransversalFiber imgSet rfl hBaseSelfCard, sub_self]
      · ext qSrc
        have hNotOne : qSrc.val ∉ A.oneStepImage := (Finset.mem_sdiff.mp qSrc.property).2
        have hNotW : qSrc.val ∉ A.image imgSet w := fun hIn => hNotOne (hImgWSubOne w hIn)
        have hNotBase : qSrc.val ∉ imgSet := fun hIn => hNotOne (hImgSubOne hIn)
        change indicatorVec (A.image imgSet w) qSrc.val - indicatorVec imgSet qSrc.val = 0
        simp [indicatorVec, hNotW, hNotBase])
  rcases hSync with ⟨resetW, resetTarget, hResetTarget⟩
  have hAtReset := LinearMap.mem_ker.mp (hAllWords resetW)
  rw [map_sub, A.pushMap_indicatorVec_of_reset imgSet resetW hResetTarget] at hAtReset
  have hFstReset := congrArg Prod.fst hAtReset
  have hExistsOther : ∃ y ∈ imgSet, y ≠ A.eval resetTarget baseWord := by
    have hCardErase : 1 ≤ (imgSet.erase (A.eval resetTarget baseWord)).card := by
      have hEraseGe := Finset.pred_card_le_card_erase (s := imgSet) (a := A.eval resetTarget baseWord)
      omega
    rcases Finset.card_pos.mp (by omega : 0 < (imgSet.erase (A.eval resetTarget baseWord)).card)
      with ⟨y, hy⟩
    exact ⟨y, Finset.mem_of_mem_erase hy, (Finset.mem_erase.mp hy).1⟩
  rcases hExistsOther with ⟨yChoice, hyMem, hyNe⟩
  have hAtY :
      (fiberAndSrcMap (fun q => if q = resetTarget then (imgSet.card : ℚ) else 0)).1
        ⟨yChoice, hyMem⟩ -
      (fiberAndSrcMap (indicatorVec imgSet)).1 ⟨yChoice, hyMem⟩ = 0 :=
    congrFun hFstReset ⟨yChoice, hyMem⟩
  rw [hTransversalFiber imgSet rfl hBaseSelfCard ⟨yChoice, hyMem⟩] at hAtY
  have hZeroPush :
      (fiberAndSrcMap (fun q => if q = resetTarget then (imgSet.card : ℚ) else 0)).1
        ⟨yChoice, hyMem⟩ = 0 := by
    change (∑ p ∈ Finset.univ.filter (fun q => A.eval q baseWord = yChoice),
      if p = resetTarget then (imgSet.card : ℚ) else 0) = 0
    apply Finset.sum_eq_zero
    intro p hp
    have hpEval : A.eval p baseWord = yChoice := (Finset.mem_filter.mp hp).2
    have hpNe : p ≠ resetTarget := fun hEq => hyNe (hEq ▸ hpEval.symm)
    simp [hpNe]
  rw [hZeroPush] at hAtY
  norm_num at hAtY

/-- **Global Exact-Transversal Corank-Gap Bound** (Borisov, November 2026,
`hexagon:2611.00932v1` Result (3), `doi:10.5281/zenodo.24463928`): for every synchronizing DFA
on `n` states and every `1 ≤ r` with `r + 1 < n`, `δ(r) ≤ λ(r) + r + 1`. -/
theorem Automaton.corankGap_le_minCorankLength_add_succ [Nonempty Q]
    (A : Automaton Q α) (hSync : A.IsSynchronizing)
    {r : ℕ} (hrPos : 1 ≤ r) (hrLt : r + 1 < Fintype.card Q) :
    A.corankGap r ≤ A.minCorankLength r + r + 1 := by
  have hSharp := A.corankGap_le_minCorankLength_add_sub_sourceDefect hSync hrPos hrLt
  omega

/-- At most `2 * corank(w)` states belong to fibers of size `≥ 2`. -/
lemma Automaton.card_compl_singletonFibers_le_two_mul (A : Automaton Q α) (w : List α) :
    (Finset.univ \ A.singletonFibers w).card ≤
      2 * (Fintype.card Q - (A.image Finset.univ w).card) := by
  let img := A.image Finset.univ w
  let fiber : Q → Finset Q := fun y => Finset.univ.filter (fun p => A.eval p w = y)
  have hFiberPos : ∀ y ∈ img, 1 ≤ (fiber y).card := by
    intro y hy
    rcases A.mem_image.mp hy with ⟨src, -, rfl⟩
    exact Finset.card_pos.mpr ⟨src, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
  have hDisj : (img : Set Q).PairwiseDisjoint fiber := by
    intro yL _ yR _ hNe
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro p hpL hpR
    simp only [fiber, Finset.mem_filter, Finset.mem_univ, true_and] at hpL hpR
    exact hNe (hpL.symm.trans hpR)
  have hTotalCard : ∑ y ∈ img, (fiber y).card = Fintype.card Q := by
    rw [← Finset.card_biUnion hDisj]
    have hEqUniv : img.biUnion fiber = Finset.univ := by
      ext q
      simp only [Finset.mem_biUnion, Finset.mem_univ, iff_true]
      exact ⟨A.eval q w, A.mem_image.mpr ⟨q, Finset.mem_univ q, rfl⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ q, rfl⟩⟩
    rw [hEqUniv, Finset.card_univ]
  let heavyImg := img.filter (fun y => 2 ≤ (fiber y).card)
  have hComplEq : Finset.univ \ A.singletonFibers w = heavyImg.biUnion fiber := by
    ext q
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Automaton.singletonFibers,
      Finset.mem_filter, Finset.mem_biUnion, heavyImg]
    constructor
    · intro hNotOne
      have hInImg : A.eval q w ∈ img := A.mem_image.mpr ⟨q, Finset.mem_univ q, rfl⟩
      have hPos := hFiberPos (A.eval q w) hInImg
      refine ⟨A.eval q w, ⟨hInImg, ?_⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ q, rfl⟩⟩
      change ¬ (fiber (A.eval q w)).card = 1 at hNotOne
      omega
    · rintro ⟨y, ⟨_, hGeTwo⟩, hInFib⟩
      have hEqY : A.eval q w = y := (Finset.mem_filter.mp hInFib).2
      rw [hEqY]
      change ¬ (fiber y).card = 1
      omega
  have hDisjHeavy : (heavyImg : Set Q).PairwiseDisjoint fiber :=
    hDisj.subset (Finset.filter_subset _ img)
  rw [hComplEq, Finset.card_biUnion hDisjHeavy]
  have hPointwise :
      ∑ y ∈ heavyImg, (fiber y).card ≤ ∑ y ∈ img, 2 * ((fiber y).card - 1) := by
    rw [← Finset.sum_filter_add_sum_filter_not img (fun y => 2 ≤ (fiber y).card)
      (fun y => 2 * ((fiber y).card - 1))]
    have hLeftLe :
        ∑ y ∈ heavyImg, (fiber y).card ≤
          ∑ y ∈ heavyImg, 2 * ((fiber y).card - 1) := by
      refine Finset.sum_le_sum ?_
      intro y hy
      have hGeTwo : 2 ≤ (fiber y).card := (Finset.mem_filter.mp hy).2
      omega
    exact hLeftLe.trans (Nat.le_add_right _ _)
  have hSumSub :
      ∑ y ∈ img, ((fiber y).card - 1) = Fintype.card Q - img.card := by
    have hAddOne : ∑ y ∈ img, (((fiber y).card - 1) + 1) = ∑ y ∈ img, (fiber y).card := by
      refine Finset.sum_congr rfl ?_
      intro y hy
      have hPos := hFiberPos y hy
      omega
    rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one, hTotalCard] at hAddOne
    omega
  rw [← Finset.mul_sum, hSumSub] at hPointwise
  exact hPointwise

/-- **Szykuła's avoiding-word lemma**: for any subsets `∅ ⊂ avoidSet ⊂ S ⊆ Q` in a synchronizing
DFA `A`, there exists a word `w` of length `w.length ≤ card Q - avoidSet.card` that either fails
to cover `avoidSet` (`¬ avoidSet ⊆ A.image S w`) or strictly compresses `S`
(`(A.image S w).card < S.card`). -/
lemma Automaton.exists_avoiding_or_compressing_word (A : Automaton Q α)
    (hSync : A.IsSynchronizing) {avoidSet S : Finset Q}
    (hAvoidNonempty : avoidSet.Nonempty) (hStrictSub : avoidSet ⊂ S) :
    ∃ w : List α,
      w.length ≤ Fintype.card Q - avoidSet.card ∧
      (¬ avoidSet ⊆ A.image S w ∨ (A.image S w).card < S.card) := by
  by_contra hNone
  have hAllCover : ∀ w : List α, w.length ≤ Fintype.card Q - avoidSet.card →
      avoidSet ⊆ A.image S w ∧ (A.image S w).card = S.card := by
    intro w hw
    have hNot : ¬ (¬ avoidSet ⊆ A.image S w ∨ (A.image S w).card < S.card) :=
      fun hOr => hNone ⟨w, hw, hOr⟩
    have hCov : avoidSet ⊆ A.image S w := by
      by_contra hNotCov
      exact hNot (Or.inl hNotCov)
    have hNoDrop : ¬ (A.image S w).card < S.card := fun hLt => hNot (Or.inr hLt)
    have hLe := A.card_image_le S w
    exact ⟨hCov, by omega⟩
  have hCardAvoidLtS : avoidSet.card < S.card := Finset.card_lt_card hStrictSub
  have hSLeQ : S.card ≤ Fintype.card Q := by
    simpa using Finset.card_le_univ S
  have hAvoidPos : 1 ≤ avoidSet.card := Finset.Nonempty.card_pos hAvoidNonempty
  have hSGeTwo : 2 ≤ S.card := by omega
  set dimBound := Fintype.card Q - avoidSet.card - 1
  have hDimSucc : dimBound + 1 = Fintype.card Q - avoidSet.card := by omega
  -- Consider the map `projAndSum : (Q → ℚ) →ₗ[ℚ] (({a // a ∈ avoidSet} → ℚ) × ℚ)` sending `z` to
  -- its restriction on `avoidSet` together with its total sum `∑ q : Q, z q`.
  let projAndSum : (Q → ℚ) →ₗ[ℚ] (({a : Q // a ∈ avoidSet} → ℚ) × ℚ) :=
    { toFun := fun z => (fun a => z a.val, ∑ q : Q, z q)
      map_add' := fun zL zR => by
        apply Prod.ext
        · ext a; simp
        · simp [Finset.sum_add_distrib]
      map_smul' := fun c z => by
        apply Prod.ext
        · ext a; simp
        · simp [smul_eq_mul, Finset.mul_sum] }
  have hSurj : Function.Surjective projAndSum := by
    rintro ⟨targetOnAvoid, targetSum⟩
    rcases Finset.exists_of_ssubset hStrictSub with ⟨outsidePt, _, hOutsideNotAvoid⟩
    let baseVec : Q → ℚ := fun q =>
      if hMem : q ∈ avoidSet then targetOnAvoid ⟨q, hMem⟩ else 0
    let correction : ℚ := targetSum - ∑ q : Q, baseVec q
    let fullVec : Q → ℚ := fun q =>
      baseVec q + if q = outsidePt then correction else 0
    refine ⟨fullVec, ?_⟩
    apply Prod.ext
    · ext a
      have hNeOut : a.val ≠ outsidePt := fun hEq => hOutsideNotAvoid (hEq ▸ a.property)
      change fullVec a.val = targetOnAvoid a
      simp [fullVec, baseVec, a.property, hNeOut]
    · change (∑ q : Q, fullVec q) = targetSum
      simp only [fullVec, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      dsimp [correction]
      ring
  have hKerDim : Module.finrank ℚ (LinearMap.ker projAndSum) = dimBound := by
    have hRankNull := LinearMap.finrank_range_add_finrank_ker projAndSum
    rw [LinearMap.range_eq_top.mpr hSurj, finrank_top] at hRankNull
    simp only [Module.finrank_prod, Module.finrank_pi, Module.finrank_self, Fintype.card_coe]
      at hRankNull
    omega
  have hAllWords := A.subspace_stabilization_obstruction S (LinearMap.ker projAndSum) dimBound
    (le_of_eq hKerDim)
    (fun w hw => (hAllCover w (hDimSucc ▸ hw)).2)
    (fun w hw => by
      rcases hAllCover w (hDimSucc ▸ hw) with ⟨hCov, hCardEq⟩
      rw [LinearMap.mem_ker]
      apply Prod.ext
      · ext a
        have haInS : a.val ∈ S := hStrictSub.1 a.property
        have haInImg : a.val ∈ A.image S w := hCov a.property
        change indicatorVec (A.image S w) a.val - indicatorVec S a.val = 0
        simp [indicatorVec, haInS, haInImg]
      · change (∑ q : Q, (indicatorVec (A.image S w) q - indicatorVec S q)) = 0
        have hSumInd : ∀ T : Finset Q, (∑ q : Q, indicatorVec T q) = (T.card : ℚ) := by
          intro T
          simp [indicatorVec, Finset.univ_inter]
        rw [Finset.sum_sub_distrib, hSumInd, hSumInd, hCardEq, sub_self])
  rcases hSync with ⟨resetW, resetTarget, hResetTarget⟩
  have hAtReset := LinearMap.mem_ker.mp (hAllWords resetW)
  rw [map_sub, A.pushMap_indicatorVec_of_reset S resetW hResetTarget] at hAtReset
  have hFstZero := congrArg Prod.fst hAtReset
  by_cases hTargetInAvoid : resetTarget ∈ avoidSet
  · have hAtTarget := congrFun hFstZero ⟨resetTarget, hTargetInAvoid⟩
    have hTargetInS : resetTarget ∈ S := hStrictSub.1 hTargetInAvoid
    change ((if resetTarget = resetTarget then (S.card : ℚ) else 0) -
      indicatorVec S resetTarget) = 0 at hAtTarget
    simp only [↓reduceIte, indicatorVec, hTargetInS] at hAtTarget
    have hTwoLeQ : (2 : ℚ) ≤ (S.card : ℚ) := by exact_mod_cast hSGeTwo
    linarith
  · rcases hAvoidNonempty with ⟨elem, hElemAvoid⟩
    have hAtElem := congrFun hFstZero ⟨elem, hElemAvoid⟩
    have hElemNe : elem ≠ resetTarget := fun hEq => hTargetInAvoid (hEq ▸ hElemAvoid)
    have hElemInS : elem ∈ S := hStrictSub.1 hElemAvoid
    change ((if elem = resetTarget then (S.card : ℚ) else 0) -
      indicatorVec S elem) = 0 at hAtElem
    simp only [hElemNe, ↓reduceIte, indicatorVec, hElemInS] at hAtElem
    norm_num at hAtElem

/-- **Fiber-multiplicity cheap-gap theorem**: for every synchronizing DFA `A` on `n = card Q`
states, every target corank `1 ≤ r` with `r + 1 < n`, every `tau` with `tau + 1 < n`, and any word
`targetWord` of length `λ(r)` and corank at least `r`, let
`k = n - card (singletonFibers A targetWord)` be its non-singleton fiber state count (at most
`2 * r` whenever `targetWord` has exact corank `r`). Whenever
`2 ≤ card (singletonFibers A targetWord)` (which removes Shitov's `2 * r + 2 ≤ n` half-rank
restriction whenever `targetWord` has concentrated fibers) and `k < δ(tau)`, we have
`δ(r) ≤ λ(tau) + k`. -/
theorem Automaton.corankGap_le_minCorankLength_add_nonSingletonDefect [Nonempty Q]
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
  by_cases hAlreadySmall : (A.image Finset.univ targetWord).card + (r + 1) ≤ Fintype.card Q
  · have hNextLe := A.minCorankLength_le_of_card_add_le hAlreadySmall
    have hAddEq := A.minCorankLength_succ_eq_add_corankGap hSync hrLt
    omega
  have hTargetExact : (A.image Finset.univ targetWord).card = Fintype.card Q - r := by omega
  rcases A.exists_word_minCorankLength hSync (Nat.lt_of_succ_lt hTauLt) with
    ⟨tauWord, hTauLen, hTauCard⟩
  set tauSet := A.image Finset.univ tauWord
  have hTauExact : tauSet.card = Fintype.card Q - tau := by
    by_contra hNe
    have hStrict : tauSet.card + (tau + 1) ≤ Fintype.card Q := by omega
    have hNextLe := A.minCorankLength_le_of_card_add_le hStrict
    have hAddEq := A.minCorankLength_succ_eq_add_corankGap hSync hTauLt
    omega
  set singSet := A.singletonFibers targetWord
  set nonSingCount := Fintype.card Q - singSet.card
  have hSingLeUniv : singSet.card ≤ Fintype.card Q := by
    simpa using Finset.card_le_univ singSet
  have hNonSingPos : 1 ≤ nonSingCount := by
    have hSingSubImg : singSet.card ≤ (A.image Finset.univ targetWord).card := by
      have hInj : Set.InjOn (fun q => A.eval q targetWord) (singSet : Set Q) := by
        intro q₁ hq₁ q₂ _ hEq
        have hFibOne :
            (Finset.univ.filter (fun p => A.eval p targetWord = A.eval q₁ targetWord)).card = 1 :=
          (Finset.mem_filter.mp hq₁).2
        rcases Finset.card_eq_one.mp hFibOne with ⟨uPt, hUEq⟩
        have h1 : q₁ ∈ Finset.univ.filter (fun p => A.eval p targetWord = A.eval q₁ targetWord) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
        have h2 : q₂ ∈ Finset.univ.filter (fun p => A.eval p targetWord = A.eval q₁ targetWord) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hEq.symm⟩
        rw [hUEq] at h1 h2
        exact (Finset.mem_singleton.mp h1).trans (Finset.mem_singleton.mp h2).symm
      rw [← Finset.card_image_of_injOn hInj]
      exact Finset.card_le_card (A.image_subset_image (Finset.subset_univ _) targetWord)
    dsimp [nonSingCount]
    omega
  have hTauNoCompress :
      ∀ w : List α, w.length ≤ nonSingCount → (A.image tauSet w).card = tauSet.card := by
    intro w hw
    have hLe := A.card_image_le tauSet w
    by_contra hNe
    have hComb : (A.image Finset.univ (tauWord ++ w)).card + (tau + 1) ≤ Fintype.card Q := by
      rw [A.image_append]
      change (A.image tauSet w).card + (tau + 1) ≤ Fintype.card Q
      omega
    have hNextLe := A.minCorankLength_le_of_card_add_le hComb
    have hAddEq := A.minCorankLength_succ_eq_add_corankGap hSync hTauLt
    rw [List.length_append, hTauLen] at hNextLe
    omega
  have hSingNonempty : singSet.Nonempty := Finset.card_pos.mp (by omega)
  have hExistsAvoidWord :
      ∃ w : List α, w.length ≤ nonSingCount ∧ ¬ singSet ⊆ A.image tauSet w := by
    by_cases hSub : singSet ⊆ tauSet
    · by_cases hEq : singSet = tauSet
      · have hNotAllClosed : ¬ ∀ sym : α, A.image tauSet [sym] = tauSet := by
          intro hClosed
          rcases hSync with ⟨resetW, hReset⟩
          have hInvAll : ∀ w : List α, A.image tauSet w = tauSet := by
            intro w
            induction w with
            | nil => simp
            | cons sym rest ih =>
                have hStep : A.image tauSet (sym :: rest) =
                    A.image (A.image tauSet [sym]) rest := by
                  simpa using A.image_append tauSet [sym] rest
                rw [hStep, hClosed sym, ih]
          have hResetCard := (A.isResetWord_iff_card_image_univ_le_one resetW).mp hReset
          have hSubReset : A.image tauSet resetW ⊆ A.image Finset.univ resetW :=
            A.image_subset_image (Finset.subset_univ _) resetW
          have hTauLeOne : tauSet.card ≤ 1 := by
            rw [← hInvAll resetW]
            exact (Finset.card_le_card hSubReset).trans hResetCard
          omega
        have hExistsSym : ∃ sym : α, A.image tauSet [sym] ≠ tauSet := by
          by_contra hAllEq
          exact hNotAllClosed (fun sym => by
            by_contra hNe
            exact hAllEq ⟨sym, hNe⟩)
        rcases hExistsSym with ⟨sym, hNeSym⟩
        refine ⟨[sym], by simp; omega, ?_⟩
        intro hSubSym
        rw [hEq] at hSubSym
        have hCardSym := hTauNoCompress [sym] (by simp; omega)
        exact hNeSym (Finset.eq_of_subset_of_card_le hSubSym (le_of_eq hCardSym)).symm
      · have hStrictSub : singSet ⊂ tauSet := lt_of_le_of_ne hSub hEq
        rcases A.exists_avoiding_or_compressing_word hSync hSingNonempty hStrictSub with
          ⟨w, hwLen, hAvoidOrDrop⟩
        have hwLeK : w.length ≤ nonSingCount := hwLen
        rcases hAvoidOrDrop with hAvoid | hDrop
        · exact ⟨w, hwLeK, hAvoid⟩
        · exact absurd (hTauNoCompress w hwLeK) (Nat.ne_of_lt hDrop)
    · exact ⟨[], by simp, by simpa using hSub⟩
  rcases hExistsAvoidWord with ⟨avoidWord, hAvoidLen, hNotSub⟩
  have hExistsMissed : ∃ missed ∈ singSet, missed ∉ A.image tauSet avoidWord := by
    by_contra hAllIn
    apply hNotSub
    intro q hq
    by_contra hNotIn
    exact hAllIn ⟨q, hq, hNotIn⟩
  rcases hExistsMissed with ⟨missed, hMissedSing, hMissedNotIn⟩
  let combined := tauWord ++ avoidWord ++ targetWord
  have hMissedImageAbsent :
      A.eval missed targetWord ∉ A.image Finset.univ combined := by
    dsimp [combined]
    rw [A.image_append, A.image_append]
    change A.eval missed targetWord ∉ A.image (A.image tauSet avoidWord) targetWord
    intro hIn
    rcases A.mem_image.mp hIn with ⟨pre, hPreIn, hPreEval⟩
    have hFibOne :
        (Finset.univ.filter (fun p => A.eval p targetWord = A.eval missed targetWord)).card = 1 :=
      (Finset.mem_filter.mp hMissedSing).2
    rcases Finset.card_eq_one.mp hFibOne with ⟨uniquePt, hUniqueEq⟩
    have hMissedMem : missed ∈ Finset.univ.filter
        (fun p => A.eval p targetWord = A.eval missed targetWord) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
    have hPreMem : pre ∈ Finset.univ.filter
        (fun p => A.eval p targetWord = A.eval missed targetWord) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hPreEval⟩
    rw [hUniqueEq] at hMissedMem hPreMem
    have hPreEqMissed : pre = missed :=
      (Finset.mem_singleton.mp hPreMem).trans (Finset.mem_singleton.mp hMissedMem).symm
    exact hMissedNotIn (hPreEqMissed ▸ hPreIn)
  have hCombSubErase :
      A.image Finset.univ combined ⊆
        (A.image Finset.univ targetWord).erase (A.eval missed targetWord) := by
    intro dst hDst
    refine Finset.mem_erase.mpr ⟨fun hEq => hMissedImageAbsent (hEq ▸ hDst), ?_⟩
    dsimp [combined] at hDst
    exact A.image_univ_append_subset (tauWord ++ avoidWord) targetWord hDst
  have hMissedImgMem : A.eval missed targetWord ∈ A.image Finset.univ targetWord :=
    A.mem_image.mpr ⟨missed, Finset.mem_univ _, rfl⟩
  have hCombCardLe :
      (A.image Finset.univ combined).card + (r + 1) ≤ Fintype.card Q := by
    have hLeErase := Finset.card_le_card hCombSubErase
    rw [Finset.card_erase_of_mem hMissedImgMem, hTargetExact] at hLeErase
    omega
  have hNextLe := A.minCorankLength_le_of_card_add_le hCombCardLe
  have hAddEq := A.minCorankLength_succ_eq_add_corankGap hSync hrLt
  dsimp [combined] at hNextLe
  rw [List.length_append, List.length_append, hTauLen, hTargetLen] at hNextLe
  omega

/-- **Shitov's corank-gap upgrade** (Shitov 2019, `arXiv:1901.06542`): if `1 ≤ r`,
`2 * r + 2 ≤ card Q`, `tau + 1 < card Q`, and `δ(tau) > 2 * r`, then
`δ(r) ≤ λ(tau) + 2 * r`. -/
theorem Automaton.corankGap_le_minCorankLength_add_two_mul [Nonempty Q]
    (A : Automaton Q α) (hSync : A.IsSynchronizing)
    {r tau : ℕ} (hrPos : 1 ≤ r) (hrHalf : 2 * r + 2 ≤ Fintype.card Q)
    (hTauLt : tau + 1 < Fintype.card Q) (hLargeGap : 2 * r < A.corankGap tau) :
    A.corankGap r ≤ A.minCorankLength tau + 2 * r := by
  have hrLt : r + 1 < Fintype.card Q := by omega
  rcases A.exists_word_minCorankLength hSync (Nat.lt_of_succ_lt hrLt) with
    ⟨targetWord, hTargetLen, hTargetCard⟩
  by_cases hAlreadySmall : (A.image Finset.univ targetWord).card + (r + 1) ≤ Fintype.card Q
  · have hNextLe := A.minCorankLength_le_of_card_add_le hAlreadySmall
    have hAddEq := A.minCorankLength_succ_eq_add_corankGap hSync hrLt
    omega
  have hTargetExact : (A.image Finset.univ targetWord).card = Fintype.card Q - r := by omega
  have hComplCard := A.card_compl_singletonFibers_le_two_mul targetWord
  have hSingDiff :
      (Finset.univ \ A.singletonFibers targetWord).card =
        Fintype.card Q - (A.singletonFibers targetWord).card := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ]
  have hSingLeUniv : (A.singletonFibers targetWord).card ≤ Fintype.card Q := by
    simpa using Finset.card_le_univ (A.singletonFibers targetWord)
  have hNonSingLeTwoR : Fintype.card Q - (A.singletonFibers targetWord).card ≤ 2 * r := by
    rw [hSingDiff, hTargetExact] at hComplCard
    omega
  have hRefined := A.corankGap_le_minCorankLength_add_nonSingletonDefect hSync hrPos hrLt hTauLt
    targetWord hTargetLen hTargetCard (by omega) (lt_of_le_of_lt hNonSingLeTwoR hLargeGap)
  omega

end LinearPushforward

section SourceExtendedTightness

def seCycleOrigin (d : ℕ) : Fin (d + 4) := ⟨d, by omega⟩
def seCycleMerge (d : ℕ) : Fin (d + 4) := ⟨d + 1, by omega⟩
def seCycleMid (d : ℕ) : Fin (d + 4) := ⟨d + 2, by omega⟩
def seCycleLast (d : ℕ) : Fin (d + 4) := ⟨d + 3, by omega⟩

lemma seStep_false_of_le (d : ℕ) {q : Fin (d + 4)} (hLe : q.val ≤ d) :
    (sourceExtendedCernyFour d).step q false = seCycleMerge d := by
  dsimp [sourceExtendedCernyFour, seCycleMerge]
  exact ite_eq_left_iff.mpr (fun hNot => absurd hLe hNot)

@[simp] lemma seStep_origin_false (d : ℕ) :
    (sourceExtendedCernyFour d).step (seCycleOrigin d) false = seCycleMerge d :=
  seStep_false_of_le d (le_refl d)

@[simp] lemma seStep_merge_false (d : ℕ) :
    (sourceExtendedCernyFour d).step (seCycleMerge d) false = seCycleMerge d := by
  dsimp [sourceExtendedCernyFour, seCycleMerge]
  exact ite_eq_right_iff.mpr (fun hLe => absurd hLe (by omega))

@[simp] lemma seStep_mid_false (d : ℕ) :
    (sourceExtendedCernyFour d).step (seCycleMid d) false = seCycleMid d := by
  dsimp [sourceExtendedCernyFour, seCycleMid]
  exact ite_eq_right_iff.mpr (fun hLe => absurd hLe (by omega))

@[simp] lemma seStep_last_false (d : ℕ) :
    (sourceExtendedCernyFour d).step (seCycleLast d) false = seCycleLast d := by
  dsimp [sourceExtendedCernyFour, seCycleLast]
  exact ite_eq_right_iff.mpr (fun hLe => absurd hLe (by omega))

@[simp] lemma seStep_origin_true (d : ℕ) :
    (sourceExtendedCernyFour d).step (seCycleOrigin d) true = seCycleMerge d := by
  apply Fin.ext; dsimp [sourceExtendedCernyFour, seCycleOrigin, seCycleMerge]; omega

@[simp] lemma seStep_merge_true (d : ℕ) :
    (sourceExtendedCernyFour d).step (seCycleMerge d) true = seCycleMid d := by
  apply Fin.ext; dsimp [sourceExtendedCernyFour, seCycleMerge, seCycleMid]; omega

@[simp] lemma seStep_mid_true (d : ℕ) :
    (sourceExtendedCernyFour d).step (seCycleMid d) true = seCycleLast d := by
  apply Fin.ext; dsimp [sourceExtendedCernyFour, seCycleMid, seCycleLast]; omega

@[simp] lemma seStep_last_true (d : ℕ) :
    (sourceExtendedCernyFour d).step (seCycleLast d) true = seCycleOrigin d := by
  apply Fin.ext; dsimp [sourceExtendedCernyFour, seCycleLast, seCycleOrigin]; omega

lemma sourceExtendedCernyFour_isSynchronizing (d : ℕ) :
    (sourceExtendedCernyFour d).IsSynchronizing := by
  let w : List Bool := [false, true, true, true, false, true, true, true, false]
  refine ⟨w, seCycleMerge d, fun q => ?_⟩
  have hCases :
      q.val ≤ d ∨ q = seCycleMerge d ∨ q = seCycleMid d ∨ q = seCycleLast d := by
    have hVal : q.val ≤ d ∨ q.val = d + 1 ∨ q.val = d + 2 ∨ q.val = d + 3 := by omega
    rcases hVal with hCaseOrigin | hCaseMerge | hCaseMid | hCaseLast
    · exact Or.inl hCaseOrigin
    · exact Or.inr (Or.inl (Fin.ext hCaseMerge))
    · exact Or.inr (Or.inr (Or.inl (Fin.ext hCaseMid)))
    · exact Or.inr (Or.inr (Or.inr (Fin.ext hCaseLast)))
  rcases hCases with hLe | rfl | rfl | rfl
  · simp [w, Automaton.eval, seStep_false_of_le d hLe]
  · simp [w, Automaton.eval]
  · simp [w, Automaton.eval]
  · simp [w, Automaton.eval]

lemma sourceExtendedCernyFour_sourceDefect (d : ℕ) :
    (sourceExtendedCernyFour d).sourceDefect = d := by
  have hOneEq :
      (sourceExtendedCernyFour d).oneStepImage =
        Finset.univ.filter (fun q : Fin (d + 4) => d ≤ q.val) := by
    ext q
    rw [Automaton.mem_oneStepImage, Finset.mem_filter]
    simp only [Finset.mem_univ, true_and]
    constructor
    · rintro ⟨src, sym, rfl⟩
      cases sym
      · dsimp [sourceExtendedCernyFour]
        split_ifs with hLe
        · change d ≤ d + 1; omega
        · exact le_of_lt (not_le.mp hLe)
      · change d ≤ d + ((src.val - d + 1) % 4)
        omega
    · intro hGe
      have hFour : q.val = d ∨ q.val = d + 1 ∨ q.val = d + 2 ∨ q.val = d + 3 := by omega
      rcases hFour with hCaseOrigin | hCaseMerge | hCaseMid | hCaseLast
      · exact ⟨seCycleLast d, true, (seStep_last_true d).trans (Fin.ext hCaseOrigin.symm)⟩
      · exact ⟨seCycleOrigin d, true, (seStep_origin_true d).trans (Fin.ext hCaseMerge.symm)⟩
      · exact ⟨seCycleMerge d, true, (seStep_merge_true d).trans (Fin.ext hCaseMid.symm)⟩
      · exact ⟨seCycleMid d, true, (seStep_mid_true d).trans (Fin.ext hCaseLast.symm)⟩
  unfold Automaton.sourceDefect
  rw [hOneEq, Fintype.card_fin]
  let emb : Fin 4 ↪ Fin (d + 4) :=
    ⟨fun i => ⟨d + i.val, by omega⟩, fun i j hEq => by
      have hVal := congrArg Fin.val hEq
      dsimp at hVal
      exact Fin.ext (by omega)⟩
  have hMapEq :
      Finset.univ.filter (fun q : Fin (d + 4) => d ≤ q.val) = Finset.univ.map emb := by
    ext q
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
    constructor
    · intro hGe
      refine ⟨⟨q.val - d, by omega⟩, ?_⟩
      apply Fin.ext
      change d + (q.val - d) = q.val
      omega
    · rintro ⟨i, rfl⟩
      change d ≤ d + i.val
      omega
  rw [hMapEq, Finset.card_map, Finset.card_univ, Fintype.card_fin]
  omega

/-- **Arbitrarily large strict separation and tightness of the source-defect bound**:
for every target defect `d ≥ 1`, the `(d + 4)`-state synchronizing binary automaton
`sourceExtendedCernyFour d` has `sourceDefect = d` and at corank `r = d + 1 > d` satisfies
`δ(r) = 3 = λ(r) + max(r - sourceDefect, 0) + 1` (with `r - d = 1` in `ℕ`), attaining our
source-defect bound with exact equality while strictly improving `λ(r) + r + 1 = 3 + d` by `d`. -/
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
  dsimp only
  have hSync := sourceExtendedCernyFour_isSynchronizing d
  have hDef := sourceExtendedCernyFour_sourceDefect d
  let sOrigin : Fin (d + 4) := seCycleOrigin d
  let sMerge : Fin (d + 4) := seCycleMerge d
  let sMid : Fin (d + 4) := seCycleMid d
  let sLast : Fin (d + 4) := seCycleLast d
  have hNeOriginMerge : sOrigin ≠ sMerge := fun h => by have := congrArg Fin.val h; dsimp [sOrigin, sMerge, seCycleOrigin, seCycleMerge] at this; omega
  have hNeOriginMid : sOrigin ≠ sMid := fun h => by have := congrArg Fin.val h; dsimp [sOrigin, sMid, seCycleOrigin, seCycleMid] at this; omega
  have hNeOriginLast : sOrigin ≠ sLast := fun h => by have := congrArg Fin.val h; dsimp [sOrigin, sLast, seCycleOrigin, seCycleLast] at this; omega
  have hNeMergeMid : sMerge ≠ sMid := fun h => by have := congrArg Fin.val h; dsimp [sMerge, sMid, seCycleMerge, seCycleMid] at this; omega
  have hNeMergeLast : sMerge ≠ sLast := fun h => by have := congrArg Fin.val h; dsimp [sMerge, sLast, seCycleMerge, seCycleLast] at this; omega
  have hNeMidLast : sMid ≠ sLast := fun h => by have := congrArg Fin.val h; dsimp [sMid, sLast, seCycleMid, seCycleLast] at this; omega
  have hTripleCard :
      ∀ a b c : Fin (d + 4), a ≠ b → a ≠ c → b ≠ c → ({a, b, c} : Finset (Fin (d + 4))).card = 3 := by
    intro a b c hab hac hbc
    rw [Finset.card_insert_of_notMem (by simp [hab, hac]),
      Finset.card_insert_of_notMem (by simp [hbc]), Finset.card_singleton]
  -- 1. `(sourceExtendedCernyFour d).minCorankLength (d + 1) = 1` via single letter `[false]`.
  have hImgFalse : (sourceExtendedCernyFour d).image Finset.univ [false] = {sMerge, sMid, sLast} := by
    ext q
    rw [(sourceExtendedCernyFour d).mem_image]
    simp only [Finset.mem_univ, true_and, Automaton.eval_singleton, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro ⟨src, rfl⟩
      by_cases hLe : src.val ≤ d
      · exact Or.inl (seStep_false_of_le d hLe)
      · have hCases : src = sMerge ∨ src = sMid ∨ src = sLast := by
          have hVal : src.val = d + 1 ∨ src.val = d + 2 ∨ src.val = d + 3 := by omega
          rcases hVal with hCaseMerge | hCaseMid | hCaseLast
          · exact Or.inl (Fin.ext hCaseMerge)
          · exact Or.inr (Or.inl (Fin.ext hCaseMid))
          · exact Or.inr (Or.inr (Fin.ext hCaseLast))
        rcases hCases with rfl | rfl | rfl
        · exact Or.inl (seStep_merge_false d)
        · exact Or.inr (Or.inl (seStep_mid_false d))
        · exact Or.inr (Or.inr (seStep_last_false d))
    · rintro (rfl | rfl | rfl)
      · exact ⟨sMerge, seStep_merge_false d⟩
      · exact ⟨sMid, seStep_mid_false d⟩
      · exact ⟨sLast, seStep_last_false d⟩
  have hMinOne : (sourceExtendedCernyFour d).minCorankLength (d + 1) = 1 := by
    have hLeOne : (sourceExtendedCernyFour d).minCorankLength (d + 1) ≤ 1 := by
      have hCardAdd :
          ((sourceExtendedCernyFour d).image Finset.univ [false]).card + (d + 1) ≤
            Fintype.card (Fin (d + 4)) := by
        rw [hImgFalse, hTripleCard sMerge sMid sLast hNeMergeMid hNeMergeLast hNeMidLast, Fintype.card_fin]; omega
      simpa using (sourceExtendedCernyFour d).minCorankLength_le_of_card_add_le hCardAdd
    have hPos : 1 ≤ (sourceExtendedCernyFour d).minCorankLength (d + 1) := by
      by_contra hZero
      have hEqZ : (sourceExtendedCernyFour d).minCorankLength (d + 1) = 0 := by omega
      rcases (sourceExtendedCernyFour d).exists_word_minCorankLength hSync
          (by simp : d + 1 < Fintype.card (Fin (d + 4))) with ⟨w, hwLen, hwCard⟩
      rw [hEqZ, List.length_eq_zero_iff] at hwLen
      rw [hwLen, (sourceExtendedCernyFour d).image_nil, Finset.card_univ, Fintype.card_fin]
        at hwCard
      omega
    omega
  -- 2. Upper bound `corankGap (d + 1) ≤ 3` directly from our source-defect theorem.
  have hGapLeThree : (sourceExtendedCernyFour d).corankGap (d + 1) ≤ 3 := by
    have hB := (sourceExtendedCernyFour d).corankGap_le_minCorankLength_add_sub_sourceDefect hSync
      (by omega : 1 ≤ d + 1) (by simp : (d + 1) + 1 < Fintype.card (Fin (d + 4)))
    rw [hMinOne, hDef] at hB
    omega
  -- 3. Lower bound `3 ≤ corankGap (d + 1)`: every word of length `≤ 3` has image size `≥ 3`.
  have hThreeFromWitnesses :
      ∀ (w : List Bool) (a b c : Fin (d + 4)),
        a ≠ b → a ≠ c → b ≠ c →
        a ∈ (sourceExtendedCernyFour d).image Finset.univ w →
        b ∈ (sourceExtendedCernyFour d).image Finset.univ w →
        c ∈ (sourceExtendedCernyFour d).image Finset.univ w →
        3 ≤ ((sourceExtendedCernyFour d).image Finset.univ w).card := by
    intro w a b c hab hac hbc ha hb hc
    have hSub : ({a, b, c} : Finset (Fin (d + 4))) ⊆ (sourceExtendedCernyFour d).image Finset.univ w := by
      intro q hq
      simp only [Finset.mem_insert, Finset.mem_singleton] at hq
      rcases hq with rfl | rfl | rfl <;> assumption
    exact (hTripleCard a b c hab hac hbc) ▸ Finset.card_le_card hSub
  have hStepOneSub :
      ∀ symFirst : Bool, ({sMerge, sMid, sLast} : Finset (Fin (d + 4))) ⊆
        (sourceExtendedCernyFour d).image Finset.univ [symFirst] := by
    intro symFirst q hq
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq
    cases symFirst
    · rcases hq with rfl | rfl | rfl
      · exact (sourceExtendedCernyFour d).mem_image.mpr ⟨sMerge, Finset.mem_univ _, seStep_merge_false d⟩
      · exact (sourceExtendedCernyFour d).mem_image.mpr ⟨sMid, Finset.mem_univ _, seStep_mid_false d⟩
      · exact (sourceExtendedCernyFour d).mem_image.mpr ⟨sLast, Finset.mem_univ _, seStep_last_false d⟩
    · rcases hq with rfl | rfl | rfl
      · exact (sourceExtendedCernyFour d).mem_image.mpr ⟨sOrigin, Finset.mem_univ _, seStep_origin_true d⟩
      · exact (sourceExtendedCernyFour d).mem_image.mpr ⟨sMerge, Finset.mem_univ _, seStep_merge_true d⟩
      · exact (sourceExtendedCernyFour d).mem_image.mpr ⟨sMid, Finset.mem_univ _, seStep_mid_true d⟩
  have hMemTail :
      ∀ (symFirst : Bool) (rest : List Bool) (x : Fin (d + 4)),
        x ∈ ({sMerge, sMid, sLast} : Finset (Fin (d + 4))) →
        (sourceExtendedCernyFour d).eval x rest ∈
          (sourceExtendedCernyFour d).image Finset.univ (symFirst :: rest) := by
    intro symFirst rest x hx
    have hEqApp :
        (sourceExtendedCernyFour d).image Finset.univ (symFirst :: rest) =
          (sourceExtendedCernyFour d).image
            ((sourceExtendedCernyFour d).image Finset.univ [symFirst]) rest := by
      simpa using (sourceExtendedCernyFour d).image_append Finset.univ [symFirst] rest
    rw [hEqApp]
    exact (sourceExtendedCernyFour d).mem_image.mpr ⟨x, hStepOneSub symFirst hx, rfl⟩
  have hMergeMem : sMerge ∈ ({sMerge, sMid, sLast} : Finset (Fin (d + 4))) := by simp
  have hMidMem : sMid ∈ ({sMerge, sMid, sLast} : Finset (Fin (d + 4))) := by simp
  have hLastMem : sLast ∈ ({sMerge, sMid, sLast} : Finset (Fin (d + 4))) := by simp
  have hLenLeThree :
      ∀ w : List Bool, w.length ≤ 3 → 3 ≤ ((sourceExtendedCernyFour d).image Finset.univ w).card := by
    intro w hw
    rcases w with _ | ⟨symFirst, rest⟩
    · exact hThreeFromWitnesses [] sMerge sMid sLast hNeMergeMid hNeMergeLast hNeMidLast
        (by simp) (by simp) (by simp)
    · rcases rest with _ | ⟨symSecond, _ | ⟨symThird, _ | _⟩⟩
      · exact hThreeFromWitnesses [symFirst] sMerge sMid sLast hNeMergeMid hNeMergeLast hNeMidLast
          (hMemTail symFirst [] sMerge hMergeMem) (hMemTail symFirst [] sMid hMidMem) (hMemTail symFirst [] sLast hLastMem)
      · cases symSecond
        · exact hThreeFromWitnesses [symFirst, false] sMerge sMid sLast hNeMergeMid hNeMergeLast hNeMidLast
            (by simpa [Automaton.eval, sMerge] using hMemTail symFirst [false] sMerge hMergeMem)
            (by simpa [Automaton.eval, sMid] using hMemTail symFirst [false] sMid hMidMem)
            (by simpa [Automaton.eval, sLast] using hMemTail symFirst [false] sLast hLastMem)
        · exact hThreeFromWitnesses [symFirst, true] sMid sLast sOrigin hNeMidLast hNeOriginMid.symm hNeOriginLast.symm
            (by simpa [Automaton.eval, sMerge, sMid] using hMemTail symFirst [true] sMerge hMergeMem)
            (by simpa [Automaton.eval, sMid, sLast] using hMemTail symFirst [true] sMid hMidMem)
            (by simpa [Automaton.eval, sLast, sOrigin] using hMemTail symFirst [true] sLast hLastMem)
      · cases symSecond <;> cases symThird
        · exact hThreeFromWitnesses [symFirst, false, false] sMerge sMid sLast hNeMergeMid hNeMergeLast hNeMidLast
            (by simpa [Automaton.eval, sMerge] using hMemTail symFirst [false, false] sMerge hMergeMem)
            (by simpa [Automaton.eval, sMid] using hMemTail symFirst [false, false] sMid hMidMem)
            (by simpa [Automaton.eval, sLast] using hMemTail symFirst [false, false] sLast hLastMem)
        · exact hThreeFromWitnesses [symFirst, false, true] sMid sLast sOrigin hNeMidLast hNeOriginMid.symm hNeOriginLast.symm
            (by simpa [Automaton.eval, sMerge, sMid] using hMemTail symFirst [false, true] sMerge hMergeMem)
            (by simpa [Automaton.eval, sMid, sLast] using hMemTail symFirst [false, true] sMid hMidMem)
            (by simpa [Automaton.eval, sLast, sOrigin] using hMemTail symFirst [false, true] sLast hLastMem)
        · exact hThreeFromWitnesses [symFirst, true, false] sMid sLast sMerge hNeMidLast hNeMergeMid.symm hNeMergeLast.symm
            (by simpa [Automaton.eval, sMerge, sMid] using hMemTail symFirst [true, false] sMerge hMergeMem)
            (by simpa [Automaton.eval, sMid, sLast] using hMemTail symFirst [true, false] sMid hMidMem)
            (by simpa [Automaton.eval, sLast, sOrigin, sMerge] using hMemTail symFirst [true, false] sLast hLastMem)
        · exact hThreeFromWitnesses [symFirst, true, true] sLast sOrigin sMerge hNeOriginLast.symm hNeMergeLast.symm hNeOriginMerge
            (by simpa [Automaton.eval, sMerge, sLast] using hMemTail symFirst [true, true] sMerge hMergeMem)
            (by simpa [Automaton.eval, sMid, sOrigin] using hMemTail symFirst [true, true] sMid hMidMem)
            (by simpa [Automaton.eval, sLast, sMerge] using hMemTail symFirst [true, true] sLast hLastMem)
      · simp only [List.length_cons] at hw
        omega
  have hMinNextGeFour : 4 ≤ (sourceExtendedCernyFour d).minCorankLength (d + 2) := by
    rcases (sourceExtendedCernyFour d).exists_word_minCorankLength hSync
        (by simp : d + 2 < Fintype.card (Fin (d + 4))) with ⟨w, hwLen, hwCard⟩
    rw [Fintype.card_fin] at hwCard
    by_contra hLtFour
    have hwLeThree : w.length ≤ 3 := by omega
    have hGeThree := hLenLeThree w hwLeThree
    omega
  have hGapGeThree : 3 ≤ (sourceExtendedCernyFour d).corankGap (d + 1) := by
    have hAddEq :
        (sourceExtendedCernyFour d).minCorankLength (d + 2) =
          (sourceExtendedCernyFour d).minCorankLength (d + 1) +
            (sourceExtendedCernyFour d).corankGap (d + 1) :=
      (sourceExtendedCernyFour d).minCorankLength_succ_eq_add_corankGap hSync
        (by simp : (d + 1) + 1 < Fintype.card (Fin (d + 4)))
    omega
  have hGapEq : (sourceExtendedCernyFour d).corankGap (d + 1) = 3 := by omega
  refine ⟨hSync, by omega, by simp, hDef, hMinOne, hGapEq, ?_, ?_, ?_⟩
  · omega
  · omega
  · have _ := hdPos; omega

end SourceExtendedTightness

end CernyCubicResetBound
