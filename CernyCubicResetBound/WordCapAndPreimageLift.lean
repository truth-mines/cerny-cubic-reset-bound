module

public import CernyCubicResetBound.MergeGraphsAndBlockCap
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Rational Payment Certificates, Unified Word-Cap Saving, and Near-Bijective Preimage Lifting

This module establishes the two complementary saving engines below `(7 / 48) n^3`, building on
Borisov's `17 / 12` rational payment and common-neighbor preimage-lift framework
(`hexagon:2611.00932v1`, `doi:10.5281/zenodo.24463928`) with sharpened constants and an extended
near-bijective corank band:
1. **Zero-`√2` rational payment certificates and unified word-cap saving**: whenever a word `v`
   of normalized corank `c = C / n ≥ 1 / Q` (`Q = 5 * 10^{11}`) has small dyadic stability defect
   `D(2 |v| + n - 1) - C ≤ ⌊n / J⌋`, combining Borisov's singularity-free block compression cap
   above half-rank with the direct block cap and Shitov's cheap-gap bound (`arXiv:1901.06542`)
   below half-rank yields a strict cubic saving of `(121 / 10^{15}) n^3` below `(7 / 48) n^3`
   via the tightened `(31 / 500) c` linear Bernstein bound on `[1 / (5 * 10^{11}), 1 / 1000]`.
   We also extract a standalone zero-overhead Shitov prefix-anchor dichotomy
   (`Automaton.exists_shitov_prefix_anchor`) for the all-`n` explicit small-remainder bound.
2. **Common-neighbor preimage lifting and extended `(61 / 250)` near-bijective band bound**: when
   `Q * D(n - 1) ≤ n` and `250 * D(⌊n^2 / Q⌋) < 61 * n` (extending the initial corank band from
   `< 0.232` to `< 0.244`), geometric-ratio degree regularization and two-scale nested calm times
   force `δ(r) ≤ ⌊1246 n^2 / 10000⌋ + 1` across `r ∈ [⌊n / 2⌋, ⌊501 n / 1000⌋)`, saving over
   `6.5 * 10^{-7} n^3` below `(7 / 48) n^3`.
-/

@[expose] public section

namespace CernyCubicResetBound

open scoped BigOperators

/-! ### Reusable Pin–Frankl subinterval cap replacement lemma -/

lemma six_mul_sum_choose_cast_rat {low high : ℕ} (hLe : low ≤ high) :
    6 * (∑ r ∈ Finset.Ico low high, ((r + 2).choose 2 : ℚ)) =
      ((high : ℚ) * ((high : ℚ) + 1) * ((high : ℚ) + 2)) -
        ((low : ℚ) * ((low : ℚ) + 1) * ((low : ℚ) + 2)) := by
  have hNat := six_mul_sum_choose_add_two hLe
  have hMono : low * (low + 1) * (low + 2) ≤ high * (high + 1) * (high + 2) := by gcongr
  have hCast :
      ((6 * ∑ r ∈ Finset.Ico low high, (r + 2).choose 2 : ℕ) : ℚ) =
        (((high * (high + 1) * (high + 2) - low * (low + 1) * (low + 2) : ℕ)) : ℚ) := by
    exact_mod_cast hNat
  rw [Nat.cast_sub hMono] at hCast
  push_cast at hCast
  exact hCast

/-- Replacing Pin–Frankl by a uniform upper bound `capVal` on `[idxA, idxB) ⊆ [startIdx, n - 1)`
yields an explicit cubic saving `((idxB^3 - idxA^3) / 6 - (idxB - idxA) * capVal)`. -/
lemma Automaton.sum_corankGap_with_subinterval_cap {Q α : Type*}
    [Fintype Q] [DecidableEq Q] [Nonempty Q]
    (A : Automaton Q α) (hSync : A.IsSynchronizing)
    {startIdx idxA idxB : ℕ} {capVal : ℚ}
    (hStartLeA : startIdx ≤ idxA) (hALeB : idxA ≤ idxB) (hBLeTop : idxB ≤ Fintype.card Q - 1)
    (hCapOnStrip : ∀ r ∈ Finset.Ico idxA idxB, (A.corankGap r : ℚ) ≤ capVal) :
    (∑ r ∈ Finset.Ico startIdx (Fintype.card Q - 1), (A.corankGap r : ℚ)) ≤
      ((Fintype.card Q : ℚ) ^ 3 - (startIdx : ℚ) ^ 3) / 6 -
        (((idxB : ℚ) ^ 3 - (idxA : ℚ) ^ 3) / 6 -
          ((idxB : ℚ) - (idxA : ℚ)) * capVal) +
        (Fintype.card Q : ℚ) ^ 2 := by
  set n := Fintype.card Q
  have hNPos : 1 ≤ n := Fintype.card_pos
  have hSplitFirst :
      (∑ r ∈ Finset.Ico startIdx (n - 1), (A.corankGap r : ℚ)) =
        (∑ r ∈ Finset.Ico startIdx idxA, (A.corankGap r : ℚ)) +
          (∑ r ∈ Finset.Ico idxA idxB, (A.corankGap r : ℚ)) +
          (∑ r ∈ Finset.Ico idxB (n - 1), (A.corankGap r : ℚ)) := by
    rw [← Finset.sum_Ico_consecutive (f := fun r => (A.corankGap r : ℚ))
        (hStartLeA.trans hALeB) hBLeTop,
      ← Finset.sum_Ico_consecutive (f := fun r => (A.corankGap r : ℚ)) hStartLeA hALeB]
  rw [hSplitFirst]
  have hLeftPF :
      (∑ r ∈ Finset.Ico startIdx idxA, (A.corankGap r : ℚ)) ≤
        ∑ r ∈ Finset.Ico startIdx idxA, ((r + 2).choose 2 : ℚ) := by
    refine Finset.sum_le_sum (fun r hr => ?_)
    have hrLt : r < idxA := (Finset.mem_Ico.mp hr).2
    exact_mod_cast A.corankGap_le_choose_add_two hSync (by omega)
  have hRightPF :
      (∑ r ∈ Finset.Ico idxB (n - 1), (A.corankGap r : ℚ)) ≤
        ∑ r ∈ Finset.Ico idxB (n - 1), ((r + 2).choose 2 : ℚ) := by
    refine Finset.sum_le_sum (fun r hr => ?_)
    have hrLt : r < n - 1 := (Finset.mem_Ico.mp hr).2
    exact_mod_cast A.corankGap_le_choose_add_two hSync (by omega)
  have hMidCap :
      (∑ r ∈ Finset.Ico idxA idxB, (A.corankGap r : ℚ)) ≤
        ((idxB : ℚ) - (idxA : ℚ)) * capVal := by
    calc (∑ r ∈ Finset.Ico idxA idxB, (A.corankGap r : ℚ))
        ≤ ∑ _r ∈ Finset.Ico idxA idxB, capVal := Finset.sum_le_sum hCapOnStrip
      _ = ((idxB - idxA : ℕ) : ℚ) * capVal := by simp [Nat.card_Ico]
      _ = ((idxB : ℚ) - (idxA : ℚ)) * capVal := by rw [Nat.cast_sub hALeB]
  have hLeftSix := six_mul_sum_choose_cast_rat hStartLeA
  have hRightSix := six_mul_sum_choose_cast_rat hBLeTop
  have hNPredCast : ((n - 1 : ℕ) : ℚ) = (n : ℚ) - 1 := Nat.cast_sub hNPos
  rw [hNPredCast] at hRightSix
  have hStartLeARat : (startIdx : ℚ) ≤ (idxA : ℚ) := by exact_mod_cast hStartLeA
  have hALeBRat : (idxA : ℚ) ≤ (idxB : ℚ) := by exact_mod_cast hALeB
  have hBLeNRat : (idxB : ℚ) ≤ (n : ℚ) - 1 := by
    rw [← hNPredCast]
    exact_mod_cast hBLeTop
  have hStartNonneg : (0 : ℚ) ≤ (startIdx : ℚ) := by positivity
  have hNGeOneRat : (1 : ℚ) ≤ (n : ℚ) := by exact_mod_cast hNPos
  -- Note `(n - 1) n (n + 1) = n^3 - n ≤ n^3`,
  -- `idxA(idxA+1)(idxA+2) - startIdx(startIdx+1)(startIdx+2) ≤ idxA^3 - startIdx^3 + 3 idxA^2 + 2 idxA`,
  -- and `idxB(idxB+1)(idxB+2) ≥ idxB^3 + 3 idxB^2 + 2 idxB ≥ idxB^3 + 3 idxA^2 + 2 idxA`!
  -- Amazingly, the `3 * idxA^2 + 2 * idxA` error terms CANCEL against `-3 * idxB^2 - 2 * idxB`!!
  have hPolyCancel :
      ((idxA : ℚ) * ((idxA : ℚ) + 1) * ((idxA : ℚ) + 2) -
        (startIdx : ℚ) * ((startIdx : ℚ) + 1) * ((startIdx : ℚ) + 2)) +
      (((n : ℚ) - 1) * (((n : ℚ) - 1) + 1) * (((n : ℚ) - 1) + 2) -
        (idxB : ℚ) * ((idxB : ℚ) + 1) * ((idxB : ℚ) + 2)) ≤
      ((n : ℚ) ^ 3 - (startIdx : ℚ) ^ 3) - ((idxB : ℚ) ^ 3 - (idxA : ℚ) ^ 3) := by
    have hDiffSq : (idxA : ℚ) ^ 2 ≤ (idxB : ℚ) ^ 2 := by nlinarith
    nlinarith
  have hNSqNonneg : (0 : ℚ) ≤ (n : ℚ) ^ 2 := sq_nonneg _
  linarith

/-! ### Rational payment functions and positive-coefficient Bernstein certificates -/

/-- Shitov prefix weight `W(x) = 1 / 16` for `x ≤ 1 / 4` and `x (1 / 2 - x)` for `x > 1 / 4`. -/
def shitovWeight (x : ℚ) : ℚ :=
  if x ≤ 1 / 4 then 1 / 16 else x * (1 / 2 - x)

lemma shitovWeight_le_one_sixteenth (x : ℚ) : shitovWeight x ≤ 1 / 16 := by
  unfold shitovWeight
  split_ifs with hLe
  · exact le_rfl
  · nlinarith [sq_nonneg (x - 1 / 4)]

lemma shitovWeight_nonneg {x : ℚ} (hxNonneg : 0 ≤ x) (hxHalf : x ≤ 1 / 2) :
    0 ≤ shitovWeight x := by
  unfold shitovWeight
  split_ifs with hLe
  · norm_num
  · nlinarith

/-- Prefix payment `p(c, x) = min(c^2 (1 / 2 - x), 2 max(x - c, 0) W(x))`. -/
def prefixPay (c x : ℚ) : ℚ :=
  min (c ^ 2 * (1 / 2 - x)) (2 * max (x - c) 0 * shitovWeight x)

/-- Upper-half rational saving `S_rat(c) = (b^3 - a^3) / 6 - c^2 (b - a)` with
`a = max(1 / 2, (17 / 12) c)` and `b = (1 + c) / 2`. -/
def rationalSaving (c : ℚ) : ℚ :=
  let lowEnd := max (1 / 2 : ℚ) ((17 / 12 : ℚ) * c)
  let highEnd := (1 + c) / 2
  (highEnd ^ 3 - lowEnd ^ 3) / 6 - c ^ 2 * (highEnd - lowEnd)

lemma rationalSaving_eq_of_le_six_seventeenths {c : ℚ} (hc : c ≤ 6 / 17) :
    rationalSaving c = (3 * c + 3 * c ^ 2 - 23 * c ^ 3) / 48 := by
  unfold rationalSaving
  have hMax : max (1 / 2 : ℚ) ((17 / 12 : ℚ) * c) = 1 / 2 :=
    max_eq_left (by linarith)
  dsimp only
  rw [hMax]
  ring

lemma prefixPay_le_eliminated {c x : ℚ} (_hxNonneg : 0 ≤ x) (_hxHalf : x ≤ 1 / 2)
    (hcHalf : c ≤ 1 / 2) :
    prefixPay c x ≤ (c ^ 2 * (1 / 2 - c)) / (1 + 8 * c ^ 2) := by
  have hDenPos : (0 : ℚ) < 1 + 8 * c ^ 2 := by positivity
  rw [le_div_iff₀ hDenPos]
  by_cases hXLeC : x ≤ c
  · have hMaxZero : max (x - c) 0 = 0 := max_eq_right (by linarith)
    have hPayLeZero : prefixPay c x ≤ 0 := by
      unfold prefixPay
      refine (min_le_right _ _).trans ?_
      rw [hMaxZero]
      ring_nf
      exact le_rfl
    have hRhsNonneg : 0 ≤ c ^ 2 * (1 / 2 - c) := by
      have : 0 ≤ 1 / 2 - c := by linarith
      positivity
    nlinarith [sq_nonneg c]
  · have hCLtX : c < x := not_le.mp hXLeC
    have hMaxEq : max (x - c) 0 = x - c := max_eq_left (by linarith)
    have hPayFirst : prefixPay c x ≤ c ^ 2 * (1 / 2 - x) := min_le_left _ _
    have hPaySecond : prefixPay c x ≤ (x - c) / 8 := by
      have hRight : prefixPay c x ≤ 2 * max (x - c) 0 * shitovWeight x := min_le_right _ _
      rw [hMaxEq] at hRight
      have hWLe := shitovWeight_le_one_sixteenth x
      have hPosFactor : 0 ≤ 2 * (x - c) := by linarith
      have hMul := mul_le_mul_of_nonneg_left hWLe hPosFactor
      linarith
    have hEightPay : 8 * c ^ 2 * prefixPay c x ≤ c ^ 2 * (x - c) := by
      have hCSq : 0 ≤ c ^ 2 := sq_nonneg c
      nlinarith
    linarith

lemma prefixPay_le_quarter_sq {c x : ℚ} (hcThird : 1 / 3 ≤ c) (_hcHalf : c ≤ 1 / 2)
    (hxHalf : x ≤ 1 / 2) :
    prefixPay c x ≤ (1 / 4) * (1 / 2 - c) ^ 2 := by
  by_cases hXLeC : x ≤ c
  · have hMaxZero : max (x - c) 0 = 0 := max_eq_right (by linarith)
    have hPayLeZero : prefixPay c x ≤ 0 := by
      unfold prefixPay
      refine (min_le_right _ _).trans ?_
      rw [hMaxZero]
      ring_nf
      exact le_rfl
    have hSqNonneg : 0 ≤ (1 / 4 : ℚ) * (1 / 2 - c) ^ 2 := by positivity
    linarith
  · have hCLtX : c < x := not_le.mp hXLeC
    have hXQuarter : ¬ (x ≤ 1 / 4) := by linarith
    have hWEq : shitovWeight x = x * (1 / 2 - x) := by
      unfold shitovWeight
      simp only [hXQuarter, ↓reduceIte]
    have hMaxEq : max (x - c) 0 = x - c := max_eq_left (by linarith)
    have hRight : prefixPay c x ≤ 2 * (x - c) * (x * (1 / 2 - x)) := by
      have hMin := min_le_right (c ^ 2 * (1 / 2 - x)) (2 * max (x - c) 0 * shitovWeight x)
      simp [prefixPay, hMaxEq, hWEq]
    have hTwoXLeOne : 2 * x ≤ 1 := by linarith
    have hNonnegProd : 0 ≤ (x - c) * (1 / 2 - x) := by nlinarith
    have hDropTwoX : 2 * (x - c) * (x * (1 / 2 - x)) ≤ (x - c) * (1 / 2 - x) := by nlinarith
    have hAmGm : (x - c) * (1 / 2 - x) ≤ (1 / 4) * (1 / 2 - c) ^ 2 := by
      nlinarith [sq_nonneg (x - (c + 1 / 2) / 2)]
    linarith

/-- **Sharpened rational payment certificate across `[1 / (5 * 10^11), 1 / 2]`** (sharpening the
`17 / 12` rational payment construction of Borisov, `hexagon:2611.00932v1`):
`S_rat(c) - p(c, x) ≥ 31 / (500 * 5 * 10^{11}) = 124 / 10^{15}` uniformly for all `x ∈ [0, 1 / 2]`. -/
theorem rationalSaving_sub_prefixPay_ge_linear_target {c x : ℚ}
    (hcLow : 1 / (5 * 10 ^ 11 : ℚ) ≤ c) (hcHalf : c ≤ 1 / 2)
    (hxNonneg : 0 ≤ x) (hxHalf : x ≤ 1 / 2) :
    31 / (500 * (5 * 10 ^ 11) : ℚ) ≤ rationalSaving c - prefixPay c x := by
  by_cases hcTenth : c ≤ 1 / 10
  · rw [rationalSaving_eq_of_le_six_seventeenths (by linarith)]
    have hPaySimple : prefixPay c x ≤ c ^ 2 / 2 := by
      refine (min_le_left _ _).trans ?_
      have hCSq : 0 ≤ c ^ 2 := sq_nonneg c
      nlinarith
    have hDiffEq :
        (3 * c + 3 * c ^ 2 - 23 * c ^ 3) / 48 - c ^ 2 / 2 =
          c * (3 - 21 * c - 23 * c ^ 2) / 48 := by ring
    by_cases hcThousandth : c ≤ 1 / 1000
    · have hCSqLe : c ^ 2 ≤ (1 / 1000 : ℚ) ^ 2 := by nlinarith
      have hFactorGe : (372 / 125 : ℚ) ≤ 3 - 21 * c - 23 * c ^ 2 := by linarith
      have hProdGe : (31 / 500 : ℚ) * c ≤ c * (3 - 21 * c - 23 * c ^ 2) / 48 := by nlinarith
      linarith
    · have hcGt : (1 / 1000 : ℚ) < c := not_le.mp hcThousandth
      have hCSqLe : c ^ 2 ≤ (1 / 10 : ℚ) ^ 2 := by nlinarith
      have hFactorGe : (67 / 100 : ℚ) ≤ 3 - 21 * c - 23 * c ^ 2 := by linarith
      have hProdGe : (67 / 4800000 : ℚ) ≤ c * (3 - 21 * c - 23 * c ^ 2) / 48 := by nlinarith
      linarith
  · by_cases hcThird : c ≤ 1 / 3
    · have hcGtTenth : (1 / 10 : ℚ) < c := not_le.mp hcTenth
      rw [rationalSaving_eq_of_le_six_seventeenths (by linarith)]
      have hPayElim := prefixPay_le_eliminated hxNonneg hxHalf hcHalf
      -- Positive-coefficient degree-5 Bernstein certificate on `[1 / 10, 1 / 3]`.
      set tParam := (30 / 7 : ℚ) * (c - 1 / 10)
      set uParam := (30 / 7 : ℚ) * (1 / 3 - c)
      have htNonneg : 0 ≤ tParam := by dsimp [tParam]; linarith
      have huNonneg : 0 ≤ uParam := by dsimp [uParam]; linarith
      have hCEq : c = (uParam * (1 / 10 : ℚ) + tParam * (1 / 3 : ℚ)) := by
        dsimp [tParam, uParam]; ring
      have hTU : tParam + uParam = 1 := by dsimp [tParam, uParam]; ring
      have hBernstein :
          c * ((1 + 8 * c ^ 2) * (3 + 3 * c - 23 * c ^ 2) - 48 * c * (1 / 2 - c)) -
            (48 / 5000 : ℚ) * (1 + 8 * c ^ 2) =
          (16149 / 125000 : ℚ) * uParam ^ 5 +
            5 * (132433 / 937500 : ℚ) * tParam * uParam ^ 4 +
            10 * (1309903 / 11250000 : ℚ) * tParam ^ 2 * uParam ^ 3 +
            10 * (148757 / 1406250 : ℚ) * tParam ^ 3 * uParam ^ 2 +
            5 * (151949 / 1265625 : ℚ) * tParam ^ 4 * uParam +
            (371 / 151875 : ℚ) * tParam ^ 5 := by
        have hUEq : uParam = 1 - tParam := by linarith
        have hCFromT : c = (3 + 7 * tParam) / 30 := by dsimp [tParam]; ring
        rw [hUEq, hCFromT]
        ring
      have hBernNonneg :
          0 ≤ c * ((1 + 8 * c ^ 2) * (3 + 3 * c - 23 * c ^ 2) - 48 * c * (1 / 2 - c)) -
            (48 / 5000 : ℚ) * (1 + 8 * c ^ 2) := by
        rw [hBernstein]
        positivity
      have hDenPos : (0 : ℚ) < 48 * (1 + 8 * c ^ 2) := by positivity
      have hFracGe :
          (1 / 5000 : ℚ) ≤
            (3 * c + 3 * c ^ 2 - 23 * c ^ 3) / 48 -
              (c ^ 2 * (1 / 2 - c)) / (1 + 8 * c ^ 2) := by
        have hCombine :
            (3 * c + 3 * c ^ 2 - 23 * c ^ 3) / 48 -
              (c ^ 2 * (1 / 2 - c)) / (1 + 8 * c ^ 2) - (1 / 5000 : ℚ) =
            (c * ((1 + 8 * c ^ 2) * (3 + 3 * c - 23 * c ^ 2) - 48 * c * (1 / 2 - c)) -
              (48 / 5000 : ℚ) * (1 + 8 * c ^ 2)) / (48 * (1 + 8 * c ^ 2)) := by
          have hOnePlusNe : (1 + 8 * c ^ 2 : ℚ) ≠ 0 := by positivity
          field_simp [hOnePlusNe]
        have hDivNonneg :
            0 ≤ (c * ((1 + 8 * c ^ 2) * (3 + 3 * c - 23 * c ^ 2) - 48 * c * (1 / 2 - c)) -
              (48 / 5000 : ℚ) * (1 + 8 * c ^ 2)) / (48 * (1 + 8 * c ^ 2)) :=
          div_nonneg hBernNonneg (le_of_lt hDenPos)
        linarith
      linarith
    · have hcGtThird : (1 / 3 : ℚ) ≤ c := le_of_lt (not_le.mp hcThird)
      have hPayQuarter := prefixPay_le_quarter_sq hcGtThird hcHalf hxHalf
      by_cases hcSixSev : c ≤ 6 / 17
      · rw [rationalSaving_eq_of_le_six_seventeenths hcSixSev]
        set tParam := (51 : ℚ) * (c - 1 / 3)
        set uParam := (51 : ℚ) * (6 / 17 - c)
        have htNonneg : 0 ≤ tParam := by dsimp [tParam]; linarith
        have huNonneg : 0 ≤ uParam := by dsimp [uParam]; linarith
        have hBernstein :
            (3 * c + 3 * c ^ 2 - 23 * c ^ 3) / 48 - (1 / 4) * (1 / 2 - c) ^ 2 - (1 / 400 : ℚ) =
              (19 / 32400 : ℚ) * uParam ^ 3 +
                3 * (47 / 61200 : ℚ) * tParam * uParam ^ 2 +
                3 * (899 / 1040400 : ℚ) * tParam ^ 2 * uParam +
                (6848 / 7860800 : ℚ) * tParam ^ 3 := by
          have hUEq : uParam = 1 - tParam := by dsimp [tParam, uParam]; ring
          have hCFromT : c = 1 / 3 + tParam / 51 := by dsimp [tParam]; ring
          rw [hUEq, hCFromT]
          ring
        have hNonneg :
            0 ≤ (3 * c + 3 * c ^ 2 - 23 * c ^ 3) / 48 -
              (1 / 4) * (1 / 2 - c) ^ 2 - (1 / 400 : ℚ) := by
          rw [hBernstein]
          positivity
        linarith
      · have hcGtSixSev : (6 / 17 : ℚ) ≤ c := le_of_lt (not_le.mp hcSixSev)
        have hSaveAbove :
            rationalSaving c =
              (((1 + c) / 2) ^ 3 - ((17 / 12) * c) ^ 3) / 6 -
                c ^ 2 * ((1 + c) / 2 - (17 / 12) * c) := by
          unfold rationalSaving
          have hMax : max (1 / 2 : ℚ) ((17 / 12 : ℚ) * c) = (17 / 12 : ℚ) * c :=
            max_eq_right (by linarith)
          dsimp only
          rw [hMax]
        rw [hSaveAbove]
        set tParam := (34 / 5 : ℚ) * (c - 6 / 17)
        set uParam := (34 / 5 : ℚ) * (1 / 2 - c)
        have htNonneg : 0 ≤ tParam := by dsimp [tParam]; linarith
        have huNonneg : 0 ≤ uParam := by dsimp [uParam]; linarith
        have hBernstein :
            (((1 + c) / 2) ^ 3 - ((17 / 12) * c) ^ 3) / 6 -
              c ^ 2 * ((1 + c) / 2 - (17 / 12) * c) -
              (1 / 4) * (1 / 2 - c) ^ 2 - (55 / 82944 : ℚ) =
            (265 / 78608 - 55 / 82944 : ℚ) * uParam ^ 3 +
              3 * (565 / 166464 - 55 / 82944 : ℚ) * tParam * uParam ^ 2 +
              3 * (235 / 117504 - 55 / 82944 : ℚ) * tParam ^ 2 * uParam := by
          have hUEq : uParam = 1 - tParam := by dsimp [tParam, uParam]; ring
          have hCFromT : c = 6 / 17 + (5 / 34) * tParam := by dsimp [tParam]; ring
          rw [hUEq, hCFromT]
          ring
        have hNonneg :
            0 ≤ (((1 + c) / 2) ^ 3 - ((17 / 12) * c) ^ 3) / 6 -
              c ^ 2 * ((1 + c) / 2 - (17 / 12) * c) -
              (1 / 4) * (1 / 2 - c) ^ 2 - (55 / 82944 : ℚ) := by
          rw [hBernstein]
          positivity
        linarith

/-- Bernstein certificate on `c ∈ [1 / 2, 505 / 1000]` above half-rank. -/
lemma half_to_nearHalf_saving_ge {c : ℚ} (hcLow : 1 / 2 ≤ c) (hcHigh : c ≤ 505 / 1000) :
    (55 / 82944 : ℚ) ≤
      (c ^ 3 - 1 / 8) / 6 +
        ((((1 + c) / 2) ^ 3 - ((17 / 12) * c) ^ 3) / 6 -
          (c / 2) * ((1 + c) / 2 - (17 / 12) * c)) := by
  set tParam := (200 : ℚ) * (c - 1 / 2)
  set uParam := (200 : ℚ) * (505 / 1000 - c)
  have htNonneg : 0 ≤ tParam := by dsimp [tParam]; linarith
  have huNonneg : 0 ≤ uParam := by dsimp [uParam]; linarith
  have hBernstein :
      (c ^ 3 - 1 / 8) / 6 +
        ((((1 + c) / 2) ^ 3 - ((17 / 12) * c) ^ 3) / 6 -
          (c / 2) * ((1 + c) / 2 - (17 / 12) * c)) -
        (55 / 82944 : ℚ) =
      3 * (7139 / 8294400 - 55 / 82944 : ℚ) * tParam * uParam ^ 2 +
        3 * (878431 / 829440000 - 55 / 82944 : ℚ) * tParam ^ 2 * uParam +
        (104356331 / 82944000000 - 55 / 82944 : ℚ) * tParam ^ 3 := by
    have hUEq : uParam = 1 - tParam := by dsimp [tParam, uParam]; ring
    have hCFromT : c = 1 / 2 + tParam / 200 := by dsimp [tParam]; ring
    rw [hUEq, hCFromT]
    ring
  have hNonneg :
      0 ≤ (c ^ 3 - 1 / 8) / 6 +
        ((((1 + c) / 2) ^ 3 - ((17 / 12) * c) ^ 3) / 6 -
          (c / 2) * ((1 + c) / 2 - (17 / 12) * c)) -
        (55 / 82944 : ℚ) := by
    rw [hBernstein]
    positivity
  linarith

/-! ### Dyadic stability schedule and Branch-A linear-scale word-cap saving -/

section LinearScaleWordCap

/-- Dyadic recurrence `ℓ_0 = initLen`, `ℓ_{k + 1} = 2 ℓ_k + stepAdd`. -/
def dyadicLengthSeq (initLen stepAdd : ℕ) : ℕ → ℕ
  | 0 => initLen
  | k + 1 => 2 * dyadicLengthSeq initLen stepAdd k + stepAdd

lemma dyadicLengthSeq_mono (initLen stepAdd k : ℕ) :
    dyadicLengthSeq initLen stepAdd k ≤ dyadicLengthSeq initLen stepAdd (k + 1) := by
  dsimp [dyadicLengthSeq]
  omega

lemma dyadicLengthSeq_le_pow (initLen n k : ℕ) (hPos : 1 ≤ n) :
    dyadicLengthSeq initLen (n - 1) k + n ≤ 2 ^ k * (initLen + n) := by
  induction k with
  | zero => dsimp [dyadicLengthSeq]; simp
  | succ prev ih =>
      dsimp [dyadicLengthSeq]
      have hTwoMul :
          2 * (dyadicLengthSeq initLen (n - 1) prev + n) ≤ 2 * (2 ^ prev * (initLen + n)) :=
        Nat.mul_le_mul_left 2 ih
      have hPowSucc : 2 ^ (prev + 1) * (initLen + n) = 2 * (2 ^ prev * (initLen + n)) := by ring
      rw [hPowSucc]
      omega

/-- **Dyadic stability schedule**: for any synchronizing DFA on `n` states, any `initLen`, and
any `steps ≥ 1`, there exists a word `v` of length `|v| ≤ 2^{steps} (initLen + n)` with
`corank(v) ≥ D(initLen)` and stability defect `D(2 |v| + n - 1) - corank(v) ≤ ⌊n / steps⌋`. -/
lemma Automaton.exists_dyadic_stable_word {Q α : Type*} [Fintype Q] [DecidableEq Q] [Nonempty Q]
    (A : Automaton Q α) (hSync : A.IsSynchronizing) (initLen : ℕ)
    {steps : ℕ} (hStepsPos : 1 ≤ steps) :
    ∃ v : List α,
      v.length ≤ 2 ^ steps * (initLen + Fintype.card Q) ∧
      A.maxCorankAtLength initLen ≤ Fintype.card Q - (A.image Finset.univ v).card ∧
      A.maxCorankAtLength (2 * v.length + (Fintype.card Q - 1)) -
        (Fintype.card Q - (A.image Finset.univ v).card) ≤ Fintype.card Q / steps := by
  set n := Fintype.card Q
  have hNPos : 1 ≤ n := Fintype.card_pos
  let lenSeq := dyadicLengthSeq initLen (n - 1)
  rcases exists_calm_step
    (seq := fun k => A.maxCorankAtLength (lenSeq k))
    (cap := n)
    (fun k => A.maxCorankAtLength_mono (dyadicLengthSeq_mono initLen (n - 1) k))
    (fun k => le_of_lt (A.maxCorankAtLength_lt_card (lenSeq k)))
    hStepsPos 0 1 with ⟨idx, hIdxLt, hCalmDiff⟩
  simp only [zero_add, mul_one] at hCalmDiff
  rcases A.exists_word_maxCorankAtLength hSync (lenSeq idx) with ⟨v, hvLen, hvCorank, _⟩
  have hInitLeIdx : initLen ≤ lenSeq idx := by
    have hZeroEq : initLen = lenSeq 0 := rfl
    rw [hZeroEq]
    exact mono_le_of_step (dyadicLengthSeq_mono initLen (n - 1)) (Nat.zero_le idx)
  have hPowMono : 2 ^ idx ≤ 2 ^ steps :=
    Nat.pow_le_pow_right (by decide : 1 ≤ 2) (le_of_lt hIdxLt)
  have hLenBound : v.length ≤ 2 ^ steps * (initLen + n) := by
    have hAtIdx := dyadicLengthSeq_le_pow initLen n idx hNPos
    have hMulMono := Nat.mul_le_mul_right (initLen + n) hPowMono
    dsimp [lenSeq] at hvLen
    omega
  have hDoubleLe : 2 * v.length + (n - 1) ≤ lenSeq (idx + 1) := by
    dsimp [lenSeq] at hvLen
    dsimp [lenSeq, dyadicLengthSeq]
    omega
  have hDefectLe :
      A.maxCorankAtLength (2 * v.length + (n - 1)) - (n - (A.image Finset.univ v).card) ≤
        n / steps := by
    rw [hvCorank]
    have hMonoDouble := A.maxCorankAtLength_mono hDoubleLe
    omega
  exact ⟨v, hLenBound, hvCorank.symm ▸ A.maxCorankAtLength_mono hInitLeIdx, hDefectLe⟩

/-- Pointwise quadratic optimization for Shitov's prefix sum: for `0 ≤ rho ≤ halfRank ≤ n / 2`
and `m ≤ halfRank`, `m * (halfRank - max rho m) ≤ shitovWeight (rho / n) * n^2` over `ℚ`. -/
lemma shitov_inner_product_le_weight {n halfRank rho m : ℕ}
    (hHalfLe : 2 * halfRank ≤ n) (hRhoLeHalf : rho ≤ halfRank) (hMLeHalf : m ≤ halfRank)
    (hNPos : 1 ≤ n) :
    ((m * (halfRank - max rho m) : ℕ) : ℚ) ≤
      shitovWeight ((rho : ℚ) / (n : ℚ)) * (n : ℚ) ^ 2 := by
  set tVal : ℚ := ((max rho m : ℕ) : ℚ)
  have hMaxLeHalf : max rho m ≤ halfRank := max_le hRhoLeHalf hMLeHalf
  have hMLeMax : (m : ℚ) ≤ tVal := by
    dsimp [tVal]
    exact_mod_cast le_max_right rho m
  have hRhoLeT : (rho : ℚ) ≤ tVal := by
    dsimp [tVal]
    exact_mod_cast le_max_left rho m
  have hHalfRatLe : (halfRank : ℚ) ≤ (n : ℚ) / 2 := by
    have : 2 * (halfRank : ℚ) ≤ (n : ℚ) := by exact_mod_cast hHalfLe
    linarith
  have hTLeHalfN : tVal ≤ (n : ℚ) / 2 := by
    have : tVal ≤ (halfRank : ℚ) := by
      dsimp [tVal]
      exact_mod_cast hMaxLeHalf
    linarith
  have hCastProd :
      ((m * (halfRank - max rho m) : ℕ) : ℚ) ≤ tVal * ((n : ℚ) / 2 - tVal) := by
    rw [Nat.cast_mul, Nat.cast_sub hMaxLeHalf]
    have hSubNonneg : 0 ≤ (halfRank : ℚ) - tVal := by
      have : tVal ≤ (halfRank : ℚ) := by dsimp [tVal]; exact_mod_cast hMaxLeHalf
      linarith
    have hStepA : (m : ℚ) * ((halfRank : ℚ) - tVal) ≤ tVal * ((halfRank : ℚ) - tVal) :=
      mul_le_mul_of_nonneg_right hMLeMax hSubNonneg
    have hTNonneg : 0 ≤ tVal := by dsimp [tVal]; positivity
    have hStepB : tVal * ((halfRank : ℚ) - tVal) ≤ tVal * ((n : ℚ) / 2 - tVal) :=
      mul_le_mul_of_nonneg_left (by linarith) hTNonneg
    exact hStepA.trans hStepB
  refine hCastProd.trans ?_
  unfold shitovWeight
  have hNPosRat : (0 : ℚ) < (n : ℚ) := by exact_mod_cast hNPos
  split_ifs with hQuarter
  · nlinarith [sq_nonneg (tVal - (n : ℚ) / 4)]
  · have hQuarterLt : (n : ℚ) / 4 < (rho : ℚ) := by
      have hGt : (1 / 4 : ℚ) < (rho : ℚ) / (n : ℚ) := not_le.mp hQuarter
      rwa [lt_div_iff₀ hNPosRat, show (1 / 4 : ℚ) * (n : ℚ) = (n : ℚ) / 4 by ring] at hGt
    have hDiffIdentity :
        ((rho : ℚ) / (n : ℚ)) * (1 / 2 - (rho : ℚ) / (n : ℚ)) * (n : ℚ) ^ 2 -
          tVal * ((n : ℚ) / 2 - tVal) =
        (tVal - (rho : ℚ)) * (tVal + (rho : ℚ) - (n : ℚ) / 2) := by
      field_simp [ne_of_gt hNPosRat]
      ring
    nlinarith

/-- **Standalone Shitov prefix-anchor dichotomy** (extracted from Shitov's cheap-gap summation,
`arXiv:1901.06542`): for any synchronizing DFA on `n ≥ 4` states and any word `v` of corank
`corank = n - |Q · v| ≤ n / 2`, there exists an anchor index `rho ≤ n / 2` such that
simultaneously:
1. `A.minCorankLength rho ≤ n ^ 2`, and
2. `(A.minCorankLength (n / 2) : ℚ) ≤
      (2 * max ((rho : ℚ) / (n : ℚ) - (corank : ℚ) / (n : ℚ)) 0 *
        shitovWeight ((rho : ℚ) / (n : ℚ))) * (n : ℚ) ^ 3 +
      ((n : ℚ) / 2) * (v.length : ℚ) + (n : ℚ) ^ 2`. -/
theorem Automaton.exists_shitov_prefix_anchor {Q α : Type*}
    [Fintype Q] [DecidableEq Q] [Nonempty Q]
    (A : Automaton Q α) (hSync : A.IsSynchronizing) (v : List α)
    (hnGeFour : 4 ≤ Fintype.card Q)
    (hCorankLeHalf : Fintype.card Q - (A.image Finset.univ v).card ≤ Fintype.card Q / 2) :
    let n := Fintype.card Q
    let corank := n - (A.image Finset.univ v).card
    let cRat : ℚ := (corank : ℚ) / (n : ℚ)
    ∃ rho ≤ n / 2,
      A.minCorankLength rho ≤ n ^ 2 ∧
      (A.minCorankLength (n / 2) : ℚ) ≤
        (2 * max ((rho : ℚ) / (n : ℚ) - cRat) 0 *
          shitovWeight ((rho : ℚ) / (n : ℚ))) * (n : ℚ) ^ 3 +
        ((n : ℚ) / 2) * (v.length : ℚ) + (n : ℚ) ^ 2 := by
  dsimp only
  set n := Fintype.card Q
  set corank := n - (A.image Finset.univ v).card
  set cRat : ℚ := (corank : ℚ) / (n : ℚ)
  set halfRank := n / 2
  have hNPos : 1 ≤ n := by omega
  have hNPosRat : (0 : ℚ) < (n : ℚ) := by positivity
  have hCorankLtN : corank < n := by dsimp [halfRank] at hCorankLeHalf; omega
  have hMinCorankLeV : A.minCorankLength corank ≤ v.length := by
    have hImgLe : (A.image Finset.univ v).card ≤ n := by simpa using A.card_image_le Finset.univ v
    exact A.minCorankLength_le_of_card_add_le (by omega)
  set kHalf := (n - 2) / 2
  by_cases hAllSmall : ∀ j < halfRank, A.corankGap j ≤ 2 * kHalf
  · refine ⟨halfRank, le_rfl, ?_, ?_⟩
    · rw [A.minCorankLength_eq_add_sum_corankGap hSync (Nat.zero_le halfRank)
        (by dsimp [halfRank]; omega), A.minCorankLength_zero, zero_add]
      have hSumNat : ∑ j ∈ Finset.Ico 0 halfRank, A.corankGap j ≤ halfRank * (2 * kHalf) := by
        calc ∑ j ∈ Finset.Ico 0 halfRank, A.corankGap j
            ≤ ∑ _j ∈ Finset.Ico 0 halfRank, (2 * kHalf) :=
              Finset.sum_le_sum (fun j hj => hAllSmall j (Finset.mem_Ico.mp hj).2)
          _ = halfRank * (2 * kHalf) := by simp
      have hProdLeNSq : halfRank * (2 * kHalf) ≤ n ^ 2 := by
        have hHLe : halfRank ≤ n := Nat.div_le_self n 2
        have hTwoKLe : 2 * kHalf ≤ n := by dsimp [kHalf]; omega
        simpa only [sq] using Nat.mul_le_mul hHLe hTwoKLe
      exact hSumNat.trans hProdLeNSq
    · have hHalfLeNSq : A.minCorankLength halfRank ≤ n ^ 2 := by
        rw [A.minCorankLength_eq_add_sum_corankGap hSync (Nat.zero_le halfRank)
          (by dsimp [halfRank]; omega), A.minCorankLength_zero, zero_add]
        have hSumNat : ∑ j ∈ Finset.Ico 0 halfRank, A.corankGap j ≤ halfRank * (2 * kHalf) := by
          calc ∑ j ∈ Finset.Ico 0 halfRank, A.corankGap j
              ≤ ∑ _j ∈ Finset.Ico 0 halfRank, (2 * kHalf) :=
                Finset.sum_le_sum (fun j hj => hAllSmall j (Finset.mem_Ico.mp hj).2)
            _ = halfRank * (2 * kHalf) := by simp
        have hHLe : halfRank ≤ n := Nat.div_le_self n 2
        have hTwoKLe : 2 * kHalf ≤ n := by dsimp [kHalf]; omega
        exact hSumNat.trans (by simpa only [sq] using Nat.mul_le_mul hHLe hTwoKLe)
      have hCast : (A.minCorankLength halfRank : ℚ) ≤ (n : ℚ) ^ 2 := by exact_mod_cast hHalfLeNSq
      have hxNonneg : (0 : ℚ) ≤ (halfRank : ℚ) / (n : ℚ) := by positivity
      have hxHalf : (halfRank : ℚ) / (n : ℚ) ≤ 1 / 2 := by
        rw [div_le_iff₀ hNPosRat]
        have : 2 * halfRank ≤ n := by dsimp [halfRank]; omega
        have hC : 2 * (halfRank : ℚ) ≤ (n : ℚ) := by exact_mod_cast this
        linarith
      have hWNonneg := shitovWeight_nonneg hxNonneg hxHalf
      have hMaxNonneg : (0 : ℚ) ≤ max ((halfRank : ℚ) / (n : ℚ) - cRat) 0 := le_max_right _ _
      have hTerm1 : (0 : ℚ) ≤
          (2 * max ((halfRank : ℚ) / (n : ℚ) - cRat) 0 *
            shitovWeight ((halfRank : ℚ) / (n : ℚ))) * (n : ℚ) ^ 3 := by positivity
      have hTerm2 : (0 : ℚ) ≤ ((n : ℚ) / 2) * (v.length : ℚ) := by positivity
      linarith
  · have hHasLarge : ∃ j : ℕ, j < halfRank ∧ 2 * kHalf < A.corankGap j := by
      by_contra hNo
      exact hAllSmall (fun j hj => not_lt.mp (fun hGt => hNo ⟨j, hj, hGt⟩))
    let largeSet : Set ℕ := {j : ℕ | j < halfRank ∧ 2 * kHalf < A.corankGap j}
    set rho := sInf largeSet
    have hRhoMem : rho ∈ largeSet := Nat.sInf_mem hHasLarge
    rcases hRhoMem with ⟨hRhoLtHalf, hRhoGapGt⟩
    have hSmallBeforeRho : ∀ j < rho, A.corankGap j ≤ 2 * kHalf := by
      intro j hjLt
      by_contra hGt
      exact not_le_of_gt hjLt (Nat.sInf_le ⟨lt_trans hjLt hRhoLtHalf, not_le.mp hGt⟩)
    have hRhoPos : 1 ≤ rho := by
      by_contra hZero
      have hEqZ : rho = 0 := by omega
      rw [hEqZ] at hRhoGapGt
      have hGapZero : A.corankGap 0 ≤ 1 := by
        simpa using A.corankGap_le_choose_add_two hSync (by omega : 0 + 1 < n)
      dsimp [kHalf] at hRhoGapGt
      omega
    have hLambdaRhoNat : A.minCorankLength rho ≤ rho * n := by
      rw [A.minCorankLength_eq_add_sum_corankGap hSync (Nat.zero_le rho)
        (by dsimp [halfRank] at hRhoLtHalf; omega), A.minCorankLength_zero, zero_add]
      calc ∑ j ∈ Finset.Ico 0 rho, A.corankGap j
          ≤ ∑ _j ∈ Finset.Ico 0 rho, (2 * kHalf) :=
            Finset.sum_le_sum (fun j hj => hSmallBeforeRho j (Finset.mem_Ico.mp hj).2)
        _ = rho * (2 * kHalf) := by simp
        _ ≤ rho * n := Nat.mul_le_mul_left rho (by dsimp [kHalf]; omega)
    have hRhoLeN : rho ≤ n := by dsimp [halfRank] at hRhoLtHalf; omega
    refine ⟨rho, le_of_lt hRhoLtHalf,
      hLambdaRhoNat.trans (by simpa only [sq] using Nat.mul_le_mul_right n hRhoLeN), ?_⟩
    set xRat : ℚ := (rho : ℚ) / (n : ℚ)
    have hxNonneg : 0 ≤ xRat := by dsimp [xRat]; positivity
    have hxLeHalf : xRat ≤ 1 / 2 := by
      dsimp [xRat]
      rw [div_le_iff₀ hNPosRat]
      have hNat : 2 * rho ≤ n := by dsimp [halfRank] at hRhoLtHalf; omega
      have hCast : 2 * (rho : ℚ) ≤ (n : ℚ) := by exact_mod_cast hNat
      linarith
    rw [A.minCorankLength_eq_add_sum_corankGap hSync (le_of_lt hRhoLtHalf)
      (by dsimp [halfRank]; omega)]
    have hPointwiseShitov : ∀ r ∈ Finset.Ico rho halfRank,
        A.corankGap r ≤
          v.length + 2 * r +
            ∑ j ∈ Finset.Ico corank rho,
              (if A.corankGap j ≤ 2 * r then A.corankGap j else 0) := by
      intro r hr
      rcases Finset.mem_Ico.mp hr with ⟨_, hrLtH⟩
      have hTwoRLeTwoK : 2 * r ≤ 2 * kHalf := by
        dsimp [halfRank, kHalf] at hrLtH ⊢; omega
      have hHasTau : ∃ j : ℕ, j ≤ rho ∧ 2 * r < A.corankGap j :=
        ⟨rho, le_rfl, lt_of_le_of_lt hTwoRLeTwoK hRhoGapGt⟩
      let tauSet : Set ℕ := {j : ℕ | j ≤ rho ∧ 2 * r < A.corankGap j}
      set tau := sInf tauSet
      have hTauMem : tau ∈ tauSet := Nat.sInf_mem hHasTau
      rcases hTauMem with ⟨hTauLeRho, hTauGapGt⟩
      have hBeforeTau : ∀ j < tau, A.corankGap j ≤ 2 * r := by
        intro j hjLt
        by_contra hGt
        exact not_le_of_gt hjLt (Nat.sInf_le ⟨le_of_lt (lt_of_lt_of_le hjLt hTauLeRho),
          not_le.mp hGt⟩)
      have hShitovAtTau := A.corankGap_le_minCorankLength_add_two_mul hSync
        (by omega : 1 ≤ r) (by dsimp [halfRank] at hrLtH; omega)
        (by dsimp [halfRank] at hRhoLtHalf; omega : tau + 1 < n) hTauGapGt
      by_cases hTauLeC : tau ≤ corank
      · have hMonoTC := A.minCorankLength_mono hSync hTauLeC hCorankLtN
        omega
      · have hCLtTau : corank < tau := not_le.mp hTauLeC
        rw [A.minCorankLength_eq_add_sum_corankGap hSync (le_of_lt hCLtTau)
          (by dsimp [halfRank] at hRhoLtHalf; omega)] at hShitovAtTau
        have hSubSum :
            ∑ j ∈ Finset.Ico corank tau, A.corankGap j ≤
              ∑ j ∈ Finset.Ico corank rho,
                (if A.corankGap j ≤ 2 * r then A.corankGap j else 0) := by
          rw [← Finset.sum_Ico_consecutive _ (le_of_lt hCLtTau) hTauLeRho]
          refine (Finset.sum_le_sum (fun j hj => ?_)).trans (Nat.le_add_right _ _)
          have hBeforeJ := hBeforeTau j (Finset.mem_Ico.mp hj).2
          simp only [hBeforeJ, ↓reduceIte]
          exact le_rfl
        omega
    have hSumShitovNat :
        A.minCorankLength rho + ∑ r ∈ Finset.Ico rho halfRank, A.corankGap r ≤
          (halfRank - rho) * v.length + n ^ 2 +
            ∑ j ∈ Finset.Ico corank rho,
              ∑ r ∈ Finset.Ico rho halfRank,
                (if A.corankGap j ≤ 2 * r then A.corankGap j else 0) := by
      have hStep1 :
          ∑ r ∈ Finset.Ico rho halfRank, A.corankGap r ≤
            (halfRank - rho) * v.length +
              ∑ r ∈ Finset.Ico rho halfRank, (2 * r) +
              ∑ j ∈ Finset.Ico corank rho,
                ∑ r ∈ Finset.Ico rho halfRank,
                  (if A.corankGap j ≤ 2 * r then A.corankGap j else 0) := by
        calc ∑ r ∈ Finset.Ico rho halfRank, A.corankGap r
            ≤ ∑ r ∈ Finset.Ico rho halfRank,
                (v.length + 2 * r +
                  ∑ j ∈ Finset.Ico corank rho,
                    (if A.corankGap j ≤ 2 * r then A.corankGap j else 0)) :=
              Finset.sum_le_sum hPointwiseShitov
          _ = _ := by
              rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const,
                Nat.card_Ico, smul_eq_mul, Finset.sum_comm]
      have hTwoRSum : ∑ r ∈ Finset.Ico rho halfRank, (2 * r) ≤ (halfRank - rho) * n := by
        calc ∑ r ∈ Finset.Ico rho halfRank, (2 * r)
            ≤ ∑ _r ∈ Finset.Ico rho halfRank, n :=
              Finset.sum_le_sum (fun r hr => by
                have : r < halfRank := (Finset.mem_Ico.mp hr).2
                dsimp [halfRank] at this; omega)
          _ = (halfRank - rho) * n := by simp [Nat.card_Ico]
      have hCombNSq : rho * n + (halfRank - rho) * n ≤ n ^ 2 := by
        have hEqH : rho * n + (halfRank - rho) * n = halfRank * n := by
          rw [← Nat.add_mul, Nat.add_sub_of_le (le_of_lt hRhoLtHalf)]
        rw [hEqH]
        have hHLe : halfRank ≤ n := Nat.div_le_self n 2
        simpa only [sq] using Nat.mul_le_mul_right n hHLe
      omega
    have hInnerEach : ∀ j ∈ Finset.Ico corank rho,
        ((∑ r ∈ Finset.Ico rho halfRank,
          (if A.corankGap j ≤ 2 * r then A.corankGap j else 0) : ℕ) : ℚ) ≤
          2 * shitovWeight xRat * (n : ℚ) ^ 2 := by
      intro j _
      set mBucket := (A.corankGap j + 1) / 2
      by_cases hMLeH : mBucket ≤ halfRank
      · have hFilterLe :
            ∑ r ∈ Finset.Ico rho halfRank,
              (if A.corankGap j ≤ 2 * r then A.corankGap j else 0) ≤
            2 * (mBucket * (halfRank - max rho mBucket)) := by
          calc ∑ r ∈ Finset.Ico rho halfRank,
                (if A.corankGap j ≤ 2 * r then A.corankGap j else 0)
              ≤ ∑ _r ∈ Finset.Ico (max rho mBucket) halfRank, (2 * mBucket) := by
                  rw [← Finset.sum_Ico_consecutive
                    (f := fun r => if A.corankGap j ≤ 2 * r then A.corankGap j else 0)
                    (le_max_left rho mBucket) (max_le (le_of_lt hRhoLtHalf) hMLeH)]
                  have hZeroBefore :
                      ∑ r ∈ Finset.Ico rho (max rho mBucket),
                        (if A.corankGap j ≤ 2 * r then A.corankGap j else 0) = 0 := by
                    apply Finset.sum_eq_zero
                    intro r hr
                    have hRhoLeR : rho ≤ r := (Finset.mem_Ico.mp hr).1
                    have hrLtMax : r < max rho mBucket := (Finset.mem_Ico.mp hr).2
                    have hrLtM : r < mBucket := by
                      rcases le_total rho mBucket with hLe | hGe
                      · rwa [max_eq_right hLe] at hrLtMax
                      · rw [max_eq_left hGe] at hrLtMax; omega
                    have hNotLe : ¬ A.corankGap j ≤ 2 * r := by
                      dsimp [mBucket] at hrLtM; omega
                    simp only [hNotLe, ↓reduceIte]
                  rw [hZeroBefore, zero_add]
                  refine Finset.sum_le_sum (fun r _ => ?_)
                  by_cases hCond : A.corankGap j ≤ 2 * r
                  · simp only [hCond, ↓reduceIte]; dsimp [mBucket]; omega
                  · simp only [hCond, ↓reduceIte]; exact Nat.zero_le _
            _ = 2 * (mBucket * (halfRank - max rho mBucket)) := by
                simp [Nat.card_Ico]; ring
        have hCastInner :
            ((∑ r ∈ Finset.Ico rho halfRank,
              (if A.corankGap j ≤ 2 * r then A.corankGap j else 0) : ℕ) : ℚ) ≤
            2 * ((mBucket * (halfRank - max rho mBucket) : ℕ) : ℚ) := by
          exact_mod_cast hFilterLe
        have hWeight := shitov_inner_product_le_weight
          (show 2 * halfRank ≤ n by dsimp [halfRank]; omega)
          (le_of_lt hRhoLtHalf) hMLeH hNPos
        dsimp [xRat] at *
        linarith
      · have hGtH : halfRank < mBucket := not_le.mp hMLeH
        have hAllZero :
            ∑ r ∈ Finset.Ico rho halfRank,
              (if A.corankGap j ≤ 2 * r then A.corankGap j else 0) = 0 := by
          apply Finset.sum_eq_zero
          intro r hr
          have hrLtH : r < halfRank := (Finset.mem_Ico.mp hr).2
          have hNotLe : ¬ A.corankGap j ≤ 2 * r := by
            dsimp [mBucket] at hGtH; omega
          simp only [hNotLe, ↓reduceIte]
        rw [hAllZero, Nat.cast_zero]
        have hW := shitovWeight_nonneg hxNonneg hxLeHalf
        positivity
    have hDoubleRat :
        ((∑ j ∈ Finset.Ico corank rho,
          ∑ r ∈ Finset.Ico rho halfRank,
            (if A.corankGap j ≤ 2 * r then A.corankGap j else 0) : ℕ) : ℚ) ≤
        (2 * max (xRat - cRat) 0 * shitovWeight xRat) * (n : ℚ) ^ 3 := by
      have hCardLe : ((rho - corank : ℕ) : ℚ) ≤ max (xRat - cRat) 0 * (n : ℚ) := by
        by_cases hCLeR : corank ≤ rho
        · rw [Nat.cast_sub hCLeR]
          have hSub : (xRat - cRat) * (n : ℚ) = (rho : ℚ) - (corank : ℚ) := by
            dsimp [xRat, cRat]; field_simp [ne_of_gt hNPosRat]
          have hLeMax : xRat - cRat ≤ max (xRat - cRat) 0 := le_max_left _ _
          have hMul := mul_le_mul_of_nonneg_right hLeMax (le_of_lt hNPosRat)
          linarith
        · have hZero : rho - corank = 0 := by omega
          rw [hZero, Nat.cast_zero]
          have hM : 0 ≤ max (xRat - cRat) 0 := le_max_right _ _
          positivity
      rw [Nat.cast_sum]
      calc (∑ j ∈ Finset.Ico corank rho,
            ((∑ r ∈ Finset.Ico rho halfRank,
              (if A.corankGap j ≤ 2 * r then A.corankGap j else 0) : ℕ) : ℚ))
          ≤ ∑ _j ∈ Finset.Ico corank rho, (2 * shitovWeight xRat * (n : ℚ) ^ 2) :=
            Finset.sum_le_sum hInnerEach
        _ = ((rho - corank : ℕ) : ℚ) * (2 * shitovWeight xRat * (n : ℚ) ^ 2) := by
            rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
        _ ≤ (max (xRat - cRat) 0 * (n : ℚ)) * (2 * shitovWeight xRat * (n : ℚ) ^ 2) :=
            mul_le_mul_of_nonneg_right hCardLe
              (by have := shitovWeight_nonneg hxNonneg hxLeHalf; positivity)
        _ = (2 * max (xRat - cRat) 0 * shitovWeight xRat) * (n : ℚ) ^ 3 := by ring
    have hCastTotal :
        ((A.minCorankLength rho + ∑ r ∈ Finset.Ico rho halfRank, A.corankGap r : ℕ) : ℚ) ≤
          ((halfRank - rho : ℕ) : ℚ) * (v.length : ℚ) + (n : ℚ) ^ 2 +
            (2 * max (xRat - cRat) 0 * shitovWeight xRat) * (n : ℚ) ^ 3 := by
      have hC :
          ((A.minCorankLength rho + ∑ r ∈ Finset.Ico rho halfRank, A.corankGap r : ℕ) : ℚ) ≤
            (((halfRank - rho) * v.length : ℕ) : ℚ) + ((n ^ 2 : ℕ) : ℚ) +
              ((∑ j ∈ Finset.Ico corank rho,
                ∑ r ∈ Finset.Ico rho halfRank,
                  (if A.corankGap j ≤ 2 * r then A.corankGap j else 0) : ℕ) : ℚ) := by
        exact_mod_cast hSumShitovNat
      rw [Nat.cast_mul, Nat.cast_pow] at hC
      linarith
    have hCountHalf : ((halfRank - rho : ℕ) : ℚ) ≤ (n : ℚ) / 2 :=
      (by exact_mod_cast Nat.sub_le halfRank rho :
        ((halfRank - rho : ℕ) : ℚ) ≤ (halfRank : ℚ)).trans (nat_div_cast_le_rat n 2)
    have hVMul : ((halfRank - rho : ℕ) : ℚ) * (v.length : ℚ) ≤ ((n : ℚ) / 2) * (v.length : ℚ) :=
      mul_le_mul_of_nonneg_right hCountHalf (by positivity)
    linarith

/-- Strip truncation bound: for `0 ≤ lowRat ≤ uA ≤ uB ≤ highRat ≤ 4 / 5` and `0 ≤ capRat`,
the difference between the ideal saving `(highRat^3 - lowRat^3) / 6 - capRat * (highRat - lowRat)`
and the rounded saving `(uB^3 - uA^3) / 6 - capRat * (uB - uA)` is at most
`(8 / 25) * ((uA - lowRat) + (highRat - uB))`. -/
lemma strip_rounding_loss_le {lowRat uA uB highRat capRat : ℚ}
    (hZeroLe : 0 ≤ lowRat) (hLowLeA : lowRat ≤ uA) (hALeB : uA ≤ uB)
    (hBLeHigh : uB ≤ highRat) (hHighLe : highRat ≤ 4 / 5)
    (hCapNonneg : 0 ≤ capRat) :
    ((highRat ^ 3 - lowRat ^ 3) / 6 - capRat * (highRat - lowRat)) -
      ((uB ^ 3 - uA ^ 3) / 6 - capRat * (uB - uA)) ≤
      (8 / 25) * ((uA - lowRat) + (highRat - uB)) := by
  have hSplit :
      ((highRat ^ 3 - lowRat ^ 3) / 6 - capRat * (highRat - lowRat)) -
        ((uB ^ 3 - uA ^ 3) / 6 - capRat * (uB - uA)) =
      (uA - lowRat) * ((uA ^ 2 + uA * lowRat + lowRat ^ 2) / 6 - capRat) +
        (highRat - uB) * ((highRat ^ 2 + highRat * uB + uB ^ 2) / 6 - capRat) := by
    ring
  rw [hSplit]
  have hUALe : uA ≤ 4 / 5 := by linarith
  have hLowLe : lowRat ≤ 4 / 5 := by linarith
  have hUBLe : uB ≤ 4 / 5 := by linarith
  have hFirstFactor : (uA ^ 2 + uA * lowRat + lowRat ^ 2) / 6 - capRat ≤ 8 / 25 := by
    have hSqLeft : uA ^ 2 ≤ (4 / 5 : ℚ) ^ 2 := by nlinarith
    have hSqMid : uA * lowRat ≤ (4 / 5 : ℚ) ^ 2 := by nlinarith
    have hSqRight : lowRat ^ 2 ≤ (4 / 5 : ℚ) ^ 2 := by nlinarith
    linarith
  have hSecondFactor : (highRat ^ 2 + highRat * uB + uB ^ 2) / 6 - capRat ≤ 8 / 25 := by
    have hSqLeft : highRat ^ 2 ≤ (4 / 5 : ℚ) ^ 2 := by nlinarith
    have hSqMid : highRat * uB ≤ (4 / 5 : ℚ) ^ 2 := by nlinarith
    have hSqRight : uB ^ 2 ≤ (4 / 5 : ℚ) ^ 2 := by nlinarith
    linarith
  have hLeftMul :
      (uA - lowRat) * ((uA ^ 2 + uA * lowRat + lowRat ^ 2) / 6 - capRat) ≤
        (uA - lowRat) * (8 / 25) :=
    mul_le_mul_of_nonneg_left hFirstFactor (by linarith)
  have hRightMul :
      (highRat - uB) * ((highRat ^ 2 + highRat * uB + uB ^ 2) / 6 - capRat) ≤
        (highRat - uB) * (8 / 25) :=
    mul_le_mul_of_nonneg_left hSecondFactor (by linarith)
  linarith

/-- Upper-half suffix bound for `resetThreshold_le_wordCap_saving` when `corank ≤ 505 n / 1000`. -/
lemma Automaton.wordCap_upper_suffix_le {Q α : Type*}
    [Fintype Q] [DecidableEq Q] [Nonempty Q]
    (A : Automaton Q α) (hSC : A.IsStronglyConnected) (hSync : A.IsSynchronizing)
    (v : List α) {jSteps mSteps epsDen : ℕ}
    (hJPos : 1 ≤ jSteps) (hMPos : 1 ≤ mSteps)
    (hEpsLow : 5000 ≤ epsDen) (hEpsHigh : 10 * epsDen ≤ Fintype.card Q)
    (hCorankEps : 100 * Fintype.card Q ≤
      epsDen * (Fintype.card Q - (A.image Finset.univ v).card))
    (hCorankLeNearHalf : Fintype.card Q - (A.image Finset.univ v).card ≤
      (505 * Fintype.card Q) / 1000)
    (hStable : A.maxCorankAtLength (2 * v.length + (Fintype.card Q - 1)) -
      (Fintype.card Q - (A.image Finset.univ v).card) ≤ Fintype.card Q / jSteps) :
    let n := Fintype.card Q
    let corank := n - (A.image Finset.univ v).card
    let cRat : ℚ := (corank : ℚ) / (n : ℚ)
    let startIdx := max (n / 2) corank
    let capRat : ℚ := min (cRat ^ 2) (cRat / 2)
    let lowRat : ℚ := max (1 / 2 : ℚ) ((17 / 12 : ℚ) * cRat)
    let highRat : ℚ := (1 + cRat) / 2
    let omegaCost := (mSteps + 1) * (v.length + (n - 1)) + 1
    let theta : ℚ := (1 / (jSteps : ℚ) + 1 / (mSteps : ℚ)) * ((epsDen : ℚ) / 2)
    (∑ r ∈ Finset.Ico startIdx (n - 1), (A.corankGap r : ℚ)) ≤
      ((n : ℚ) ^ 3 - (startIdx : ℚ) ^ 3) / 6 -
        (((highRat ^ 3 - lowRat ^ 3) / 6 - capRat * (highRat - lowRat)) * (n : ℚ) ^ 3) +
        (8 / (25 * (epsDen : ℚ)) + theta / 2) * (n : ℚ) ^ 3 +
        ((n : ℚ) / 2) * (omegaCost : ℚ) + 2 * (n : ℚ) ^ 2 := by
  dsimp only
  set n := Fintype.card Q
  set corank := n - (A.image Finset.univ v).card
  set cRat : ℚ := (corank : ℚ) / (n : ℚ)
  set halfRank := n / 2
  set startIdx := max halfRank corank
  set capRat : ℚ := min (cRat ^ 2) (cRat / 2)
  set lowRat : ℚ := max (1 / 2 : ℚ) ((17 / 12 : ℚ) * cRat)
  set highRat : ℚ := (1 + cRat) / 2
  set omegaCost := (mSteps + 1) * (v.length + (n - 1)) + 1
  set theta : ℚ := (1 / (jSteps : ℚ) + 1 / (mSteps : ℚ)) * ((epsDen : ℚ) / 2)
  have _ := hJPos
  have hNGe : 50000 ≤ n := by omega
  have hNPosRat : (0 : ℚ) < (n : ℚ) := by positivity
  have hEpsPosRat : (0 : ℚ) < (epsDen : ℚ) := by positivity
  have hThetaNonneg : 0 ≤ theta := by dsimp [theta]; positivity
  have hCorankMulThousand : 1000 * corank ≤ 505 * n := by
    calc 1000 * corank ≤ 1000 * ((505 * n) / 1000) := Nat.mul_le_mul_left 1000 hCorankLeNearHalf
      _ ≤ 505 * n := Nat.mul_div_le (505 * n) 1000
  have hCRatLeNearHalf : cRat ≤ 505 / 1000 := by
    dsimp [cRat]
    rw [div_le_iff₀ hNPosRat]
    have hCast : (1000 : ℚ) * (corank : ℚ) ≤ 505 * (n : ℚ) := by exact_mod_cast hCorankMulThousand
    linarith
  set idxA := max ((n + 1) / 2) ((17 * corank + 11) / 12)
  set idxB := (n + corank) / 2 - (n / epsDen + 1)
  have hDivEpsUpper : 5000 * (n / epsDen) ≤ n := by
    calc 5000 * (n / epsDen) ≤ epsDen * (n / epsDen) :=
          Nat.mul_le_mul_right (n / epsDen) hEpsLow
      _ ≤ n := Nat.mul_div_le n epsDen
  have hDivEpsCorank : 100 * (n / epsDen) ≤ corank := by
    have hMul := Nat.mul_div_le n epsDen
    have hLeft : 100 * (epsDen * (n / epsDen)) ≤ 100 * n := Nat.mul_le_mul_left 100 hMul
    have hRight : 100 * (epsDen * (n / epsDen)) = epsDen * (100 * (n / epsDen)) := by ring
    rw [hRight] at hLeft
    exact Nat.le_of_mul_le_mul_left (hLeft.trans hCorankEps) (by omega : 0 < epsDen)
  have hDivEpsGeTen : 10 ≤ n / epsDen :=
    (Nat.le_div_iff_mul_le (by omega : 0 < epsDen)).mpr (by omega)
  have hStartLeA : startIdx ≤ idxA := by
    dsimp [startIdx, idxA, halfRank]
    exact max_le_max (Nat.div_le_div_right (Nat.le_succ n)) (by omega)
  have hALeB : idxA ≤ idxB := by
    dsimp [idxA, idxB]
    exact max_le (by omega) (by omega)
  have hBLeTop : idxB ≤ n - 1 := by
    dsimp [idxB]
    omega
  have hEtaLe :
      (((A.maxCorankAtLength (2 * v.length + (n - 1)) - corank) + n / mSteps : ℕ) : ℚ) ≤
        (1 / (jSteps : ℚ) + 1 / (mSteps : ℚ)) * (n : ℚ) := by
    have hNatLe :
        (A.maxCorankAtLength (2 * v.length + (n - 1)) - corank) + n / mSteps ≤
          n / jSteps + n / mSteps :=
      Nat.add_le_add_right hStable _
    have hCast :
        (((A.maxCorankAtLength (2 * v.length + (n - 1)) - corank) + n / mSteps : ℕ) : ℚ) ≤
          ((n / jSteps : ℕ) : ℚ) + ((n / mSteps : ℕ) : ℚ) := by
      exact_mod_cast hNatLe
    have hDivJ := nat_div_cast_le_rat n jSteps
    have hDivM := nat_div_cast_le_rat n mSteps
    have hRearr : (n : ℚ) / (jSteps : ℚ) + (n : ℚ) / (mSteps : ℚ) =
        (1 / (jSteps : ℚ) + 1 / (mSteps : ℚ)) * (n : ℚ) := by ring
    linarith
  have hCapPointwise :
      ∀ r ∈ Finset.Ico idxA idxB,
        (A.corankGap r : ℚ) ≤ (capRat + theta) * (n : ℚ) ^ 2 + (omegaCost : ℚ) := by
    intro r hr
    have hrLtB : r < idxB := (Finset.mem_Ico.mp hr).2
    have hrLtPred : r + 1 < n := by omega
    have hMarginNat : 2 * (n / epsDen + 1) ≤ 2 * (n - r) - (n - corank) := by
      dsimp [idxB] at hrLtB
      omega
    have hDenPosNat : n - corank < 2 * (n - r) := by omega
    have hRawCap := A.corankGap_le_singularityFree_cap_rat hSC hSync v hrLtPred hMPos hDenPosNat
    dsimp only at hRawCap
    have hMinTermEq :
        min ((corank : ℚ) ^ 2) (((n : ℚ) * (corank : ℚ)) / 2) = capRat * (n : ℚ) ^ 2 := by
      dsimp [capRat, cRat]
      have hLeft : (corank : ℚ) ^ 2 = ((corank : ℚ) / (n : ℚ)) ^ 2 * (n : ℚ) ^ 2 := by
        field_simp [ne_of_gt hNPosRat]
      have hRight : ((n : ℚ) * (corank : ℚ)) / 2 =
          (((corank : ℚ) / (n : ℚ)) / 2) * (n : ℚ) ^ 2 := by
        field_simp [ne_of_gt hNPosRat]
      rw [hLeft, hRight, ← min_mul_of_nonneg _ _ (sq_nonneg (n : ℚ))]
    have hPreFactorLe : (n : ℚ) / 2 + min (corank : ℚ) ((n : ℚ) / 2) ≤ (n : ℚ) := by
      have : min (corank : ℚ) ((n : ℚ) / 2) ≤ (n : ℚ) / 2 := min_le_right _ _
      linarith
    have hDenRatGe : (2 * (n : ℚ)) / (epsDen : ℚ) ≤ ((2 * (n - r) - (n - corank) : ℕ) : ℚ) := by
      have hSubGt := sub_one_le_nat_div_cast_rat n epsDen (by omega)
      have hMarginCast : 2 * (((n / epsDen : ℕ) : ℚ) + 1) ≤
          ((2 * (n - r) - (n - corank) : ℕ) : ℚ) := by
        exact_mod_cast hMarginNat
      have hIdent : 2 * ((n : ℚ) / (epsDen : ℚ)) = (2 * (n : ℚ)) / (epsDen : ℚ) := by ring
      linarith
    have hRemLeN : ((n - r : ℕ) : ℚ) ≤ (n : ℚ) := by
      exact_mod_cast Nat.sub_le n r
    have hFracLe :
        ((n : ℚ) / 2 + min (corank : ℚ) ((n : ℚ) / 2)) *
          ((((n - r : ℕ) : ℚ) *
            (((A.maxCorankAtLength (2 * v.length + (n - 1)) - corank) + n / mSteps : ℕ) : ℚ)) /
            ((2 * (n - r) - (n - corank) : ℕ) : ℚ)) ≤
          theta * (n : ℚ) ^ 2 := by
      have hDenTwoPos : (0 : ℚ) < (2 * (n : ℚ)) / (epsDen : ℚ) := by positivity
      have hDenActPos : (0 : ℚ) < ((2 * (n - r) - (n - corank) : ℕ) : ℚ) :=
        lt_of_lt_of_le hDenTwoPos hDenRatGe
      have hNumLe := mul_le_mul hRemLeN hEtaLe (by positivity) (by positivity)
      have hQuoLe :
          ((((n - r : ℕ) : ℚ) *
            (((A.maxCorankAtLength (2 * v.length + (n - 1)) - corank) + n / mSteps : ℕ) : ℚ)) /
            ((2 * (n - r) - (n - corank) : ℕ) : ℚ)) ≤
          ((n : ℚ) * ((1 / (jSteps : ℚ) + 1 / (mSteps : ℚ)) * (n : ℚ))) /
            ((2 * (n : ℚ)) / (epsDen : ℚ)) :=
        (div_le_div_of_nonneg_right hNumLe (le_of_lt hDenActPos)).trans
          (div_le_div_of_nonneg_left (by positivity) hDenTwoPos hDenRatGe)
      have hSimpTheta :
          (n : ℚ) * (((n : ℚ) * ((1 / (jSteps : ℚ) + 1 / (mSteps : ℚ)) * (n : ℚ))) /
            ((2 * (n : ℚ)) / (epsDen : ℚ))) = theta * (n : ℚ) ^ 2 := by
        dsimp [theta]
        field_simp [ne_of_gt hNPosRat, ne_of_gt hEpsPosRat]
      exact (mul_le_mul hPreFactorLe hQuoLe (by positivity) (by positivity)).trans
        (le_of_eq hSimpTheta)
    rw [hMinTermEq] at hRawCap
    linarith
  have hSuffixRaw :
      (∑ r ∈ Finset.Ico startIdx (n - 1), (A.corankGap r : ℚ)) ≤
        ((n : ℚ) ^ 3 - (startIdx : ℚ) ^ 3) / 6 -
          (((idxB : ℚ) ^ 3 - (idxA : ℚ) ^ 3) / 6 -
            ((idxB : ℚ) - (idxA : ℚ)) * ((capRat + theta) * (n : ℚ) ^ 2 + (omegaCost : ℚ))) +
          (n : ℚ) ^ 2 :=
    A.sum_corankGap_with_subinterval_cap hSync hStartLeA hALeB hBLeTop hCapPointwise
  set uA : ℚ := (idxA : ℚ) / (n : ℚ)
  set uB : ℚ := (idxB : ℚ) / (n : ℚ)
  have hLowLeUA : lowRat ≤ uA := by
    dsimp [lowRat, uA, idxA, cRat]
    rw [le_div_iff₀ hNPosRat,
      max_mul_of_nonneg (1 / 2 : ℚ) ((17 / 12 : ℚ) * ((corank : ℚ) / (n : ℚ))) (le_of_lt hNPosRat)]
    refine max_le ?_ ?_
    · have hNat : n ≤ 2 * max ((n + 1) / 2) ((17 * corank + 11) / 12) := by
        have : n ≤ 2 * ((n + 1) / 2) := by omega
        exact this.trans (Nat.mul_le_mul_left 2 (le_max_left _ _))
      have hCast : (n : ℚ) ≤ 2 * (((max ((n + 1) / 2) ((17 * corank + 11) / 12) : ℕ)) : ℚ) := by
        exact_mod_cast hNat
      linarith
    · have hNat : 17 * corank ≤ 12 * max ((n + 1) / 2) ((17 * corank + 11) / 12) := by
        have : 17 * corank ≤ 12 * ((17 * corank + 11) / 12) := by omega
        exact this.trans (Nat.mul_le_mul_left 12 (le_max_right _ _))
      have hCast : (17 : ℚ) * (corank : ℚ) ≤
          12 * (((max ((n + 1) / 2) ((17 * corank + 11) / 12) : ℕ)) : ℚ) := by
        exact_mod_cast hNat
      have hDivN : ((17 / 12 : ℚ) * ((corank : ℚ) / (n : ℚ))) * (n : ℚ) =
          (17 / 12 : ℚ) * (corank : ℚ) := by
        field_simp [ne_of_gt hNPosRat]
      linarith
  have hUALeLowAdd : uA - lowRat ≤ 1 / (n : ℚ) := by
    have hMulGoal : (uA - lowRat) * (n : ℚ) ≤ 1 := by
      have hUAExp : uA * (n : ℚ) = (idxA : ℚ) := by
        dsimp [uA]; field_simp [ne_of_gt hNPosRat]
      have hLowExp : lowRat * (n : ℚ) = max ((n : ℚ) / 2) ((17 / 12 : ℚ) * (corank : ℚ)) := by
        dsimp [lowRat, cRat]
        rw [max_mul_of_nonneg (1 / 2 : ℚ) ((17 / 12 : ℚ) * ((corank : ℚ) / (n : ℚ)))
          (le_of_lt hNPosRat)]
        have hHalfTerm : (1 / 2 : ℚ) * (n : ℚ) = (n : ℚ) / 2 := by ring
        have hSlopeTerm : ((17 / 12 : ℚ) * ((corank : ℚ) / (n : ℚ))) * (n : ℚ) =
            (17 / 12 : ℚ) * (corank : ℚ) := by field_simp [ne_of_gt hNPosRat]
        rw [hHalfTerm, hSlopeTerm]
      have hIdxALe : (idxA : ℚ) ≤ max ((n : ℚ) / 2) ((17 / 12 : ℚ) * (corank : ℚ)) + 1 := by
        dsimp [idxA]
        rw [Nat.cast_max]
        have hL : (((n + 1) / 2 : ℕ) : ℚ) ≤ (n : ℚ) / 2 + 1 := by
          have hD := nat_div_cast_le_rat (n + 1) 2
          push_cast at hD
          linarith
        have hR : (((17 * corank + 11) / 12 : ℕ) : ℚ) ≤ (17 / 12 : ℚ) * (corank : ℚ) + 1 := by
          have hD := nat_div_cast_le_rat (17 * corank + 11) 12
          push_cast at hD
          linarith
        have hMaxL := le_max_left ((n : ℚ) / 2) ((17 / 12 : ℚ) * (corank : ℚ))
        have hMaxR := le_max_right ((n : ℚ) / 2) ((17 / 12 : ℚ) * (corank : ℚ))
        exact max_le (by linarith) (by linarith)
      linarith
    rwa [le_div_iff₀ hNPosRat]
  have hUALeUB : uA ≤ uB := by
    dsimp [uA, uB]
    exact div_le_div_of_nonneg_right (by exact_mod_cast hALeB) (le_of_lt hNPosRat)
  have hUBLeHigh : uB ≤ highRat := by
    dsimp [uB, highRat, idxB, cRat]
    rw [div_le_iff₀ hNPosRat]
    have hNat : idxB ≤ (n + corank) / 2 := Nat.sub_le _ _
    have hCast : (idxB : ℚ) ≤ (((n + corank) / 2 : ℕ) : ℚ) := by exact_mod_cast hNat
    have hDiv := nat_div_cast_le_rat (n + corank) 2
    push_cast at hDiv
    have hId : ((1 + (corank : ℚ) / (n : ℚ)) / 2) * (n : ℚ) = ((n : ℚ) + (corank : ℚ)) / 2 := by
      field_simp [ne_of_gt hNPosRat]
    linarith
  have hHighSubUB : highRat - uB ≤ 1 / (epsDen : ℚ) + 2 / (n : ℚ) := by
    have hSubAllowed : n / epsDen + 1 ≤ (n + corank) / 2 := by omega
    have hIdxBCast : (idxB : ℚ) = (((n + corank) / 2 : ℕ) : ℚ) - (((n / epsDen : ℕ) : ℚ) + 1) := by
      dsimp [idxB]
      rw [Nat.cast_sub hSubAllowed]
      push_cast
      ring
    have hLowerHalf := sub_one_le_nat_div_cast_rat (n + corank) 2 (by decide)
    push_cast at hLowerHalf
    have hUpperEps := nat_div_cast_le_rat n epsDen
    have hMulDiff :
        (highRat - uB) * (n : ℚ) = ((n : ℚ) + (corank : ℚ)) / 2 - (idxB : ℚ) := by
      dsimp [highRat, uB, cRat]
      field_simp [ne_of_gt hNPosRat]
    have hMulRhs :
        (1 / (epsDen : ℚ) + 2 / (n : ℚ)) * (n : ℚ) = (n : ℚ) / (epsDen : ℚ) + 2 := by
      field_simp [ne_of_gt hNPosRat, ne_of_gt hEpsPosRat]
    have hProdLe : (highRat - uB) * (n : ℚ) ≤ (1 / (epsDen : ℚ) + 2 / (n : ℚ)) * (n : ℚ) := by
      linarith
    exact le_of_mul_le_mul_right hProdLe hNPosRat
  have hCapNonneg : 0 ≤ capRat := by dsimp [capRat]; positivity
  have hHighLeFourFifths : highRat ≤ 4 / 5 := by dsimp [highRat]; linarith
  have hLowNonneg : 0 ≤ lowRat := by dsimp [lowRat]; positivity
  have hStripLoss := strip_rounding_loss_le hLowNonneg hLowLeUA hUALeUB hUBLeHigh
    hHighLeFourFifths hCapNonneg
  have hIdxDiffLeHalfN : ((idxB : ℚ) - (idxA : ℚ)) ≤ (n : ℚ) / 2 := by
    have hNat : idxB - idxA ≤ n / 2 := by
      have hAGe : (n + 1) / 2 ≤ idxA := le_max_left _ _
      omega
    rw [← Nat.cast_sub hALeB]
    have hCast : ((idxB - idxA : ℕ) : ℚ) ≤ ((n / 2 : ℕ) : ℚ) := by exact_mod_cast hNat
    exact hCast.trans (nat_div_cast_le_rat n 2)
  have hScaleBracket :
      ((idxB : ℚ) ^ 3 - (idxA : ℚ) ^ 3) / 6 -
        ((idxB : ℚ) - (idxA : ℚ)) * ((capRat + theta) * (n : ℚ) ^ 2 + (omegaCost : ℚ)) =
      ((uB ^ 3 - uA ^ 3) / 6 - capRat * (uB - uA)) * (n : ℚ) ^ 3 -
        ((idxB : ℚ) - (idxA : ℚ)) * theta * (n : ℚ) ^ 2 -
        ((idxB : ℚ) - (idxA : ℚ)) * (omegaCost : ℚ) := by
    dsimp [uA, uB]
    field_simp [ne_of_gt hNPosRat]
    ring
  have hThetaHalf : ((idxB : ℚ) - (idxA : ℚ)) * theta * (n : ℚ) ^ 2 ≤
      (theta / 2) * (n : ℚ) ^ 3 := by
    have hThetaNSq : 0 ≤ theta * (n : ℚ) ^ 2 := by positivity
    have hMul := mul_le_mul_of_nonneg_right hIdxDiffLeHalfN hThetaNSq
    linarith
  have hOmegaHalf : ((idxB : ℚ) - (idxA : ℚ)) * (omegaCost : ℚ) ≤
      ((n : ℚ) / 2) * (omegaCost : ℚ) :=
    mul_le_mul_of_nonneg_right hIdxDiffLeHalfN (by positivity)
  have hLossScaled :
      (((highRat ^ 3 - lowRat ^ 3) / 6 - capRat * (highRat - lowRat)) -
        ((uB ^ 3 - uA ^ 3) / 6 - capRat * (uB - uA))) * (n : ℚ) ^ 3 ≤
      (8 / (25 * (epsDen : ℚ))) * (n : ℚ) ^ 3 + (n : ℚ) ^ 2 := by
    have hComb : (uA - lowRat) + (highRat - uB) ≤ 1 / (epsDen : ℚ) + 3 / (n : ℚ) := by
      calc (uA - lowRat) + (highRat - uB)
          ≤ 1 / (n : ℚ) + (1 / (epsDen : ℚ) + 2 / (n : ℚ)) := add_le_add hUALeLowAdd hHighSubUB
        _ = 1 / (epsDen : ℚ) + 3 / (n : ℚ) := by ring
    have hMul := mul_le_mul_of_nonneg_left hComb (by norm_num : (0 : ℚ) ≤ 8 / 25)
    have hSumErr : (8 / 25 : ℚ) * ((uA - lowRat) + (highRat - uB)) ≤
        8 / (25 * (epsDen : ℚ)) + 24 / (25 * (n : ℚ)) := by
      have hR : (8 / 25 : ℚ) * (1 / (epsDen : ℚ) + 3 / (n : ℚ)) =
          8 / (25 * (epsDen : ℚ)) + 24 / (25 * (n : ℚ)) := by ring
      linarith
    have hMulNCube := mul_le_mul_of_nonneg_right (hStripLoss.trans hSumErr)
      (by positivity : (0 : ℚ) ≤ (n : ℚ) ^ 3)
    have hExpandR :
        (8 / (25 * (epsDen : ℚ)) + 24 / (25 * (n : ℚ))) * (n : ℚ) ^ 3 =
          (8 / (25 * (epsDen : ℚ))) * (n : ℚ) ^ 3 + (24 / 25 : ℚ) * (n : ℚ) ^ 2 := by
      field_simp [ne_of_gt hNPosRat]
    have hNSqNonneg : (0 : ℚ) ≤ (n : ℚ) ^ 2 := sq_nonneg _
    linarith
  linarith

/-- Sub-half prefix payment lemma: when `corank ≤ n / 2`, there exists `x ∈ [0, 1 / 2]` such that
`λ(⌊n / 2⌋)` is bounded by `prefixPay (corank / n) x * n^3` plus small error terms. -/
lemma Automaton.wordCap_subHalf_prefix_exists {Q α : Type*}
    [Fintype Q] [DecidableEq Q] [Nonempty Q]
    (A : Automaton Q α) (hSC : A.IsStronglyConnected) (hSync : A.IsSynchronizing)
    (v : List α) {jSteps mSteps epsDen : ℕ}
    (hJPos : 1 ≤ jSteps) (hMPos : 1 ≤ mSteps)
    (hEpsLow : 5000 ≤ epsDen) (hEpsHigh : 10 * epsDen ≤ Fintype.card Q)
    (hCorankEps : 100 * Fintype.card Q ≤
      epsDen * (Fintype.card Q - (A.image Finset.univ v).card))
    (hCorankLeHalf : Fintype.card Q - (A.image Finset.univ v).card ≤ Fintype.card Q / 2)
    (hStable : A.maxCorankAtLength (2 * v.length + (Fintype.card Q - 1)) -
      (Fintype.card Q - (A.image Finset.univ v).card) ≤ Fintype.card Q / jSteps) :
    let n := Fintype.card Q
    let corank := n - (A.image Finset.univ v).card
    let cRat : ℚ := (corank : ℚ) / (n : ℚ)
    let omegaCost := (mSteps + 1) * (v.length + (n - 1)) + 1
    let theta : ℚ := (1 / (jSteps : ℚ) + 1 / (mSteps : ℚ)) * ((epsDen : ℚ) / 2)
    ∃ x : ℚ, 0 ≤ x ∧ x ≤ 1 / 2 ∧
      (A.minCorankLength (n / 2) : ℚ) ≤
        prefixPay cRat x * (n : ℚ) ^ 3 +
          (theta / 2) * (n : ℚ) ^ 3 +
          ((n : ℚ) / 2 + 1) * (omegaCost : ℚ) + 3 * (n : ℚ) ^ 2 := by
  dsimp only
  set n := Fintype.card Q
  set corank := n - (A.image Finset.univ v).card
  set cRat : ℚ := (corank : ℚ) / (n : ℚ)
  set halfRank := n / 2
  set omegaCost := (mSteps + 1) * (v.length + (n - 1)) + 1
  set theta : ℚ := (1 / (jSteps : ℚ) + 1 / (mSteps : ℚ)) * ((epsDen : ℚ) / 2)
  have _ := hJPos
  have hNGe : 50000 ≤ n := by omega
  have hNPos : 1 ≤ n := by omega
  have hNPosRat : (0 : ℚ) < (n : ℚ) := by positivity
  have hEpsPosRat : (0 : ℚ) < (epsDen : ℚ) := by positivity
  have hCorankLtN : corank < n := by dsimp [halfRank] at hCorankLeHalf; omega
  have hMinCorankLeOmega : A.minCorankLength corank ≤ omegaCost := by
    have hImgLe : (A.image Finset.univ v).card ≤ n := by simpa using A.card_image_le Finset.univ v
    have hCardAdd : (A.image Finset.univ v).card + corank ≤ n := by omega
    have hLeV := A.minCorankLength_le_of_card_add_le hCardAdd
    have hVLeProd : v.length + (n - 1) ≤ (mSteps + 1) * (v.length + (n - 1)) := by
      simpa using Nat.mul_le_mul_right (v.length + (n - 1)) (by omega : 1 ≤ mSteps + 1)
    dsimp [omegaCost]
    omega
  have hEtaLe :
      (((A.maxCorankAtLength (2 * v.length + (n - 1)) - corank) + n / mSteps : ℕ) : ℚ) ≤
        (1 / (jSteps : ℚ) + 1 / (mSteps : ℚ)) * (n : ℚ) := by
    have hNatLe := Nat.add_le_add_right hStable (n / mSteps)
    have hCast :
        (((A.maxCorankAtLength (2 * v.length + (n - 1)) - corank) + n / mSteps : ℕ) : ℚ) ≤
          ((n / jSteps : ℕ) : ℚ) + ((n / mSteps : ℕ) : ℚ) := by
      exact_mod_cast hNatLe
    have hDivJ := nat_div_cast_le_rat n jSteps
    have hDivM := nat_div_cast_le_rat n mSteps
    have hRearr : (n : ℚ) / (jSteps : ℚ) + (n : ℚ) / (mSteps : ℚ) =
        (1 / (jSteps : ℚ) + 1 / (mSteps : ℚ)) * (n : ℚ) := by ring
    linarith
  set kHalf := (n - 2) / 2
  by_cases hAllSmall : ∀ j < halfRank, A.corankGap j ≤ 2 * kHalf
  · refine ⟨1 / 2, by norm_num, le_rfl, ?_⟩
    have hPayZero : prefixPay cRat (1 / 2) = 0 := by
      unfold prefixPay
      refine le_antisymm ?_ ?_
      · exact (min_le_left _ _).trans (by ring_nf; exact le_rfl)
      · refine le_min (by ring_nf; exact le_rfl) ?_
        have hW := shitovWeight_nonneg (by norm_num : (0 : ℚ) ≤ 1 / 2) le_rfl
        have hM : 0 ≤ max (1 / 2 - cRat) 0 := le_max_right _ _
        positivity
    rw [A.minCorankLength_eq_add_sum_corankGap hSync (Nat.zero_le halfRank)
      (by dsimp [halfRank]; omega), A.minCorankLength_zero, zero_add]
    have hSumNat : ∑ j ∈ Finset.Ico 0 halfRank, A.corankGap j ≤ halfRank * (2 * kHalf) := by
      calc ∑ j ∈ Finset.Ico 0 halfRank, A.corankGap j
          ≤ ∑ _j ∈ Finset.Ico 0 halfRank, (2 * kHalf) :=
            Finset.sum_le_sum (fun j hj => hAllSmall j (Finset.mem_Ico.mp hj).2)
        _ = halfRank * (2 * kHalf) := by simp
    have hProdLeNSq : halfRank * (2 * kHalf) ≤ n ^ 2 := by
      have hHLe : halfRank ≤ n := Nat.div_le_self n 2
      have hTwoKLe : 2 * kHalf ≤ n := by dsimp [kHalf]; omega
      simpa only [sq] using Nat.mul_le_mul hHLe hTwoKLe
    have hCast : ((∑ j ∈ Finset.Ico 0 halfRank, A.corankGap j : ℕ) : ℚ) ≤ (n : ℚ) ^ 2 := by
      exact_mod_cast (hSumNat.trans hProdLeNSq)
    push_cast at hCast ⊢
    rw [hPayZero, zero_mul]
    have hThetaNonneg : 0 ≤ theta := by dsimp [theta]; positivity
    have hPosExtra : (0 : ℚ) ≤ (theta / 2) * (n : ℚ) ^ 3 +
        ((n : ℚ) / 2 + 1) * (omegaCost : ℚ) + 2 * (n : ℚ) ^ 2 := by positivity
    linarith
  · have hHasLarge : ∃ j : ℕ, j < halfRank ∧ 2 * kHalf < A.corankGap j := by
      by_contra hNo
      exact hAllSmall (fun j hj => not_lt.mp (fun hGt => hNo ⟨j, hj, hGt⟩))
    let largeSet : Set ℕ := {j : ℕ | j < halfRank ∧ 2 * kHalf < A.corankGap j}
    set rho := sInf largeSet
    have hRhoMem : rho ∈ largeSet := Nat.sInf_mem hHasLarge
    rcases hRhoMem with ⟨hRhoLtHalf, hRhoGapGt⟩
    have hSmallBeforeRho : ∀ j < rho, A.corankGap j ≤ 2 * kHalf := by
      intro j hjLt
      by_contra hGt
      have hIn : j ∈ largeSet := ⟨lt_trans hjLt hRhoLtHalf, not_le.mp hGt⟩
      exact not_le_of_gt hjLt (Nat.sInf_le hIn)
    have hRhoPos : 1 ≤ rho := by
      by_contra hZero
      have hEqZ : rho = 0 := by omega
      rw [hEqZ] at hRhoGapGt
      have hGapZero : A.corankGap 0 ≤ 1 := by
        simpa using A.corankGap_le_choose_add_two hSync (by omega : 0 + 1 < n)
      dsimp [kHalf] at hRhoGapGt
      omega
    have hLambdaRhoLeNSq : (A.minCorankLength rho : ℚ) ≤ (n : ℚ) ^ 2 := by
      rw [A.minCorankLength_eq_add_sum_corankGap hSync (Nat.zero_le rho)
        (by dsimp [halfRank] at hRhoLtHalf; omega), A.minCorankLength_zero, zero_add]
      have hSumNat : ∑ j ∈ Finset.Ico 0 rho, A.corankGap j ≤ rho * (2 * kHalf) := by
        calc ∑ j ∈ Finset.Ico 0 rho, A.corankGap j
            ≤ ∑ _j ∈ Finset.Ico 0 rho, (2 * kHalf) :=
              Finset.sum_le_sum (fun j hj => hSmallBeforeRho j (Finset.mem_Ico.mp hj).2)
          _ = rho * (2 * kHalf) := by simp
      have hProd : rho * (2 * kHalf) ≤ n ^ 2 := by
        have hRLe : rho ≤ n := by dsimp [halfRank] at hRhoLtHalf; omega
        have hTwoK : 2 * kHalf ≤ n := by dsimp [kHalf]; omega
        simpa only [sq] using Nat.mul_le_mul hRLe hTwoK
      exact_mod_cast (hSumNat.trans hProd)
    set xRat : ℚ := (rho : ℚ) / (n : ℚ)
    have hxNonneg : 0 ≤ xRat := by dsimp [xRat]; positivity
    have hxLeHalf : xRat ≤ 1 / 2 := by
      dsimp [xRat]
      rw [div_le_iff₀ hNPosRat]
      have hNat : 2 * rho ≤ n := by dsimp [halfRank] at hRhoLtHalf; omega
      have hCast : 2 * (rho : ℚ) ≤ (n : ℚ) := by exact_mod_cast hNat
      linarith
    refine ⟨xRat, hxNonneg, hxLeHalf, ?_⟩
    have hDirectBound :
        (A.minCorankLength halfRank : ℚ) ≤
          (cRat ^ 2 * (1 / 2 - xRat)) * (n : ℚ) ^ 3 +
            (theta / 2) * (n : ℚ) ^ 3 +
            ((n : ℚ) / 2 + 1) * (omegaCost : ℚ) + 3 * (n : ℚ) ^ 2 := by
      have hDirectEach : ∀ r ∈ Finset.Ico rho halfRank,
          (A.corankGap r : ℚ) ≤ (cRat ^ 2 + theta) * (n : ℚ) ^ 2 + (omegaCost : ℚ) := by
        intro r hr
        have hrLtH : r < halfRank := (Finset.mem_Ico.mp hr).2
        have hDenMargin : 2 * n ≤ epsDen * (2 * (n - r) - (n - corank)) := by
          have hCLe : corank ≤ 2 * (n - r) - (n - corank) := by
            dsimp [halfRank] at hrLtH; omega
          exact (by omega : 2 * n ≤ 100 * n).trans
            (hCorankEps.trans (Nat.mul_le_mul_left epsDen hCLe))
        have hDenPosNat : n - corank < 2 * (n - r) := by
          have : 0 < epsDen * (2 * (n - r) - (n - corank)) := by omega
          have : 0 < 2 * (n - r) - (n - corank) := Nat.pos_of_mul_pos_left this
          omega
        have hRaw := A.corankGap_le_singularityFree_cap_rat hSC hSync v
          (by dsimp [halfRank] at hrLtH; omega) hMPos hDenPosNat
        dsimp only at hRaw
        have hMinLeft : min ((corank : ℚ) ^ 2) (((n : ℚ) * (corank : ℚ)) / 2) ≤
            cRat ^ 2 * (n : ℚ) ^ 2 := by
          refine (min_le_left _ _).trans (le_of_eq ?_)
          dsimp [cRat]; field_simp [ne_of_gt hNPosRat]
        have hPreLe : (n : ℚ) / 2 + min (corank : ℚ) ((n : ℚ) / 2) ≤ (n : ℚ) := by
          have : min (corank : ℚ) ((n : ℚ) / 2) ≤ (n : ℚ) / 2 := min_le_right _ _
          linarith
        have hDenRat : (2 * (n : ℚ)) / (epsDen : ℚ) ≤
            ((2 * (n - r) - (n - corank) : ℕ) : ℚ) := by
          rw [div_le_iff₀ hEpsPosRat]
          have hCast : 2 * (n : ℚ) ≤
              (epsDen : ℚ) * ((2 * (n - r) - (n - corank) : ℕ) : ℚ) := by
            exact_mod_cast hDenMargin
          linarith
        have hDenTwoPos : (0 : ℚ) < (2 * (n : ℚ)) / (epsDen : ℚ) := by positivity
        have hDenActPos : (0 : ℚ) < ((2 * (n - r) - (n - corank) : ℕ) : ℚ) :=
          lt_of_lt_of_le hDenTwoPos hDenRat
        have hRemLe : ((n - r : ℕ) : ℚ) ≤ (n : ℚ) := by exact_mod_cast Nat.sub_le n r
        have hNumLe := mul_le_mul hRemLe hEtaLe (by positivity) (by positivity)
        have hQuoLe :
            ((((n - r : ℕ) : ℚ) *
              (((A.maxCorankAtLength (2 * v.length + (n - 1)) - corank) +
                n / mSteps : ℕ) : ℚ)) /
              ((2 * (n - r) - (n - corank) : ℕ) : ℚ)) ≤
            ((n : ℚ) * ((1 / (jSteps : ℚ) + 1 / (mSteps : ℚ)) * (n : ℚ))) /
              ((2 * (n : ℚ)) / (epsDen : ℚ)) :=
          (div_le_div_of_nonneg_right hNumLe (le_of_lt hDenActPos)).trans
            (div_le_div_of_nonneg_left (by positivity) hDenTwoPos hDenRat)
        have hProdLe := mul_le_mul hPreLe hQuoLe (by positivity) (by positivity)
        have hSimpT :
            (n : ℚ) * (((n : ℚ) * ((1 / (jSteps : ℚ) + 1 / (mSteps : ℚ)) * (n : ℚ))) /
              ((2 * (n : ℚ)) / (epsDen : ℚ))) = theta * (n : ℚ) ^ 2 := by
          dsimp [theta]; field_simp [ne_of_gt hNPosRat, ne_of_gt hEpsPosRat]
        linarith
      rw [A.minCorankLength_eq_add_sum_corankGap hSync (le_of_lt hRhoLtHalf)
        (by dsimp [halfRank]; omega)]
      push_cast
      have hSumDirect :
          (∑ r ∈ Finset.Ico rho halfRank, (A.corankGap r : ℚ)) ≤
            ((halfRank - rho : ℕ) : ℚ) * (cRat ^ 2 * (n : ℚ) ^ 2) +
              ((halfRank - rho : ℕ) : ℚ) * (theta * (n : ℚ) ^ 2) +
              ((halfRank - rho : ℕ) : ℚ) * (omegaCost : ℚ) := by
        calc (∑ r ∈ Finset.Ico rho halfRank, (A.corankGap r : ℚ))
            ≤ ∑ _r ∈ Finset.Ico rho halfRank,
                ((cRat ^ 2 + theta) * (n : ℚ) ^ 2 + (omegaCost : ℚ)) :=
              Finset.sum_le_sum hDirectEach
          _ = ((halfRank - rho : ℕ) : ℚ) *
                ((cRat ^ 2 + theta) * (n : ℚ) ^ 2 + (omegaCost : ℚ)) := by
              rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
          _ = _ := by ring
      have hCountLe : ((halfRank - rho : ℕ) : ℚ) ≤ (1 / 2 - xRat) * (n : ℚ) := by
        rw [Nat.cast_sub (le_of_lt hRhoLtHalf)]
        have hH := nat_div_cast_le_rat n 2
        have hId : (1 / 2 - xRat) * (n : ℚ) = (n : ℚ) / 2 - (rho : ℚ) := by
          dsimp [xRat]; field_simp [ne_of_gt hNPosRat]
        linarith
      have hCountLeHalfN : ((halfRank - rho : ℕ) : ℚ) ≤ (n : ℚ) / 2 := by
        have hLeH : ((halfRank - rho : ℕ) : ℚ) ≤ (halfRank : ℚ) := by
          exact_mod_cast Nat.sub_le halfRank rho
        exact hLeH.trans (nat_div_cast_le_rat n 2)
      have hThetaNonneg : 0 ≤ theta := by dsimp [theta]; positivity
      have hMulC : ((halfRank - rho : ℕ) : ℚ) * (cRat ^ 2 * (n : ℚ) ^ 2) ≤
          (cRat ^ 2 * (1 / 2 - xRat)) * (n : ℚ) ^ 3 := by
        have hM := mul_le_mul_of_nonneg_right hCountLe (by positivity : 0 ≤ cRat ^ 2 * (n : ℚ) ^ 2)
        have hR : ((1 / 2 - xRat) * (n : ℚ)) * (cRat ^ 2 * (n : ℚ) ^ 2) =
            (cRat ^ 2 * (1 / 2 - xRat)) * (n : ℚ) ^ 3 := by ring
        linarith
      have hMulT : ((halfRank - rho : ℕ) : ℚ) * (theta * (n : ℚ) ^ 2) ≤
          (theta / 2) * (n : ℚ) ^ 3 := by
        have hM := mul_le_mul_of_nonneg_right hCountLeHalfN (by positivity : 0 ≤ theta * (n : ℚ) ^ 2)
        have hR : ((n : ℚ) / 2) * (theta * (n : ℚ) ^ 2) = (theta / 2) * (n : ℚ) ^ 3 := by ring
        linarith
      have hMulO : ((halfRank - rho : ℕ) : ℚ) * (omegaCost : ℚ) ≤
          ((n : ℚ) / 2) * (omegaCost : ℚ) :=
        mul_le_mul_of_nonneg_right hCountLeHalfN (by positivity)
      have hOmExtra : ((n : ℚ) / 2) * (omegaCost : ℚ) ≤
          ((n : ℚ) / 2 + 1) * (omegaCost : ℚ) := by
        have : (0 : ℚ) ≤ (omegaCost : ℚ) := by positivity
        linarith
      have hNSqNonneg : (0 : ℚ) ≤ (n : ℚ) ^ 2 := sq_nonneg _
      linarith
    have hShitovBound :
        (A.minCorankLength halfRank : ℚ) ≤
          (2 * max (xRat - cRat) 0 * shitovWeight xRat) * (n : ℚ) ^ 3 +
            (theta / 2) * (n : ℚ) ^ 3 +
            ((n : ℚ) / 2 + 1) * (omegaCost : ℚ) + 3 * (n : ℚ) ^ 2 := by
      rw [A.minCorankLength_eq_add_sum_corankGap hSync (le_of_lt hRhoLtHalf)
        (by dsimp [halfRank]; omega)]
      push_cast
      have hPointwiseShitov : ∀ r ∈ Finset.Ico rho halfRank,
          A.corankGap r ≤
            omegaCost + 2 * r +
              ∑ j ∈ Finset.Ico corank rho,
                (if A.corankGap j ≤ 2 * r then A.corankGap j else 0) := by
        intro r hr
        rcases Finset.mem_Ico.mp hr with ⟨_hRhoLeR, hrLtH⟩
        have hTwoRLeTwoK : 2 * r ≤ 2 * kHalf := by
          dsimp [halfRank, kHalf] at hrLtH ⊢
          omega
        have hHasTau : ∃ j : ℕ, j ≤ rho ∧ 2 * r < A.corankGap j :=
          ⟨rho, le_rfl, lt_of_le_of_lt hTwoRLeTwoK hRhoGapGt⟩
        let tauSet : Set ℕ := {j : ℕ | j ≤ rho ∧ 2 * r < A.corankGap j}
        set tau := sInf tauSet
        have hTauMem : tau ∈ tauSet := Nat.sInf_mem hHasTau
        rcases hTauMem with ⟨hTauLeRho, hTauGapGt⟩
        have hBeforeTau : ∀ j < tau, A.corankGap j ≤ 2 * r := by
          intro j hjLt
          by_contra hGt
          exact not_le_of_gt hjLt (Nat.sInf_le ⟨le_of_lt (lt_of_lt_of_le hjLt hTauLeRho),
            not_le.mp hGt⟩)
        have hShitovAtTau := A.corankGap_le_minCorankLength_add_two_mul hSync
          (by omega : 1 ≤ r) (by dsimp [halfRank] at hrLtH; omega)
          (by dsimp [halfRank] at hRhoLtHalf; omega : tau + 1 < n) hTauGapGt
        by_cases hTauLeC : tau ≤ corank
        · have hMonoTC := A.minCorankLength_mono hSync hTauLeC hCorankLtN
          omega
        · have hCLtTau : corank < tau := not_le.mp hTauLeC
          rw [A.minCorankLength_eq_add_sum_corankGap hSync (le_of_lt hCLtTau)
            (by dsimp [halfRank] at hRhoLtHalf; omega)] at hShitovAtTau
          have hSubSum :
              ∑ j ∈ Finset.Ico corank tau, A.corankGap j ≤
                ∑ j ∈ Finset.Ico corank rho,
                  (if A.corankGap j ≤ 2 * r then A.corankGap j else 0) := by
            rw [← Finset.sum_Ico_consecutive _ (le_of_lt hCLtTau) hTauLeRho]
            refine (Finset.sum_le_sum (fun j hj => ?_)).trans (Nat.le_add_right _ _)
            have hBeforeJ := hBeforeTau j (Finset.mem_Ico.mp hj).2
            simp only [hBeforeJ, ↓reduceIte]
            exact le_rfl
          omega
      have hSumShitovNat :
          ∑ r ∈ Finset.Ico rho halfRank, A.corankGap r ≤
            (halfRank - rho) * omegaCost +
              ∑ r ∈ Finset.Ico rho halfRank, (2 * r) +
              ∑ j ∈ Finset.Ico corank rho,
                ∑ r ∈ Finset.Ico rho halfRank,
                  (if A.corankGap j ≤ 2 * r then A.corankGap j else 0) := by
        calc ∑ r ∈ Finset.Ico rho halfRank, A.corankGap r
            ≤ ∑ r ∈ Finset.Ico rho halfRank,
                (omegaCost + 2 * r +
                  ∑ j ∈ Finset.Ico corank rho,
                    (if A.corankGap j ≤ 2 * r then A.corankGap j else 0)) :=
              Finset.sum_le_sum hPointwiseShitov
          _ = _ := by
              rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const,
                Nat.card_Ico, smul_eq_mul, Finset.sum_comm]
      have hTwoRSumLe : ∑ r ∈ Finset.Ico rho halfRank, (2 * r) ≤ n ^ 2 := by
        calc ∑ r ∈ Finset.Ico rho halfRank, (2 * r)
            ≤ ∑ _r ∈ Finset.Ico rho halfRank, n :=
              Finset.sum_le_sum (fun r hr => by
                have : r < halfRank := (Finset.mem_Ico.mp hr).2
                dsimp [halfRank] at this; omega)
          _ = (halfRank - rho) * n := by simp [Nat.card_Ico]
          _ ≤ n * n := Nat.mul_le_mul_right n
              ((Nat.sub_le halfRank rho).trans (Nat.div_le_self n 2))
          _ = n ^ 2 := by ring
      have hInnerEach : ∀ j ∈ Finset.Ico corank rho,
          ((∑ r ∈ Finset.Ico rho halfRank,
            (if A.corankGap j ≤ 2 * r then A.corankGap j else 0) : ℕ) : ℚ) ≤
            2 * shitovWeight xRat * (n : ℚ) ^ 2 := by
        intro j _
        set mBucket := (A.corankGap j + 1) / 2
        by_cases hMLeH : mBucket ≤ halfRank
        · have hFilterLe :
              ∑ r ∈ Finset.Ico rho halfRank,
                (if A.corankGap j ≤ 2 * r then A.corankGap j else 0) ≤
              2 * (mBucket * (halfRank - max rho mBucket)) := by
            calc ∑ r ∈ Finset.Ico rho halfRank,
                  (if A.corankGap j ≤ 2 * r then A.corankGap j else 0)
                ≤ ∑ _r ∈ Finset.Ico (max rho mBucket) halfRank, (2 * mBucket) := by
                    rw [← Finset.sum_Ico_consecutive
                      (f := fun r => if A.corankGap j ≤ 2 * r then A.corankGap j else 0)
                      (le_max_left rho mBucket) (max_le (le_of_lt hRhoLtHalf) hMLeH)]
                    have hZeroBefore :
                        ∑ r ∈ Finset.Ico rho (max rho mBucket),
                          (if A.corankGap j ≤ 2 * r then A.corankGap j else 0) = 0 := by
                      apply Finset.sum_eq_zero
                      intro r hr
                      have hRhoLeR : rho ≤ r := (Finset.mem_Ico.mp hr).1
                      have hrLtMax : r < max rho mBucket := (Finset.mem_Ico.mp hr).2
                      have hrLtM : r < mBucket := by
                        rcases le_total rho mBucket with hLe | hGe
                        · rwa [max_eq_right hLe] at hrLtMax
                        · rw [max_eq_left hGe] at hrLtMax; omega
                      have hNotLe : ¬ A.corankGap j ≤ 2 * r := by
                        dsimp [mBucket] at hrLtM; omega
                      simp only [hNotLe, ↓reduceIte]
                    rw [hZeroBefore, zero_add]
                    refine Finset.sum_le_sum (fun r _ => ?_)
                    by_cases hCond : A.corankGap j ≤ 2 * r
                    · simp only [hCond, ↓reduceIte]; dsimp [mBucket]; omega
                    · simp only [hCond, ↓reduceIte]; exact Nat.zero_le _
              _ = 2 * (mBucket * (halfRank - max rho mBucket)) := by
                  simp [Nat.card_Ico]; ring
          have hCastInner :
              ((∑ r ∈ Finset.Ico rho halfRank,
                (if A.corankGap j ≤ 2 * r then A.corankGap j else 0) : ℕ) : ℚ) ≤
              2 * ((mBucket * (halfRank - max rho mBucket) : ℕ) : ℚ) := by
            exact_mod_cast hFilterLe
          have hWeight := shitov_inner_product_le_weight
            (show 2 * halfRank ≤ n by dsimp [halfRank]; omega)
            (le_of_lt hRhoLtHalf) hMLeH hNPos
          dsimp [xRat] at *
          linarith
        · have hGtH : halfRank < mBucket := not_le.mp hMLeH
          have hAllZero :
              ∑ r ∈ Finset.Ico rho halfRank,
                (if A.corankGap j ≤ 2 * r then A.corankGap j else 0) = 0 := by
            apply Finset.sum_eq_zero
            intro r hr
            have hrLtH : r < halfRank := (Finset.mem_Ico.mp hr).2
            have hNotLe : ¬ A.corankGap j ≤ 2 * r := by
              dsimp [mBucket] at hGtH; omega
            simp only [hNotLe, ↓reduceIte]
          rw [hAllZero, Nat.cast_zero]
          have hW := shitovWeight_nonneg hxNonneg hxLeHalf
          positivity
      have hDoubleRat :
          ((∑ j ∈ Finset.Ico corank rho,
            ∑ r ∈ Finset.Ico rho halfRank,
              (if A.corankGap j ≤ 2 * r then A.corankGap j else 0) : ℕ) : ℚ) ≤
          (2 * max (xRat - cRat) 0 * shitovWeight xRat) * (n : ℚ) ^ 3 := by
        have hCardLe : ((rho - corank : ℕ) : ℚ) ≤ max (xRat - cRat) 0 * (n : ℚ) := by
          by_cases hCLeR : corank ≤ rho
          · rw [Nat.cast_sub hCLeR]
            have hSub : (xRat - cRat) * (n : ℚ) = (rho : ℚ) - (corank : ℚ) := by
              dsimp [xRat, cRat]; field_simp [ne_of_gt hNPosRat]
            have hLeMax : xRat - cRat ≤ max (xRat - cRat) 0 := le_max_left _ _
            have hMul := mul_le_mul_of_nonneg_right hLeMax (le_of_lt hNPosRat)
            linarith
          · have hZero : rho - corank = 0 := by omega
            rw [hZero, Nat.cast_zero]
            have hM : 0 ≤ max (xRat - cRat) 0 := le_max_right _ _
            positivity
        rw [Nat.cast_sum]
        calc (∑ j ∈ Finset.Ico corank rho,
              ((∑ r ∈ Finset.Ico rho halfRank,
                (if A.corankGap j ≤ 2 * r then A.corankGap j else 0) : ℕ) : ℚ))
            ≤ ∑ _j ∈ Finset.Ico corank rho, (2 * shitovWeight xRat * (n : ℚ) ^ 2) :=
              Finset.sum_le_sum hInnerEach
          _ = ((rho - corank : ℕ) : ℚ) * (2 * shitovWeight xRat * (n : ℚ) ^ 2) := by
              rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
          _ ≤ (max (xRat - cRat) 0 * (n : ℚ)) * (2 * shitovWeight xRat * (n : ℚ) ^ 2) :=
              mul_le_mul_of_nonneg_right hCardLe
                (by have := shitovWeight_nonneg hxNonneg hxLeHalf; positivity)
          _ = (2 * max (xRat - cRat) 0 * shitovWeight xRat) * (n : ℚ) ^ 3 := by ring
      have hCastAll :
          (∑ r ∈ Finset.Ico rho halfRank, (A.corankGap r : ℚ)) ≤
            ((halfRank - rho : ℕ) : ℚ) * (omegaCost : ℚ) + (n : ℚ) ^ 2 +
              (2 * max (xRat - cRat) 0 * shitovWeight xRat) * (n : ℚ) ^ 3 := by
        have hCast :
            ((∑ r ∈ Finset.Ico rho halfRank, A.corankGap r : ℕ) : ℚ) ≤
              (((halfRank - rho) * omegaCost : ℕ) : ℚ) +
                ((∑ r ∈ Finset.Ico rho halfRank, (2 * r) : ℕ) : ℚ) +
                ((∑ j ∈ Finset.Ico corank rho,
                  ∑ r ∈ Finset.Ico rho halfRank,
                    (if A.corankGap j ≤ 2 * r then A.corankGap j else 0) : ℕ) : ℚ) := by
          exact_mod_cast hSumShitovNat
        rw [Nat.cast_sum, Nat.cast_mul] at hCast
        have hTwoRCast : ((∑ r ∈ Finset.Ico rho halfRank, (2 * r) : ℕ) : ℚ) ≤ (n : ℚ) ^ 2 := by
          exact_mod_cast hTwoRSumLe
        linarith
      have hCountHalf : ((halfRank - rho : ℕ) : ℚ) ≤ (n : ℚ) / 2 :=
        (by exact_mod_cast Nat.sub_le halfRank rho :
          ((halfRank - rho : ℕ) : ℚ) ≤ (halfRank : ℚ)).trans (nat_div_cast_le_rat n 2)
      have hOmHalf : ((halfRank - rho : ℕ) : ℚ) * (omegaCost : ℚ) ≤
          ((n : ℚ) / 2 + 1) * (omegaCost : ℚ) := by
        have hM := mul_le_mul_of_nonneg_right hCountHalf (by positivity : (0 : ℚ) ≤ (omegaCost : ℚ))
        have hOmNonneg : (0 : ℚ) ≤ (omegaCost : ℚ) := by positivity
        linarith
      have hThetaNonneg : 0 ≤ theta := by dsimp [theta]; positivity
      have hExtraPos : (0 : ℚ) ≤ (theta / 2) * (n : ℚ) ^ 3 + (n : ℚ) ^ 2 := by positivity
      linarith
    unfold prefixPay
    rcases min_cases (cRat ^ 2 * (1 / 2 - xRat))
      (2 * max (xRat - cRat) 0 * shitovWeight xRat) with ⟨hEq, _⟩ | ⟨hEq, _⟩
    · rw [hEq]; exact hDirectBound
    · rw [hEq]; exact hShitovBound

/-- **Unified word-cap saving**: balances the prefix payment below half-rank against the
singularity-free block compression saving on `[max(1 / 2, (17 / 12) c), (1 + c) / 2]`. -/
theorem Automaton.resetThreshold_le_wordCap_saving {Q α : Type*}
    [Fintype Q] [DecidableEq Q] [Nonempty Q]
    (A : Automaton Q α) (hSC : A.IsStronglyConnected) (hSync : A.IsSynchronizing)
    (v : List α) {jSteps mSteps epsDen : ℕ} {muRat : ℚ}
    (hJPos : 1 ≤ jSteps) (hMPos : 1 ≤ mSteps)
    (hEpsLow : 5000 ≤ epsDen) (hEpsHigh : 10 * epsDen ≤ Fintype.card Q)
    (hCorankEps : 100 * Fintype.card Q ≤
      epsDen * (Fintype.card Q - (A.image Finset.univ v).card))
    (hStable : A.maxCorankAtLength (2 * v.length + (Fintype.card Q - 1)) -
      (Fintype.card Q - (A.image Finset.univ v).card) ≤ Fintype.card Q / jSteps)
    (hMuUpper : muRat ≤ 1 / 1600)
    (hPayment : Fintype.card Q - (A.image Finset.univ v).card ≤ Fintype.card Q / 2 →
      ∀ x : ℚ, 0 ≤ x → x ≤ 1 / 2 →
        muRat ≤ rationalSaving
          (((Fintype.card Q - (A.image Finset.univ v).card : ℕ) : ℚ) / (Fintype.card Q : ℚ)) -
          prefixPay
            (((Fintype.card Q - (A.image Finset.univ v).card : ℕ) : ℚ) / (Fintype.card Q : ℚ))
            x) :
    let n := Fintype.card Q
    let omegaCost := (mSteps + 1) * (v.length + (n - 1)) + 1
    let theta := (1 / (jSteps : ℚ) + 1 / (mSteps : ℚ)) * ((epsDen : ℚ) / 2)
    (A.resetThreshold : ℚ) ≤
      (7 / 48 - muRat + 8 / (25 * (epsDen : ℚ)) + theta) * (n : ℚ) ^ 3 +
        ((n : ℚ) + 1) * (omegaCost : ℚ) + 8 * (n : ℚ) ^ 2 := by
  dsimp only
  set n := Fintype.card Q
  set corank := n - (A.image Finset.univ v).card
  set cRat : ℚ := (corank : ℚ) / (n : ℚ)
  set omegaCost := (mSteps + 1) * (v.length + (n - 1)) + 1
  set theta : ℚ := (1 / (jSteps : ℚ) + 1 / (mSteps : ℚ)) * ((epsDen : ℚ) / 2)
  have hNGe : 50000 ≤ n := by omega
  have hNPosRat : (0 : ℚ) < (n : ℚ) := by positivity
  have hThetaNonneg : 0 ≤ theta := by dsimp [theta]; positivity
  have hCorankLtN : corank < n := by
    have hImgPos : 1 ≤ (A.image Finset.univ v).card :=
      Finset.Nonempty.card_pos (A.image_nonempty Finset.univ_nonempty v)
    omega
  have hMinCorankLeOmega : A.minCorankLength corank ≤ omegaCost := by
    have hImgLe : (A.image Finset.univ v).card ≤ n := by simpa using A.card_image_le Finset.univ v
    have hCardAdd : (A.image Finset.univ v).card + corank ≤ n := by omega
    have hLeV := A.minCorankLength_le_of_card_add_le hCardAdd
    have hVLeProd : v.length + (n - 1) ≤ (mSteps + 1) * (v.length + (n - 1)) := by
      simpa using Nat.mul_le_mul_right (v.length + (n - 1)) (by omega : 1 ≤ mSteps + 1)
    dsimp [omegaCost]
    omega
  rw [← A.minCorankLength_pred_card_eq_resetThreshold]
  by_cases hVeryLargeC : (505 * n) / 1000 < corank
  · rw [A.minCorankLength_eq_add_sum_corankGap hSync
      (by omega : corank ≤ n - 1) (by omega : n - 1 < n)]
    push_cast
    have hPF := A.sum_corankGap_with_subinterval_cap hSync
      (startIdx := corank) (idxA := corank) (idxB := corank) (capVal := 0)
      le_rfl le_rfl (by omega) (fun _ hr => by simp at hr)
    simp only [sub_self, zero_div, zero_mul, sub_zero] at hPF
    have hCRatGe : (505 / 1000 : ℚ) * (n : ℚ) ≤ (corank : ℚ) := by
      have hMulNat : 505 * n ≤ 1000 * corank := by
        have hSuccLe : (505 * n) / 1000 + 1 ≤ corank := hVeryLargeC
        have hMod := Nat.div_add_mod (505 * n) 1000
        omega
      have hCast : (505 : ℚ) * (n : ℚ) ≤ 1000 * (corank : ℚ) := by exact_mod_cast hMulNat
      linarith
    have hCubeGe : ((505 / 1000 : ℚ) * (n : ℚ)) ^ 3 ≤ (corank : ℚ) ^ 3 :=
      pow_le_pow_left₀ (by positivity) hCRatGe 3
    have hSavingConst :
        ((n : ℚ) ^ 3 - ((505 / 1000 : ℚ) * (n : ℚ)) ^ 3) / 6 ≤
          (7 / 48 - 1 / 1600 : ℚ) * (n : ℚ) ^ 3 := by
      have hNCubeNonneg : (0 : ℚ) ≤ (n : ℚ) ^ 3 := by positivity
      nlinarith
    have hMinCast : (A.minCorankLength corank : ℚ) ≤ (omegaCost : ℚ) := by
      exact_mod_cast hMinCorankLeOmega
    have hOmegaMul : (omegaCost : ℚ) ≤ ((n : ℚ) + 1) * (omegaCost : ℚ) := by
      have hOmPos : (0 : ℚ) ≤ (omegaCost : ℚ) := by positivity
      nlinarith
    have hExtraPos :
        (0 : ℚ) ≤ (8 / (25 * (epsDen : ℚ)) + theta) * (n : ℚ) ^ 3 + 7 * (n : ℚ) ^ 2 := by
      positivity
    have hMuDiff : (7 / 48 - 1 / 1600 : ℚ) * (n : ℚ) ^ 3 ≤ (7 / 48 - muRat) * (n : ℚ) ^ 3 := by
      have hNCubeNonneg : (0 : ℚ) ≤ (n : ℚ) ^ 3 := by positivity
      nlinarith
    linarith
  have hCorankLeNearHalf : corank ≤ (505 * n) / 1000 := not_lt.mp hVeryLargeC
  set halfRank := n / 2
  set capRat : ℚ := min (cRat ^ 2) (cRat / 2)
  set lowRat : ℚ := max (1 / 2 : ℚ) ((17 / 12 : ℚ) * cRat)
  set highRat : ℚ := (1 + cRat) / 2
  have hSuffixClean :
      (∑ r ∈ Finset.Ico (max halfRank corank) (n - 1), (A.corankGap r : ℚ)) ≤
        ((n : ℚ) ^ 3 - ((max halfRank corank : ℕ) : ℚ) ^ 3) / 6 -
          (((highRat ^ 3 - lowRat ^ 3) / 6 - capRat * (highRat - lowRat)) * (n : ℚ) ^ 3) +
          (8 / (25 * (epsDen : ℚ)) + theta / 2) * (n : ℚ) ^ 3 +
          ((n : ℚ) / 2) * (omegaCost : ℚ) + 2 * (n : ℚ) ^ 2 :=
    A.wordCap_upper_suffix_le hSC hSync v hJPos hMPos hEpsLow hEpsHigh
      hCorankEps hCorankLeNearHalf hStable
  by_cases hAboveHalf : halfRank < corank
  · have hStartEqC : max halfRank corank = corank := max_eq_right (le_of_lt hAboveHalf)
    have hCRatGeHalf : (1 / 2 : ℚ) ≤ cRat := by
      dsimp [cRat]
      rw [le_div_iff₀ hNPosRat]
      have hNat : n ≤ 2 * corank := by dsimp [halfRank] at hAboveHalf; omega
      have hCast : (n : ℚ) ≤ 2 * (corank : ℚ) := by exact_mod_cast hNat
      linarith
    have hCRatLeNearHalf : cRat ≤ 505 / 1000 := by
      dsimp [cRat]
      rw [div_le_iff₀ hNPosRat]
      have hMul : 1000 * corank ≤ 505 * n :=
        (Nat.mul_le_mul_left 1000 hCorankLeNearHalf).trans (Nat.mul_div_le (505 * n) 1000)
      have hCast : (1000 : ℚ) * (corank : ℚ) ≤ 505 * (n : ℚ) := by exact_mod_cast hMul
      linarith
    have hCapEqHalf : capRat = cRat / 2 := min_eq_right (by nlinarith)
    have hLowEqSlope : lowRat = (17 / 12 : ℚ) * cRat := max_eq_right (by linarith)
    rw [hStartEqC, hCapEqHalf, hLowEqSlope] at hSuffixClean
    rw [A.minCorankLength_eq_add_sum_corankGap hSync
      (by omega : corank ≤ n - 1) (by omega : n - 1 < n)]
    push_cast
    have hSaveCert := half_to_nearHalf_saving_ge hCRatGeHalf hCRatLeNearHalf
    have hCubeRewrite :
        ((n : ℚ) ^ 3 - (corank : ℚ) ^ 3) / 6 =
          (7 / 48 : ℚ) * (n : ℚ) ^ 3 - ((cRat ^ 3 - 1 / 8) / 6) * (n : ℚ) ^ 3 := by
      dsimp [cRat]
      field_simp [ne_of_gt hNPosRat]
      ring
    have hCertScaled :
        muRat * (n : ℚ) ^ 3 ≤
          (((cRat ^ 3 - 1 / 8) / 6) +
            (((highRat ^ 3 - ((17 / 12 : ℚ) * cRat) ^ 3) / 6 -
              (cRat / 2) * (highRat - (17 / 12 : ℚ) * cRat)))) * (n : ℚ) ^ 3 := by
      dsimp [highRat]
      have hMuLeCert : muRat ≤ 55 / 82944 := hMuUpper.trans (by norm_num)
      exact mul_le_mul_of_nonneg_right (hMuLeCert.trans hSaveCert) (by positivity)
    have hMinCast : (A.minCorankLength corank : ℚ) ≤ (omegaCost : ℚ) := by
      exact_mod_cast hMinCorankLeOmega
    have hThetaHalfLe : (theta / 2) * (n : ℚ) ^ 3 ≤ theta * (n : ℚ) ^ 3 := by
      have : 0 ≤ theta * (n : ℚ) ^ 3 := by positivity
      linarith
    have hOmegaComb : (omegaCost : ℚ) + ((n : ℚ) / 2) * (omegaCost : ℚ) ≤
        ((n : ℚ) + 1) * (omegaCost : ℚ) := by
      have hOmPos : (0 : ℚ) ≤ (omegaCost : ℚ) := by positivity
      have hNP : (2 : ℚ) ≤ (n : ℚ) := by exact_mod_cast (by omega : 2 ≤ n)
      nlinarith
    have hNSqNonneg : (0 : ℚ) ≤ (n : ℚ) ^ 2 := sq_nonneg _
    have hExpandRhs :
        (7 / 48 - muRat + 8 / (25 * (epsDen : ℚ)) + theta) * (n : ℚ) ^ 3 =
          (7 / 48 : ℚ) * (n : ℚ) ^ 3 - muRat * (n : ℚ) ^ 3 +
            (8 / (25 * (epsDen : ℚ)) + theta / 2) * (n : ℚ) ^ 3 +
            (theta / 2) * (n : ℚ) ^ 3 := by ring
    have hExpandCert :
        (((cRat ^ 3 - 1 / 8) / 6) +
          (((highRat ^ 3 - ((17 / 12 : ℚ) * cRat) ^ 3) / 6 -
            (cRat / 2) * (highRat - (17 / 12 : ℚ) * cRat)))) * (n : ℚ) ^ 3 =
        ((cRat ^ 3 - 1 / 8) / 6) * (n : ℚ) ^ 3 +
          (((highRat ^ 3 - ((17 / 12 : ℚ) * cRat) ^ 3) / 6 -
            (cRat / 2) * (highRat - (17 / 12 : ℚ) * cRat)) * (n : ℚ) ^ 3) := by ring
    have hThetaHalfPos : 0 ≤ (theta / 2) * (n : ℚ) ^ 3 := by positivity
    linarith
  · have hCorankLeHalf : corank ≤ halfRank := not_lt.mp hAboveHalf
    have hStartEqHalf : max halfRank corank = halfRank := max_eq_left hCorankLeHalf
    have hCRatNonneg : 0 ≤ cRat := by dsimp [cRat]; positivity
    have hCRatLeHalf : cRat ≤ 1 / 2 := by
      dsimp [cRat]
      rw [div_le_iff₀ hNPosRat]
      have hNat : 2 * corank ≤ n := by dsimp [halfRank] at hCorankLeHalf; omega
      have hCast : 2 * (corank : ℚ) ≤ (n : ℚ) := by exact_mod_cast hNat
      linarith
    have hCapEqSq : capRat = cRat ^ 2 := min_eq_left (by nlinarith)
    have hSuffixSavingEq :
        (highRat ^ 3 - lowRat ^ 3) / 6 - cRat ^ 2 * (highRat - lowRat) =
          rationalSaving cRat := rfl
    rw [hStartEqHalf, hCapEqSq, hSuffixSavingEq] at hSuffixClean
    have hHalfCube :
        ((n : ℚ) ^ 3 - (halfRank : ℚ) ^ 3) / 6 ≤ (7 / 48 : ℚ) * (n : ℚ) ^ 3 + (n : ℚ) ^ 2 := by
      have hHalfGe : (n : ℚ) / 2 - 1 ≤ (halfRank : ℚ) :=
        sub_one_le_nat_div_cast_rat n 2 (by decide)
      have hTwoLeN : (2 : ℚ) ≤ (n : ℚ) := by exact_mod_cast (by omega : 2 ≤ n)
      have hHalfPos : (0 : ℚ) ≤ (n : ℚ) / 2 - 1 := by linarith
      have hHalfPowCube : ((n : ℚ) / 2 - 1) ^ 3 ≤ (halfRank : ℚ) ^ 3 :=
        pow_le_pow_left₀ hHalfPos hHalfGe 3
      have hExpand : ((n : ℚ) ^ 3 - ((n : ℚ) / 2 - 1) ^ 3) / 6 =
          (7 / 48 : ℚ) * (n : ℚ) ^ 3 + (1 / 8 : ℚ) * (n : ℚ) ^ 2 -
            (1 / 4 : ℚ) * (n : ℚ) + 1 / 6 := by ring
      have hNSqNonneg : (0 : ℚ) ≤ (n : ℚ) ^ 2 := sq_nonneg _
      linarith
    have hPrefixEx :
        ∃ x : ℚ, 0 ≤ x ∧ x ≤ 1 / 2 ∧
          (A.minCorankLength halfRank : ℚ) ≤
            prefixPay cRat x * (n : ℚ) ^ 3 +
              (theta / 2) * (n : ℚ) ^ 3 +
              ((n : ℚ) / 2 + 1) * (omegaCost : ℚ) + 3 * (n : ℚ) ^ 2 :=
      A.wordCap_subHalf_prefix_exists hSC hSync v hJPos hMPos hEpsLow hEpsHigh hCorankEps
        hCorankLeHalf hStable
    rcases hPrefixEx with ⟨xRat, hxNonneg, hxLeHalf, hPrefixPayBound⟩
    have hPayCert := hPayment hCorankLeHalf xRat hxNonneg hxLeHalf
    have hPayScaled :
        muRat * (n : ℚ) ^ 3 ≤
          rationalSaving cRat * (n : ℚ) ^ 3 - prefixPay cRat xRat * (n : ℚ) ^ 3 := by
      have hM := mul_le_mul_of_nonneg_right hPayCert (by positivity : (0 : ℚ) ≤ (n : ℚ) ^ 3)
      linarith
    rw [A.minCorankLength_eq_add_sum_corankGap hSync
      (by dsimp [halfRank]; omega : halfRank ≤ n - 1) (by omega : n - 1 < n)]
    push_cast
    have hExpandRhs :
        (7 / 48 - muRat + 8 / (25 * (epsDen : ℚ)) + theta) * (n : ℚ) ^ 3 =
          (7 / 48 : ℚ) * (n : ℚ) ^ 3 - muRat * (n : ℚ) ^ 3 +
            (8 / (25 * (epsDen : ℚ)) + theta / 2) * (n : ℚ) ^ 3 +
            (theta / 2) * (n : ℚ) ^ 3 := by ring
    have hExpandOm :
        ((n : ℚ) / 2 + 1) * (omegaCost : ℚ) + ((n : ℚ) / 2) * (omegaCost : ℚ) =
          ((n : ℚ) + 1) * (omegaCost : ℚ) := by ring
    have hNSqNonneg : (0 : ℚ) ≤ (n : ℚ) ^ 2 := sq_nonneg _
    linarith


/-! ### Branch A specialization: linear short-word corank (`D(n - 1) ≥ n / (5 * 10^11)`) -/

/-- Scale parameter `Q = T = 5 * 10^11` separating linear and sub-linear short-word corank. -/
def linearScale : ℕ := 5 * 10 ^ 11

/-- Strip margin denominator `10^15` for Branch A. -/
def linearEpsDen : ℕ := 10 ^ 15

/-- Dyadic stability and calm-averaging step budget `10^31` for Branch A. -/
def linearSteps : ℕ := 10 ^ 31

/-- Iterated doubling `iterDouble k = 2^k` defined recursively without `Nat.pow`, so symbolic bounds
at large step counts never invoke the kernel's 32-bit `Nat.pow` fast-path evaluator. -/
def iterDouble : ℕ → ℕ
  | 0 => 1
  | k + 1 => 2 * iterDouble k

lemma iterDouble_pos (k : ℕ) : 1 ≤ iterDouble k := by
  induction k with
  | zero => decide
  | succ prev ih =>
      dsimp [iterDouble]
      omega

lemma iterDouble_mono {low high : ℕ} (hLe : low ≤ high) : iterDouble low ≤ iterDouble high := by
  induction hLe with
  | refl => exact le_rfl
  | @step m _ ih =>
      dsimp [iterDouble]
      omega

lemma dyadicLengthSeq_le_iterDouble (initLen n k : ℕ) (_hPos : 1 ≤ n) :
    dyadicLengthSeq initLen (n - 1) k + n ≤ iterDouble k * (initLen + n) := by
  induction k with
  | zero =>
      dsimp [dyadicLengthSeq, iterDouble]
      omega
  | succ prev ih =>
      dsimp [dyadicLengthSeq, iterDouble]
      have hTwoMul := Nat.mul_le_mul_left 2 ih
      have hAssoc : 2 * (iterDouble prev * (initLen + n)) =
          (2 * iterDouble prev) * (initLen + n) := by ring
      rw [hAssoc] at hTwoMul
      omega

lemma Automaton.exists_dyadic_stable_word_iterDouble {Q α : Type*}
    [Fintype Q] [DecidableEq Q] [Nonempty Q]
    (A : Automaton Q α) (hSync : A.IsSynchronizing) (initLen : ℕ)
    {steps : ℕ} (hStepsPos : 1 ≤ steps) :
    ∃ v : List α,
      v.length ≤ iterDouble steps * (initLen + Fintype.card Q) ∧
      A.maxCorankAtLength initLen ≤ Fintype.card Q - (A.image Finset.univ v).card ∧
      A.maxCorankAtLength (2 * v.length + (Fintype.card Q - 1)) -
        (Fintype.card Q - (A.image Finset.univ v).card) ≤ Fintype.card Q / steps := by
  set n := Fintype.card Q
  have hNPos : 1 ≤ n := Fintype.card_pos
  let lenSeq := dyadicLengthSeq initLen (n - 1)
  rcases exists_calm_step
    (seq := fun k => A.maxCorankAtLength (lenSeq k))
    (cap := n)
    (fun k => A.maxCorankAtLength_mono (dyadicLengthSeq_mono initLen (n - 1) k))
    (fun k => le_of_lt (A.maxCorankAtLength_lt_card (lenSeq k)))
    hStepsPos 0 1 with ⟨idx, hIdxLt, hCalmDiff⟩
  simp only [zero_add, mul_one] at hCalmDiff
  rcases A.exists_word_maxCorankAtLength hSync (lenSeq idx) with ⟨v, hvLen, hvCorank, _⟩
  have hInitLeIdx : initLen ≤ lenSeq idx :=
    mono_le_of_step (dyadicLengthSeq_mono initLen (n - 1)) (Nat.zero_le idx)
  have hIterMono : iterDouble idx ≤ iterDouble steps := iterDouble_mono (le_of_lt hIdxLt)
  have hLenBound : v.length ≤ iterDouble steps * (initLen + n) := by
    have hAtIdx := dyadicLengthSeq_le_iterDouble initLen n idx hNPos
    have hMulMono := Nat.mul_le_mul_right (initLen + n) hIterMono
    dsimp [lenSeq] at hvLen
    omega
  have hDoubleLe : 2 * v.length + (n - 1) ≤ lenSeq (idx + 1) := by
    dsimp [lenSeq] at hvLen
    dsimp [lenSeq, dyadicLengthSeq]
    omega
  have hDefectLe :
      A.maxCorankAtLength (2 * v.length + (n - 1)) - (n - (A.image Finset.univ v).card) ≤
        n / steps := by
    rw [hvCorank]
    have hMonoDouble := A.maxCorankAtLength_mono hDoubleLe
    omega
  exact ⟨v, hLenBound, hvCorank.symm ▸ A.maxCorankAtLength_mono hInitLeIdx, hDefectLe⟩

/-- Parametric `O(n^2)` bound on `(n + 1) * omegaCost + 8 * n^2` with `factor` as a free variable
so `ring` treats `factor` symbolically without ground-numeral evaluation. -/
lemma omegaCost_quad_bound {steps factor n vLen : ℕ}
    (hNPos : 1 ≤ n) (hFactorPos : 1 ≤ factor)
    (hvLen : vLen ≤ factor * ((n - 1) + n)) :
    (n + 1) * ((steps + 1) * (vLen + (n - 1)) + 1) + 8 * n ^ 2 ≤
      (8 * (steps + 1) * factor + 8) * n ^ 2 := by
  have hTwoN : (n - 1) + n ≤ 2 * n := by omega
  have hVLe : vLen ≤ factor * (2 * n) :=
    hvLen.trans (Nat.mul_le_mul_left factor hTwoN)
  have hOneFactor : n - 1 ≤ factor * n := by
    have hSub : n - 1 ≤ 1 * n := by omega
    exact hSub.trans (Nat.mul_le_mul_right n hFactorPos)
  have hVAddLe : vLen + (n - 1) ≤ 3 * factor * n := by
    calc vLen + (n - 1) ≤ factor * (2 * n) + factor * n := add_le_add hVLe hOneFactor
      _ = 3 * factor * n := by ring
  have hProd := Nat.mul_le_mul_left (steps + 1) hVAddLe
  have hOneLe : 1 ≤ (steps + 1) * factor * n := by
    have hLPos : 1 ≤ (steps + 1) * factor := by
      simpa using Nat.mul_le_mul (Nat.le_add_left 1 steps) hFactorPos
    simpa using Nat.mul_le_mul hLPos hNPos
  have hOmegaLe : (steps + 1) * (vLen + (n - 1)) + 1 ≤ 4 * (steps + 1) * factor * n := by
    calc (steps + 1) * (vLen + (n - 1)) + 1
        ≤ (steps + 1) * (3 * factor * n) + (steps + 1) * factor * n := add_le_add hProd hOneLe
      _ = 4 * (steps + 1) * factor * n := by ring
  have hNAddOne : n + 1 ≤ 2 * n := by omega
  calc (n + 1) * ((steps + 1) * (vLen + (n - 1)) + 1) + 8 * n ^ 2
      ≤ (2 * n) * (4 * (steps + 1) * factor * n) + 8 * n ^ 2 :=
        add_le_add (Nat.mul_le_mul hNAddOne hOmegaLe) le_rfl
    _ = (8 * (steps + 1) * factor + 8) * n ^ 2 := by ring

lemma exists_iterDouble_bound (k : ℕ) : ∃ bound : ℕ, 1 ≤ bound ∧ iterDouble k ≤ bound :=
  ⟨iterDouble k, iterDouble_pos k, le_rfl⟩

/-- Kernel-neutral upper bound on `iterDouble (10^{31})` via `Classical.choose`, preventing the
kernel's `Nat.mul` literal fast-path from unfolding `10^{31}` recursive steps during WHNF. -/
noncomputable def linearWordFactor : ℕ :=
  Classical.choose (exists_iterDouble_bound linearSteps)

lemma linearWordFactor_pos : 1 ≤ linearWordFactor :=
  (Classical.choose_spec (exists_iterDouble_bound linearSteps)).1

lemma iterDouble_linearSteps_le : iterDouble linearSteps ≤ linearWordFactor :=
  (Classical.choose_spec (exists_iterDouble_bound linearSteps)).2

/-- Explicit quadratic-term coefficient absorbing all lower-order costs in Branch A. -/
noncomputable def linearQuadConst : ℕ := 8 * (linearSteps + 1) * linearWordFactor + 8

lemma ten_mul_linearEpsDen_le_linearQuadConst : 10 * linearEpsDen ≤ linearQuadConst := by
  have hFactorPos : 1 ≤ linearWordFactor := linearWordFactor_pos
  have hStepBound : 10 * linearEpsDen ≤ 8 * (linearSteps + 1) := by
    unfold linearEpsDen linearSteps
    norm_num
  have hProd : 8 * (linearSteps + 1) ≤ 8 * (linearSteps + 1) * linearWordFactor := by
    simpa using Nat.mul_le_mul_left (8 * (linearSteps + 1)) hFactorPos
  dsimp [linearQuadConst]
  exact hStepBound.trans (hProd.trans (Nat.le_add_right _ 8))

lemma omegaCost_le_linearQuadConst {n vLen : ℕ}
    (hNPos : 1 ≤ n) (hvLen : vLen ≤ linearWordFactor * ((n - 1) + n)) :
    (n + 1) * ((linearSteps + 1) * (vLen + (n - 1)) + 1) + 8 * n ^ 2 ≤
      linearQuadConst * n ^ 2 := by
  dsimp [linearQuadConst]
  exact omegaCost_quad_bound hNPos linearWordFactor_pos hvLen

/-- **Branch A cubic reset bound**: for every strongly connected synchronizing DFA on `n` states
satisfying `n ≤ (5 * 10^11) * D(n - 1)`,
`resetThreshold ≤ (7 / 48 - 121 / 10^15) * n^3 + linearQuadConst * n^2`. -/
theorem Automaton.resetThreshold_le_linearScale_branch {Q α : Type*}
    [Fintype Q] [DecidableEq Q] [Nonempty Q]
    (A : Automaton Q α) (hSC : A.IsStronglyConnected) (hSync : A.IsSynchronizing)
    (hLinearCorank : Fintype.card Q ≤
      linearScale * A.maxCorankAtLength (Fintype.card Q - 1)) :
    (A.resetThreshold : ℚ) ≤
      (7 / 48 - 121 / 10 ^ 15 : ℚ) * (Fintype.card Q : ℚ) ^ 3 +
        (linearQuadConst : ℚ) * (Fintype.card Q : ℚ) ^ 2 := by
  set n := Fintype.card Q
  have hNPos : 1 ≤ n := Fintype.card_pos
  by_cases hSmallN : n < 10 * linearEpsDen
  · have hPFNat : 6 * A.resetThreshold ≤ n ^ 3 - n := A.six_mul_resetThreshold_le_cube_sub hSync
    have hPFLeCube : A.resetThreshold ≤ n ^ 3 := by omega
    have hCubeLeQuad : n ^ 3 ≤ linearQuadConst * n ^ 2 := by
      have hNLeQuad : n ≤ linearQuadConst :=
        (le_of_lt hSmallN).trans ten_mul_linearEpsDen_le_linearQuadConst
      have hCubeEq : n ^ 3 = n * n ^ 2 := by ring
      rw [hCubeEq]
      exact Nat.mul_le_mul_right (n ^ 2) hNLeQuad
    have hCastLe : (A.resetThreshold : ℚ) ≤ (linearQuadConst : ℚ) * (n : ℚ) ^ 2 := by
      exact_mod_cast hPFLeCube.trans hCubeLeQuad
    have hCubicPos : (0 : ℚ) ≤ (7 / 48 - 121 / 10 ^ 15 : ℚ) * (n : ℚ) ^ 3 := by positivity
    linarith
  · have hEpsHigh : 10 * linearEpsDen ≤ n := not_lt.mp hSmallN
    have hStepsPos : 1 ≤ linearSteps := by unfold linearSteps; norm_num
    rcases A.exists_dyadic_stable_word_iterDouble hSync (n - 1) hStepsPos with
      ⟨v, hvLenRaw, hvCorankGe, hvStable⟩
    have hvLenFactor : v.length ≤ linearWordFactor * ((n - 1) + n) :=
      hvLenRaw.trans (Nat.mul_le_mul_right ((n - 1) + n) iterDouble_linearSteps_le)
    set corank := n - (A.image Finset.univ v).card
    have hScaleCorank : n ≤ linearScale * corank :=
      hLinearCorank.trans (Nat.mul_le_mul_left linearScale hvCorankGe)
    have hEpsScale : linearEpsDen = 2000 * linearScale := by
      unfold linearEpsDen linearScale; norm_num
    have hCorankEps : 100 * n ≤ linearEpsDen * corank := by
      calc 100 * n ≤ 2000 * n := by omega
        _ ≤ 2000 * (linearScale * corank) := Nat.mul_le_mul_left 2000 hScaleCorank
        _ = (2000 * linearScale) * corank := by ring
        _ = linearEpsDen * corank := by rw [← hEpsScale]
    have hEpsLow : 5000 ≤ linearEpsDen := by unfold linearEpsDen; norm_num
    set muRat : ℚ := 31 / (500 * (5 * 10 ^ 11))
    have hMuUpper : muRat ≤ 1 / 1600 := by dsimp [muRat]; norm_num
    have hNPosRat : (0 : ℚ) < (n : ℚ) := by positivity
    have hPayment :
        corank ≤ n / 2 →
          ∀ x : ℚ, 0 ≤ x → x ≤ 1 / 2 →
            muRat ≤ rationalSaving ((corank : ℚ) / (n : ℚ)) -
              prefixPay ((corank : ℚ) / (n : ℚ)) x := by
      intro hCLeHalf x hxNonneg hxHalf
      have hCLow : (1 / (5 * 10 ^ 11) : ℚ) ≤ (corank : ℚ) / (n : ℚ) := by
        rw [le_div_iff₀ hNPosRat]
        have hCast : (n : ℚ) ≤ (linearScale : ℚ) * (corank : ℚ) := by
          exact_mod_cast hScaleCorank
        have hLinVal : (linearScale : ℚ) = 5 * 10 ^ 11 := by unfold linearScale; norm_num
        rw [hLinVal] at hCast
        linarith
      have hCHigh : (corank : ℚ) / (n : ℚ) ≤ 1 / 2 := by
        rw [div_le_iff₀ hNPosRat]
        have hNat : 2 * corank ≤ n := by omega
        have hCast : 2 * (corank : ℚ) ≤ (n : ℚ) := by exact_mod_cast hNat
        linarith
      exact rationalSaving_sub_prefixPay_ge_linear_target hCLow hCHigh hxNonneg hxHalf
    set omegaCost := (linearSteps + 1) * (v.length + (n - 1)) + 1
    set theta : ℚ :=
      (1 / (linearSteps : ℚ) + 1 / (linearSteps : ℚ)) * ((linearEpsDen : ℚ) / 2)
    have hMain :
        (A.resetThreshold : ℚ) ≤
          (7 / 48 - muRat + 8 / (25 * (linearEpsDen : ℚ)) + theta) * (n : ℚ) ^ 3 +
            ((n : ℚ) + 1) * (omegaCost : ℚ) + 8 * (n : ℚ) ^ 2 :=
      A.resetThreshold_le_wordCap_saving hSC hSync v
        hStepsPos hStepsPos hEpsLow hEpsHigh hCorankEps hvStable hMuUpper hPayment
    have hCubicCoeff :
        (7 / 48 - muRat + 8 / (25 * (linearEpsDen : ℚ)) + theta) ≤
          (7 / 48 - 121 / 10 ^ 15 : ℚ) := by
      dsimp [muRat, theta]
      unfold linearEpsDen linearSteps
      norm_num
    have hCubicTerm :
        (7 / 48 - muRat + 8 / (25 * (linearEpsDen : ℚ)) + theta) * (n : ℚ) ^ 3 ≤
          (7 / 48 - 121 / 10 ^ 15 : ℚ) * (n : ℚ) ^ 3 :=
      mul_le_mul_of_nonneg_right hCubicCoeff (by positivity)
    have hOmegaNat : (n + 1) * omegaCost + 8 * n ^ 2 ≤ linearQuadConst * n ^ 2 :=
      omegaCost_le_linearQuadConst hNPos hvLenFactor
    have hOmegaRat :
        ((n : ℚ) + 1) * (omegaCost : ℚ) + 8 * (n : ℚ) ^ 2 ≤
          (linearQuadConst : ℚ) * (n : ℚ) ^ 2 := by
      exact_mod_cast hOmegaNat
    linarith

/-! ### Common-neighbor preimage lift and Branch B (initial corank ratio `< 61 / 250 = 0.244`) -/

/-- **Common-neighbor preimage lift** (Borisov, November 2026, `hexagon:2611.00932v1`,
`doi:10.5281/zenodo.24463928`): if `rightState ∈ mergeNeighbors baseLen leftState`,
pulling back the `time`-merge neighborhood of their common image state along the merging word
yields a set `liftSet` of common `(time + baseLen)`-merge neighbors of `leftState` and `rightState`
satisfying `minMergeDeg time ≤ liftSet.card + maxCorankAtLength baseLen`. -/
theorem Automaton.exists_commonNeighbor_preimage_lift {Q α : Type*}
    [Fintype Q] [DecidableEq Q] [Nonempty Q]
    (A : Automaton Q α) (time baseLen : ℕ) {leftState rightState : Q}
    (hMerged : rightState ∈ A.mergeNeighbors baseLen leftState) :
    ∃ liftSet : Finset Q,
      liftSet ⊆ A.mergeNeighbors (time + baseLen) leftState ∩
        A.mergeNeighbors (time + baseLen) rightState ∧
      A.minMergeDeg time ≤ liftSet.card + A.maxCorankAtLength baseLen := by
  rw [A.mem_mergeNeighbors] at hMerged
  rcases hMerged with ⟨_hNe, w, hwLen, hwEq⟩
  set target := A.eval leftState w
  set nbrs := A.mergeNeighbors time target
  set liftSet := A.preimage nbrs w
  refine ⟨liftSet, ?_, ?_⟩
  · intro p hp
    have hEvalIn : A.eval p w ∈ nbrs := (A.mem_preimage).mp hp
    dsimp [nbrs] at hEvalIn
    rw [A.mem_mergeNeighbors] at hEvalIn
    rcases hEvalIn with ⟨hTargetNe, uWord, huLen, huEq⟩
    rw [Finset.mem_inter, A.mem_mergeNeighbors, A.mem_mergeNeighbors]
    refine ⟨⟨?_, w ++ uWord, ?_, ?_⟩, ⟨?_, w ++ uWord, ?_, ?_⟩⟩
    · intro hEq
      exact hTargetNe (by dsimp [target]; rw [hEq])
    · rw [List.length_append]; omega
    · rw [A.eval_append, A.eval_append]; exact huEq
    · intro hEq
      apply hTargetNe
      rw [hwEq, hEq]
    · rw [List.length_append]; omega
    · rw [A.eval_append, A.eval_append, ← hwEq]; exact huEq
  · set img := A.image Finset.univ w
    have hSplit : nbrs.card = (nbrs ∩ img).card + (nbrs \ img).card :=
      (Finset.card_inter_add_card_sdiff nbrs img).symm
    have hInterLe : (nbrs ∩ img).card ≤ liftSet.card :=
      A.card_inter_image_univ_le_card_preimage nbrs w
    have hSdiffLe : (nbrs \ img).card ≤ A.maxCorankAtLength baseLen := by
      have hSubCompl : nbrs \ img ⊆ Finset.univ \ img :=
        Finset.sdiff_subset_sdiff (Finset.subset_univ nbrs) (Finset.Subset.refl img)
      have hComplEq : (Finset.univ \ img).card = Fintype.card Q - img.card := by
        rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ]
      exact (Finset.card_le_card hSubCompl).trans
        ((le_of_eq hComplEq).trans (A.corank_le_maxCorankAtLength hwLen))
    have hMinLe : A.minMergeDeg time ≤ nbrs.card := A.minMergeDeg_le_mergeDeg time target
    omega

/-- Bernoulli's inequality over `ℚ` for nonnegative increments. -/
lemma bernoulli_pow_ge_rat {rate : ℚ} (hNonneg : 0 ≤ rate) (steps : ℕ) :
    1 + (steps : ℚ) * rate ≤ (1 + rate) ^ steps := by
  induction steps with
  | zero => simp
  | succ prev ih =>
      push_cast
      rw [pow_succ]
      have hOneAddNonneg : 0 ≤ 1 + rate := by linarith
      have hMul := mul_le_mul_of_nonneg_right ih hOneAddNonneg
      have hSqNonneg : 0 ≤ (prev : ℚ) * rate ^ 2 := by positivity
      nlinarith

/-- State-count threshold `800 * linearScale^2 = 2 * 10^{27}` for Branch B asymptotic analysis. -/
def bandThreshold : ℕ := 800 * linearScale ^ 2

lemma ten_thousand_le_bandThreshold : 10000 ≤ bandThreshold := by
  unfold bandThreshold linearScale
  norm_num

/-- Geometric-ratio degree regularization (parametric in `scale ≥ 1` so tactics never evaluate
exponential powers of closed `10^{12}` numerals): when `scale * D(n - 1) ≤ n`,
`800 * scale^2 ≤ n`, and some corank gap exceeds `n^2 / scale`, there exists a length
`regLen ∈ [scale * (n - 1), n^2 / scale]` satisfying
`9 * maxMergeDeg regLen ≤ 20 * minMergeDeg regLen` and `1 ≤ maxMergeDeg regLen`. -/
lemma Automaton.exists_regular_merge_scale {Q α : Type*}
    [Fintype Q] [DecidableEq Q] [Nonempty Q]
    (A : Automaton Q α) (hSC : A.IsStronglyConnected) (hSync : A.IsSynchronizing)
    {scale : ℕ} (hTPos : 1 ≤ scale)
    (hNGeBand : 800 * scale ^ 2 ≤ Fintype.card Q)
    (hSubLinear : scale * A.maxCorankAtLength (Fintype.card Q - 1) ≤ Fintype.card Q)
    {rWitness : ℕ} (hrWitness : rWitness + 1 < Fintype.card Q)
    (hGapGt : Fintype.card Q ^ 2 / scale < A.corankGap rWitness) :
    ∃ regLen : ℕ,
      scale * (Fintype.card Q - 1) ≤ regLen ∧
      regLen ≤ Fintype.card Q ^ 2 / scale ∧
      9 * A.maxMergeDeg regLen ≤ 20 * A.minMergeDeg regLen ∧
      1 ≤ A.maxMergeDeg regLen := by
  set n := Fintype.card Q
  have hNPos : 1 ≤ n := Fintype.card_pos
  set initTime := (19 * n ^ 2) / (20 * scale) + 1
  set regSteps := 19 * scale
  let scaleSeq : ℕ → ℕ := fun j => initTime + j * (n - 1)
  have hZeroEq : scaleSeq 0 = initTime := by dsimp [scaleSeq]; ring
  have hInitLower : scale * (n - 1) ≤ initTime := by
    have hMul : (20 * scale) * (scale * (n - 1)) ≤ 19 * n ^ 2 := by
      have hSq : 20 * scale ^ 2 * n ≤ 19 * n ^ 2 := by
        have hCoeff : 20 * scale ^ 2 ≤ 19 * n := by
          calc 20 * scale ^ 2 ≤ 800 * scale ^ 2 :=
                Nat.mul_le_mul_right _ (by decide)
            _ ≤ n := hNGeBand
            _ ≤ 19 * n := Nat.le_mul_of_pos_left n (by decide)
        calc 20 * scale ^ 2 * n ≤ (19 * n) * n := Nat.mul_le_mul_right n hCoeff
          _ = 19 * n ^ 2 := by ring
      have hSubLe : (20 * scale) * (scale * (n - 1)) ≤ 20 * scale ^ 2 * n := by
        have hSub : n - 1 ≤ n := Nat.sub_le n 1
        have hEq : (20 * scale) * (scale * (n - 1)) =
            (20 * scale ^ 2) * (n - 1) := by ring
        rw [hEq]
        exact Nat.mul_le_mul_left (20 * scale ^ 2) hSub
      exact hSubLe.trans hSq
    have hDiv : scale * (n - 1) ≤ (19 * n ^ 2) / (20 * scale) :=
      (Nat.le_div_iff_mul_le (by omega : 0 < 20 * scale)).mpr (by
        simpa [mul_comm] using hMul)
    dsimp [initTime]
    omega
  have hTopUpper : scaleSeq regSteps ≤ n ^ 2 / scale := by
    dsimp [scaleSeq, initTime, regSteps]
    rw [Nat.le_div_iff_mul_le (by omega : 0 < scale)]
    have hDivMul : ((19 * n ^ 2) / (20 * scale)) * (20 * scale) ≤ 19 * n ^ 2 :=
      Nat.div_mul_le_self (19 * n ^ 2) (20 * scale)
    have hStepBound : 20 * (scale + 19 * scale ^ 2 * (n - 1)) ≤ n ^ 2 := by
      have hSub : n - 1 ≤ n := Nat.sub_le n 1
      have hA : 380 * scale ^ 2 * (n - 1) ≤ 380 * scale ^ 2 * n :=
        Nat.mul_le_mul_left _ hSub
      have hB : 20 * scale ≤ 20 * scale ^ 2 * n := by
        have hOne : 1 ≤ scale * n := Nat.mul_le_mul hTPos hNPos
        calc 20 * scale = 20 * scale * 1 := (mul_one _).symm
          _ ≤ 20 * scale * (scale * n) := Nat.mul_le_mul_left _ hOne
          _ = 20 * scale ^ 2 * n := by ring
      calc 20 * (scale + 19 * scale ^ 2 * (n - 1))
          = 20 * scale + 380 * scale ^ 2 * (n - 1) := by ring
        _ ≤ 20 * scale ^ 2 * n + 380 * scale ^ 2 * n := add_le_add hB hA
        _ = (400 * scale ^ 2) * n := by ring
        _ ≤ (800 * scale ^ 2) * n :=
            Nat.mul_le_mul_right n (Nat.mul_le_mul_right _ (by decide))
        _ ≤ n * n := Nat.mul_le_mul_right n hNGeBand
        _ = n ^ 2 := (sq n).symm
    have hMulTwenty :
        20 * ((((19 * n ^ 2) / (20 * scale) + 1) + 19 * scale * (n - 1)) *
          scale) ≤ 20 * n ^ 2 := by
      calc 20 * ((((19 * n ^ 2) / (20 * scale) + 1) + 19 * scale * (n - 1)) *
              scale)
          = ((19 * n ^ 2) / (20 * scale)) * (20 * scale) +
              20 * (scale + 19 * scale ^ 2 * (n - 1)) := by ring
        _ ≤ 19 * n ^ 2 + n ^ 2 := add_le_add hDivMul hStepBound
        _ = 20 * n ^ 2 := by ring
    exact Nat.le_of_mul_le_mul_left hMulTwenty (by decide : 0 < 20)
  have hSeqMono : ∀ j ≤ regSteps, scaleSeq j ≤ scaleSeq regSteps := by
    intro j hj
    dsimp [scaleSeq]
    exact Nat.add_le_add_left (Nat.mul_le_mul_right (n - 1) hj) initTime
  have hInitMaxDeg : 19 * n < 10 * scale * A.maxMergeDeg initTime := by
    have hTwoInitGt : 19 * n ^ 2 < 20 * scale * initTime := by
      dsimp [initTime]
      rw [Nat.mul_add, Nat.mul_one]
      have hMod := Nat.div_add_mod (19 * n ^ 2) (20 * scale)
      have hRem := Nat.mod_lt (19 * n ^ 2) (by omega : 0 < 20 * scale)
      omega
    have hInitLeTop : initTime ≤ n ^ 2 / scale := by
      rw [← hZeroEq]
      exact (hSeqMono 0 (Nat.zero_le _)).trans hTopUpper
    have hInitLtGap : initTime < A.corankGap rWitness := lt_of_le_of_lt hInitLeTop hGapGt
    have hTwoTime := A.two_mul_time_le_sum_mergeDeg hSync hrWitness hInitLtGap
    have hSumLe : ∑ q : Q, A.mergeDeg initTime q ≤ n * A.maxMergeDeg initTime := by
      have hLe := Finset.sum_le_card_nsmul Finset.univ (A.mergeDeg initTime)
        (A.maxMergeDeg initTime) (fun q _ => A.mergeDeg_le_maxMergeDeg initTime q)
      simpa [smul_eq_mul, n] using hLe
    have hComb : 2 * initTime ≤ n * A.maxMergeDeg initTime := hTwoTime.trans hSumLe
    have hMul : 20 * scale * initTime ≤ n * (10 * scale * A.maxMergeDeg initTime) := by
      calc 20 * scale * initTime = (10 * scale) * (2 * initTime) := by ring
        _ ≤ (10 * scale) * (n * A.maxMergeDeg initTime) :=
            Nat.mul_le_mul_left (10 * scale) hComb
        _ = n * (10 * scale * A.maxMergeDeg initTime) := by ring
    have hStrict : n * (19 * n) < n * (10 * scale * A.maxMergeDeg initTime) := by
      calc n * (19 * n) = 19 * n ^ 2 := by ring
        _ < 20 * scale * initTime := hTwoInitGt
        _ ≤ n * (10 * scale * A.maxMergeDeg initTime) := hMul
    exact Nat.lt_of_mul_lt_mul_left hStrict
  have hInitDegPos : 1 ≤ A.maxMergeDeg initTime := by
    by_contra hZero
    have hEqZ : A.maxMergeDeg initTime = 0 := by omega
    rw [hEqZ, mul_zero] at hInitMaxDeg
    omega
  by_contra hNoReg
  have hFailAll : ∀ j ≤ regSteps, 20 * A.minMergeDeg (scaleSeq j) < 9 * A.maxMergeDeg (scaleSeq j) := by
    intro j hj
    by_contra hGe
    have hReg : 9 * A.maxMergeDeg (scaleSeq j) ≤ 20 * A.minMergeDeg (scaleSeq j) := not_lt.mp hGe
    have hLowerJ : scale * (n - 1) ≤ scaleSeq j := by dsimp [scaleSeq]; omega
    have hUpperJ : scaleSeq j ≤ n ^ 2 / scale := (hSeqMono j hj).trans hTopUpper
    have hDegPosJ : 1 ≤ A.maxMergeDeg (scaleSeq j) :=
      hInitDegPos.trans (A.maxMergeDeg_mono (by dsimp [scaleSeq]; omega : initTime ≤ scaleSeq j))
    exact hNoReg ⟨scaleSeq j, hLowerJ, hUpperJ, hReg, hDegPosJ⟩
  have hRatioStep : ∀ j < regSteps,
      20 * A.maxMergeDeg (scaleSeq j) < 19 * A.maxMergeDeg (scaleSeq (j + 1)) := by
    intro j hj
    have hRawTr :
        A.maxMergeDeg (scaleSeq j) ≤
          A.maxCorankAtLength (n - 1) + A.minMergeDeg (scaleSeq j + (n - 1)) :=
      A.maxMergeDeg_le_shortCorank_add_minMergeDeg hSC (scaleSeq j)
    have hEqNext : scaleSeq j + (n - 1) = scaleSeq (j + 1) := by dsimp [scaleSeq]; ring
    rw [hEqNext] at hRawTr
    have hShortSmall : 19 * A.maxCorankAtLength (n - 1) < 10 * A.maxMergeDeg (scaleSeq j) := by
      have hMonoJ := A.maxMergeDeg_mono (by dsimp [scaleSeq]; omega : initTime ≤ scaleSeq j)
      have hSubMul : 19 * (scale * A.maxCorankAtLength (n - 1)) ≤ 19 * n :=
        Nat.mul_le_mul_left 19 hSubLinear
      have hLtT : scale * (19 * A.maxCorankAtLength (n - 1)) <
          scale * (10 * A.maxMergeDeg (scaleSeq j)) := by
        calc scale * (19 * A.maxCorankAtLength (n - 1))
            = 19 * (scale * A.maxCorankAtLength (n - 1)) := by ring
          _ ≤ 19 * n := hSubMul
          _ < 10 * scale * A.maxMergeDeg initTime := hInitMaxDeg
          _ ≤ 10 * scale * A.maxMergeDeg (scaleSeq j) :=
              Nat.mul_le_mul_left (10 * scale) hMonoJ
          _ = scale * (10 * A.maxMergeDeg (scaleSeq j)) := by ring
      exact Nat.lt_of_mul_lt_mul_left hLtT
    have hFailNext := hFailAll (j + 1) (by omega)
    omega
  have hGeomGrowth : ∀ k ≤ regSteps,
      ((20 / 19 : ℚ) ^ k) * (A.maxMergeDeg (scaleSeq 0) : ℚ) ≤
        (A.maxMergeDeg (scaleSeq k) : ℚ) := by
    intro k hk
    induction k with
    | zero => simp
    | succ prev ih =>
        have hPrevLe : ((20 / 19 : ℚ) ^ prev) * (A.maxMergeDeg (scaleSeq 0) : ℚ) ≤
            (A.maxMergeDeg (scaleSeq prev) : ℚ) := ih (by omega)
        have hStepNat := le_of_lt (hRatioStep prev (by omega))
        have hStepCast : (20 : ℚ) * (A.maxMergeDeg (scaleSeq prev) : ℚ) ≤
            19 * (A.maxMergeDeg (scaleSeq (prev + 1)) : ℚ) := by exact_mod_cast hStepNat
        have hStepRat : (20 / 19 : ℚ) * (A.maxMergeDeg (scaleSeq prev) : ℚ) ≤
            (A.maxMergeDeg (scaleSeq (prev + 1)) : ℚ) := by linarith
        rw [pow_succ, mul_comm ((20 / 19 : ℚ) ^ prev) (20 / 19 : ℚ), mul_assoc]
        exact (mul_le_mul_of_nonneg_left hPrevLe (by norm_num)).trans hStepRat
  have hAtTop := hGeomGrowth regSteps le_rfl
  have hBern : (1 + (scale : ℚ)) ≤ (20 / 19 : ℚ) ^ regSteps := by
    have hEqRate : (20 / 19 : ℚ) = 1 + 1 / 19 := by norm_num
    rw [hEqRate]
    have hB := bernoulli_pow_ge_rat (by norm_num : (0 : ℚ) ≤ 1 / 19) regSteps
    have hSimp : (regSteps : ℚ) * (1 / 19 : ℚ) = (scale : ℚ) := by
      dsimp [regSteps]; push_cast; ring
    linarith
  have hInitRatGt : (n : ℚ) < (scale : ℚ) * (A.maxMergeDeg (scaleSeq 0) : ℚ) := by
    rw [hZeroEq]
    have hNat : 10 * n < 10 * (scale * A.maxMergeDeg initTime) := by
      calc 10 * n ≤ 19 * n := Nat.mul_le_mul_right n (by decide)
        _ < 10 * scale * A.maxMergeDeg initTime := hInitMaxDeg
        _ = 10 * (scale * A.maxMergeDeg initTime) := by ring
    have hCast : (10 : ℚ) * (n : ℚ) < 10 * ((scale : ℚ) * (A.maxMergeDeg initTime : ℚ)) := by
      exact_mod_cast hNat
    linarith
  have hTopLeCard : (A.maxMergeDeg (scaleSeq regSteps) : ℚ) ≤ (n : ℚ) := by
    exact_mod_cast A.maxMergeDeg_le_card (scaleSeq regSteps)
  have hDirectGrowth :
      (1 + (scale : ℚ)) * (A.maxMergeDeg (scaleSeq 0) : ℚ) ≤
        (A.maxMergeDeg (scaleSeq regSteps) : ℚ) :=
    (mul_le_mul_of_nonneg_right hBern (by positivity)).trans hAtTop
  clear hGeomGrowth hAtTop hBern
  have hDegZeroPos : (1 : ℚ) ≤ (A.maxMergeDeg (scaleSeq 0) : ℚ) := by
    rw [hZeroEq]
    exact_mod_cast hInitDegPos
  linarith

/-- **Extended `(61 / 250)` near-bijective band corank-gap bound**: when `bandThreshold ≤ n`,
`linearScale * D(n - 1) ≤ n`, and `250 * D(n^2 / linearScale) < 61 * n` (initial corank ratio
`< 0.244`, extending the `< 0.232` band), every corank index `r ∈ [n / 2, (501 * n) / 1000)`
satisfies `corankGap r ≤ (1246 * n^2) / 10000 + 1`. -/
theorem Automaton.corankGap_le_nearBijective_band {Q α : Type*}
    [Fintype Q] [DecidableEq Q] [Nonempty Q]
    (A : Automaton Q α) (hSC : A.IsStronglyConnected) (hSync : A.IsSynchronizing)
    (hLargeN : bandThreshold ≤ Fintype.card Q)
    (hSubLinear : linearScale * A.maxCorankAtLength (Fintype.card Q - 1) ≤ Fintype.card Q)
    (hSmallBand : 250 * A.maxCorankAtLength (Fintype.card Q ^ 2 / linearScale) <
      61 * Fintype.card Q)
    {r : ℕ} (hrLow : Fintype.card Q / 2 ≤ r) (hrHigh : r < (501 * Fintype.card Q) / 1000) :
    A.corankGap r ≤ (1246 * Fintype.card Q ^ 2) / 10000 + 1 := by
  set n := Fintype.card Q
  have hNGeTenThousand : 10000 ≤ n := ten_thousand_le_bandThreshold.trans hLargeN
  have _ := hrLow
  have hrLtPred : r + 1 < n := by omega
  by_contra hGtCap
  have hGapGe : (1246 * n ^ 2) / 10000 + 2 ≤ A.corankGap r := by omega
  have hGapGtScale : n ^ 2 / linearScale < A.corankGap r := by
    have hDivLe : n ^ 2 / linearScale ≤ (1246 * n ^ 2) / 10000 := by
      have hA : n ^ 2 / linearScale ≤ n ^ 2 / 10000 :=
        Nat.div_le_div_left (by unfold linearScale; norm_num : 10000 ≤ linearScale) (by decide)
      exact hA.trans (Nat.div_le_div_right (Nat.le_mul_of_pos_left (n ^ 2) (by decide)))
    omega
  rcases A.exists_regular_merge_scale hSC hSync
      (by unfold linearScale; norm_num : 1 ≤ linearScale) hLargeN hSubLinear
      hrLtPred hGapGtScale with
    ⟨regLen, hRegLowRaw, hRegHighRaw, hRegRatio, hRegDegPos⟩
  have hRegLow : linearScale * (n - 1) ≤ regLen := hRegLowRaw
  have hRegHigh : regLen ≤ n ^ 2 / linearScale := hRegHighRaw
  set calmStart := (1242 * n ^ 2) / 10000
  let calmSeq : ℕ → ℕ := fun k => calmStart + k * (2 * regLen)
  have hCalmMono : ∀ k : ℕ, calmSeq k ≤ calmSeq (k + 1) := by
    intro k
    dsimp [calmSeq]
    exact Nat.add_le_add_left (Nat.mul_le_mul_right (2 * regLen) (Nat.le_succ k)) calmStart
  rcases exists_calm_step
    (seq := fun k => A.maxMergeDeg (calmSeq k))
    (cap := n)
    (fun k => A.maxMergeDeg_mono (hCalmMono k))
    (fun k => A.maxMergeDeg_le_card (calmSeq k))
    (by decide : 1 ≤ 10000) 0 1 with ⟨idx, hIdxLt, hCalmDiff⟩
  simp only [zero_add, mul_one] at hCalmDiff
  set tOut := calmSeq idx
  set tMid := tOut + (n - 1)
  have hCalmSucc : calmSeq (idx + 1) = tOut + 2 * regLen := by
    dsimp [tOut, calmSeq]
    ring
  have hShortLeReg : n - 1 ≤ regLen := by
    have hOneMul : 1 * (n - 1) ≤ linearScale * (n - 1) :=
      Nat.mul_le_mul_right (n - 1) (by unfold linearScale; norm_num)
    simpa using hOneMul.trans hRegLow
  have hMidPlusRegLe : tMid + regLen ≤ calmSeq (idx + 1) := by
    rw [hCalmSucc]
    dsimp [tMid]
    omega
  have hCalmEndLtGap : calmSeq (idx + 1) < A.corankGap r := by
    have hIdxSuccLe : calmSeq (idx + 1) ≤ calmStart + 20000 * regLen := by
      dsimp [calmSeq]
      have hMulIdx : (idx + 1) * (2 * regLen) ≤ 20000 * regLen := by
        calc (idx + 1) * (2 * regLen) = (2 * (idx + 1)) * regLen := by ring
          _ ≤ 20000 * regLen := Nat.mul_le_mul_right regLen (by omega)
      exact Nat.add_le_add_left hMulIdx calmStart
    have hRegSmall : 20000 * regLen ≤ (n ^ 2) / 10000 := by
      have hMul : 20000 * (n ^ 2 / linearScale) ≤ (n ^ 2) / 10000 := by
        rw [Nat.le_div_iff_mul_le (by decide : 0 < 10000)]
        have hFactor : 200000000 ≤ linearScale := by unfold linearScale; norm_num
        calc (20000 * (n ^ 2 / linearScale)) * 10000
            = 200000000 * (n ^ 2 / linearScale) := by ring
          _ ≤ linearScale * (n ^ 2 / linearScale) := Nat.mul_le_mul_right _ hFactor
          _ ≤ n ^ 2 := Nat.mul_div_le (n ^ 2) linearScale
      exact (Nat.mul_le_mul_left 20000 hRegHigh).trans hMul
    have hSumDiv : (1242 * n ^ 2) / 10000 + (n ^ 2) / 10000 ≤ (1246 * n ^ 2) / 10000 := by
      rw [Nat.le_div_iff_mul_le (by decide : 0 < 10000)]
      have hA := Nat.div_mul_le_self (1242 * n ^ 2) 10000
      have hB := Nat.div_mul_le_self (n ^ 2) 10000
      calc ((1242 * n ^ 2) / 10000 + (n ^ 2) / 10000) * 10000
          = ((1242 * n ^ 2) / 10000) * 10000 + ((n ^ 2) / 10000) * 10000 := Nat.add_mul _ _ 10000
        _ ≤ 1242 * n ^ 2 + n ^ 2 := add_le_add hA hB
        _ ≤ 1246 * n ^ 2 := by omega
    dsimp [calmStart] at hIdxSuccLe
    omega
  have hTOutLtGap : tOut < A.corankGap r :=
    lt_of_le_of_lt (by rw [hCalmSucc]; omega : tOut ≤ calmSeq (idx + 1)) hCalmEndLtGap
  have hTMidRegLtGap : tMid + regLen < A.corankGap r :=
    lt_of_le_of_lt hMidPlusRegLe hCalmEndLtGap
  have hTransport :
      A.maxMergeDeg tOut ≤ A.maxCorankAtLength (n - 1) + A.minMergeDeg tMid :=
    A.maxMergeDeg_le_shortCorank_add_minMergeDeg hSC tOut
  -- 1. Lower bound `2478 * n ≤ 10000 * minMergeDeg tMid`.
  have hRMul : 1000 * r ≤ 501 * n := by
    calc 1000 * r ≤ 1000 * ((501 * n) / 1000) := Nat.mul_le_mul_left 1000 (le_of_lt hrHigh)
      _ ≤ 501 * n := Nat.mul_div_le (501 * n) 1000
  have hMinMidLower : 2478 * n ≤ 10000 * A.minMergeDeg tMid := by
    have hTimeLe := (A.minMergeDeg_and_time_le_maxMergeDeg hSync hrLtPred hTOutLtGap).2
    have hStartLe : calmStart ≤ tOut := by dsimp [tOut, calmSeq]; omega
    have hTenThousandTime : 1242 * n ^ 2 ≤ 10000 * tOut + 10000 := by
      have hMod := Nat.div_add_mod (1242 * n ^ 2) 10000
      have hRem := Nat.mod_lt (1242 * n ^ 2) (by decide : 0 < 10000)
      dsimp [calmStart] at hStartLe
      omega
    have hRMaxDeg : 1000 * tOut ≤ (501 * n) * A.maxMergeDeg tOut := by
      calc 1000 * tOut ≤ 1000 * (r * A.maxMergeDeg tOut) := Nat.mul_le_mul_left 1000 hTimeLe
        _ = (1000 * r) * A.maxMergeDeg tOut := by ring
        _ ≤ (501 * n) * A.maxMergeDeg tOut := Nat.mul_le_mul_right _ hRMul
    have hShortBound : 5010000 * A.maxCorankAtLength (n - 1) ≤ n := by
      have hCoeff : 5010000 ≤ linearScale := by unfold linearScale; norm_num
      exact (Nat.mul_le_mul_right _ hCoeff).trans hSubLinear
    have hShortProd : (501 * n) * (10000 * A.maxCorankAtLength (n - 1)) ≤ n ^ 2 := by
      calc (501 * n) * (10000 * A.maxCorankAtLength (n - 1))
          = n * (5010000 * A.maxCorankAtLength (n - 1)) := by ring
        _ ≤ n * n := Nat.mul_le_mul_left n hShortBound
        _ = n ^ 2 := (sq n).symm
    have hNSqLarge : 10000000 ≤ n ^ 2 := by
      calc 10000000 ≤ 10000 * 10000 := by decide
        _ ≤ n * n := Nat.mul_le_mul hNGeTenThousand hNGeTenThousand
        _ = n ^ 2 := (sq n).symm
    have hScaled :
        1242000 * n ^ 2 ≤
          10000000 + n ^ 2 + (501 * n) * (10000 * A.minMergeDeg tMid) := by
      have hTrMul : (501 * n) * (10000 * A.maxMergeDeg tOut) ≤
          (501 * n) * (10000 * A.maxCorankAtLength (n - 1)) +
            (501 * n) * (10000 * A.minMergeDeg tMid) := by
        calc (501 * n) * (10000 * A.maxMergeDeg tOut)
            = (501 * n * 10000) * A.maxMergeDeg tOut := by ring
          _ ≤ (501 * n * 10000) * (A.maxCorankAtLength (n - 1) + A.minMergeDeg tMid) :=
              Nat.mul_le_mul_left _ hTransport
          _ = _ := by ring
      have hTimeMul : 1242000 * n ^ 2 ≤ 10000000 + (501 * n) * (10000 * A.maxMergeDeg tOut) := by
        have hMulTenThousand := Nat.mul_le_mul_left 1000 hTenThousandTime
        have hMulMaxDeg := Nat.mul_le_mul_left 10000 hRMaxDeg
        have hIdL : 1000 * (10000 * tOut + 10000) = 10000000 + 10000 * (1000 * tOut) := by ring
        have hIdR : 10000 * ((501 * n) * A.maxMergeDeg tOut) =
            (501 * n) * (10000 * A.maxMergeDeg tOut) := by ring
        omega
      omega
    have hTargetMul : (501 * n) * (2478 * n) ≤ (501 * n) * (10000 * A.minMergeDeg tMid) := by
      have hId : (501 * n) * (2478 * n) = 1241478 * n ^ 2 := by ring
      rw [hId]
      omega
    exact Nat.le_of_mul_le_mul_left hTargetMul (by omega : 0 < 501 * n)
  -- 2. Upper bound `2000 * maxMergeDeg (tMid + regLen) ≤ 2001 * minMergeDeg tMid`.
  have hMaxMidRegUpper : 2000 * A.maxMergeDeg (tMid + regLen) ≤ 2001 * A.minMergeDeg tMid := by
    have hMonoEnd : A.maxMergeDeg (tMid + regLen) ≤ A.maxMergeDeg (calmSeq (idx + 1)) :=
      A.maxMergeDeg_mono hMidPlusRegLe
    have hCalmFold : A.maxMergeDeg (calmSeq (idx + 1)) - A.maxMergeDeg tOut ≤ n / 10000 :=
      hCalmDiff
    have hUpperSum :
        A.maxMergeDeg (tMid + regLen) ≤
          A.minMergeDeg tMid + A.maxCorankAtLength (n - 1) + n / 10000 := by
      omega
    have hShortSmall : 20000000 * A.maxCorankAtLength (n - 1) ≤ n := by
      have hCoeff : 20000000 ≤ linearScale := by unfold linearScale; norm_num
      exact (Nat.mul_le_mul_right _ hCoeff).trans hSubLinear
    have hDivSmall : 20000000 * (n / 10000) ≤ 2000 * n := by
      calc 20000000 * (n / 10000) = 2000 * (10000 * (n / 10000)) := by ring
        _ ≤ 2000 * n := Nat.mul_le_mul_left 2000 (Nat.mul_div_le n 10000)
    have hScaled : 10000 * (2000 * A.maxMergeDeg (tMid + regLen)) ≤
        10000 * (2001 * A.minMergeDeg tMid) := by
      have hM := Nat.mul_le_mul_left 20000000 hUpperSum
      omega
    exact Nat.le_of_mul_le_mul_left hScaled (by decide : 0 < 10000)
  -- 3. Preimage slack `19 * minMergeDeg tMid ≤ 1239 * (minMergeDeg tMid - maxCorankAtLength regLen)`.
  have hPreimageSlack :
      19 * A.minMergeDeg tMid ≤
        1239 * (A.minMergeDeg tMid - A.maxCorankAtLength regLen) := by
    have hCorankRegLe : 250 * A.maxCorankAtLength regLen ≤ 61 * n :=
      le_of_lt (lt_of_le_of_lt (Nat.mul_le_mul_left 250 (A.maxCorankAtLength_mono hRegHigh))
        hSmallBand)
    have hScaledReg : 10000 * (1239 * A.maxCorankAtLength regLen) ≤
        10000 * (1220 * A.minMergeDeg tMid) := by
      calc 10000 * (1239 * A.maxCorankAtLength regLen)
          = 49560 * (250 * A.maxCorankAtLength regLen) := by ring
        _ ≤ 49560 * (61 * n) := Nat.mul_le_mul_left 49560 hCorankRegLe
        _ = 1220 * (2478 * n) := by ring
        _ ≤ 1220 * (10000 * A.minMergeDeg tMid) := Nat.mul_le_mul_left 1220 hMinMidLower
        _ = 10000 * (1220 * A.minMergeDeg tMid) := by ring
    have hRegVsMin : 1239 * A.maxCorankAtLength regLen ≤ 1220 * A.minMergeDeg tMid :=
      Nat.le_of_mul_le_mul_left hScaledReg (by decide : 0 < 10000)
    omega
  -- 4. Bipartite + internal complement degree count on `(tMid + regLen)`-independent set `indepSet`.
  rcases A.exists_mergeIndependent_of_lt_corankGap hSync hrLtPred hTMidRegLtGap with
    ⟨indepSet, hIndepCard, hIndepFull⟩
  set complSet := Finset.univ \ indepSet
  have hComplCard : complSet.card = r := by
    dsimp [complSet]
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, hIndepCard]
    omega
  set adjCompl := complSet.filter (fun y => (A.mergeNeighbors regLen y ∩ indepSet).Nonempty)
  have hAdjSubCompl : adjCompl ⊆ complSet := Finset.filter_subset _ complSet
  have hAdjLower : 9 * indepSet.card ≤ 20 * adjCompl.card := by
    have hIndepReg : A.IsMergeIndependent regLen indepSet :=
      A.isMergeIndependent_mono (Nat.le_add_left regLen tMid) hIndepFull
    have hSubAdj : ∀ u ∈ indepSet, A.mergeNeighbors regLen u ⊆ adjCompl := by
      intro u hu y hy
      have hyCompl : y ∈ complSet := A.indep_mergeNeighbors_subset_compl hIndepReg u hu hy
      rw [Finset.mem_filter]
      refine ⟨hyCompl, ⟨u, Finset.mem_inter.mpr ⟨?_, hu⟩⟩⟩
      rwa [A.mem_mergeNeighbors_symm]
    have hBipAdj := A.sum_mergeDeg_indep_le_sum_inter regLen hSubAdj
    have hSumMin : indepSet.card * A.minMergeDeg regLen ≤
        ∑ u ∈ indepSet, A.mergeDeg regLen u := by
      have hGe := Finset.card_nsmul_le_sum indepSet (A.mergeDeg regLen) (A.minMergeDeg regLen)
        (fun u _ => A.minMergeDeg_le_mergeDeg regLen u)
      simpa [smul_eq_mul] using hGe
    have hSumAdjMax : ∑ y ∈ adjCompl, (A.mergeNeighbors regLen y ∩ indepSet).card ≤
        adjCompl.card * A.maxMergeDeg regLen := by
      calc ∑ y ∈ adjCompl, (A.mergeNeighbors regLen y ∩ indepSet).card
          ≤ ∑ y ∈ adjCompl, A.mergeDeg regLen y :=
            Finset.sum_le_sum (fun _ _ => Finset.card_le_card Finset.inter_subset_left)
        _ ≤ adjCompl.card * A.maxMergeDeg regLen := by
            have hLe := Finset.sum_le_card_nsmul adjCompl (A.mergeDeg regLen)
              (A.maxMergeDeg regLen) (fun y _ => A.mergeDeg_le_maxMergeDeg regLen y)
            simpa [smul_eq_mul] using hLe
    have hChain : indepSet.card * A.minMergeDeg regLen ≤
        adjCompl.card * A.maxMergeDeg regLen :=
      hSumMin.trans ((le_of_eq hBipAdj).trans hSumAdjMax)
    have hMul := Nat.mul_le_mul_left 20 hChain
    have hRegMul : indepSet.card * (9 * A.maxMergeDeg regLen) ≤
        indepSet.card * (20 * A.minMergeDeg regLen) :=
      Nat.mul_le_mul_left indepSet.card hRegRatio
    have hTarget : (9 * indepSet.card) * A.maxMergeDeg regLen ≤
        (20 * adjCompl.card) * A.maxMergeDeg regLen := by
      calc (9 * indepSet.card) * A.maxMergeDeg regLen
          = indepSet.card * (9 * A.maxMergeDeg regLen) := by ring
        _ ≤ indepSet.card * (20 * A.minMergeDeg regLen) := hRegMul
        _ = 20 * (indepSet.card * A.minMergeDeg regLen) := by ring
        _ ≤ 20 * (adjCompl.card * A.maxMergeDeg regLen) := hMul
        _ = (20 * adjCompl.card) * A.maxMergeDeg regLen := by ring
    exact Nat.le_of_mul_le_mul_right hTarget hRegDegPos
  have hInternalEach : ∀ y ∈ adjCompl,
      A.minMergeDeg tMid - A.maxCorankAtLength regLen ≤
        (A.mergeNeighbors (tMid + regLen) y ∩ complSet).card := by
    intro y hy
    rcases (Finset.mem_filter.mp hy).2 with ⟨uWitness, huMem⟩
    rcases Finset.mem_inter.mp huMem with ⟨huInNbrs, huInIndep⟩
    rcases A.exists_commonNeighbor_preimage_lift tMid regLen huInNbrs with
      ⟨liftSet, hLiftSub, hLiftCard⟩
    have hLiftSubCompl : liftSet ⊆ A.mergeNeighbors (tMid + regLen) y ∩ complSet := by
      intro p hp
      rcases Finset.mem_inter.mp (hLiftSub hp) with ⟨hpY, hpU⟩
      exact Finset.mem_inter.mpr
        ⟨hpY, A.indep_mergeNeighbors_subset_compl hIndepFull uWitness huInIndep hpU⟩
    have hCardLe := Finset.card_le_card hLiftSubCompl
    omega
  have hCrossSum :
      indepSet.card * A.minMergeDeg tMid ≤
        ∑ x ∈ complSet, (A.mergeNeighbors (tMid + regLen) x ∩ indepSet).card := by
    have hBipFull := A.sum_mergeDeg_indep_le_sum_inter (tMid + regLen)
      (A.indep_mergeNeighbors_subset_compl hIndepFull)
    rw [← hBipFull]
    calc indepSet.card * A.minMergeDeg tMid
        ≤ ∑ u ∈ indepSet, A.mergeDeg tMid u := by
            have hGe := Finset.card_nsmul_le_sum indepSet (A.mergeDeg tMid)
              (A.minMergeDeg tMid) (fun u _ => A.minMergeDeg_le_mergeDeg tMid u)
            simpa [smul_eq_mul] using hGe
      _ ≤ ∑ u ∈ indepSet, A.mergeDeg (tMid + regLen) u :=
            Finset.sum_le_sum (fun u _ => A.mergeDeg_mono (Nat.le_add_right tMid regLen) u)
  have hInternalSum :
      adjCompl.card * (A.minMergeDeg tMid - A.maxCorankAtLength regLen) ≤
        ∑ x ∈ complSet, (A.mergeNeighbors (tMid + regLen) x ∩ complSet).card := by
    calc adjCompl.card * (A.minMergeDeg tMid - A.maxCorankAtLength regLen)
        ≤ ∑ y ∈ adjCompl, (A.mergeNeighbors (tMid + regLen) y ∩ complSet).card := by
            have hGe := Finset.card_nsmul_le_sum adjCompl
              (fun y => (A.mergeNeighbors (tMid + regLen) y ∩ complSet).card)
              (A.minMergeDeg tMid - A.maxCorankAtLength regLen) hInternalEach
            simpa [smul_eq_mul] using hGe
      _ ≤ ∑ x ∈ complSet, (A.mergeNeighbors (tMid + regLen) x ∩ complSet).card :=
            Finset.sum_le_sum_of_subset hAdjSubCompl
  have hSplitEach : ∀ x ∈ complSet,
      (A.mergeNeighbors (tMid + regLen) x ∩ indepSet).card +
        (A.mergeNeighbors (tMid + regLen) x ∩ complSet).card =
      A.mergeDeg (tMid + regLen) x := by
    intro x _
    dsimp [complSet, Automaton.mergeDeg]
    have hEqSdiff : A.mergeNeighbors (tMid + regLen) x ∩ (Finset.univ \ indepSet) =
        A.mergeNeighbors (tMid + regLen) x \ indepSet := by
      ext z
      simp [Finset.mem_inter, Finset.mem_sdiff]
    rw [hEqSdiff]
    exact Finset.card_inter_add_card_sdiff _ _
  have hTotalEdges :
      indepSet.card * A.minMergeDeg tMid +
        adjCompl.card * (A.minMergeDeg tMid - A.maxCorankAtLength regLen) ≤
      r * A.maxMergeDeg (tMid + regLen) := by
    calc indepSet.card * A.minMergeDeg tMid +
          adjCompl.card * (A.minMergeDeg tMid - A.maxCorankAtLength regLen)
        ≤ ∑ x ∈ complSet, (A.mergeNeighbors (tMid + regLen) x ∩ indepSet).card +
            ∑ x ∈ complSet, (A.mergeNeighbors (tMid + regLen) x ∩ complSet).card :=
          add_le_add hCrossSum hInternalSum
      _ = ∑ x ∈ complSet,
            ((A.mergeNeighbors (tMid + regLen) x ∩ indepSet).card +
              (A.mergeNeighbors (tMid + regLen) x ∩ complSet).card) :=
          (Finset.sum_add_distrib).symm
      _ = ∑ x ∈ complSet, A.mergeDeg (tMid + regLen) x :=
          Finset.sum_congr rfl hSplitEach
      _ ≤ r * A.maxMergeDeg (tMid + regLen) := by
          have hLe := Finset.sum_le_card_nsmul complSet (A.mergeDeg (tMid + regLen))
            (A.maxMergeDeg (tMid + regLen)) (fun x _ => A.mergeDeg_le_maxMergeDeg _ x)
          simpa [hComplCard, smul_eq_mul] using hLe
  have hRVsIndep : 499 * r ≤ 501 * indepSet.card := by
    rw [hIndepCard]
    omega
  have hIndepPos : 1 ≤ indepSet.card := by rw [hIndepCard]; omega
  have hMinPos : 1 ≤ A.minMergeDeg tMid := by omega
  have hProdPos : 1 ≤ indepSet.card * A.minMergeDeg tMid := Nat.mul_le_mul hIndepPos hMinPos
  have hLhsBoost :
      24951 * (indepSet.card * A.minMergeDeg tMid) ≤
        24780 * (indepSet.card * A.minMergeDeg tMid +
          adjCompl.card * (A.minMergeDeg tMid - A.maxCorankAtLength regLen)) := by
    have hTerm : (9 * indepSet.card) * (19 * A.minMergeDeg tMid) ≤
        (20 * adjCompl.card) * (1239 * (A.minMergeDeg tMid - A.maxCorankAtLength regLen)) :=
      Nat.mul_le_mul hAdjLower hPreimageSlack
    have hL : 24951 * (indepSet.card * A.minMergeDeg tMid) =
        24780 * (indepSet.card * A.minMergeDeg tMid) +
          (9 * indepSet.card) * (19 * A.minMergeDeg tMid) := by ring
    have hR : 24780 * (indepSet.card * A.minMergeDeg tMid +
          adjCompl.card * (A.minMergeDeg tMid - A.maxCorankAtLength regLen)) =
        24780 * (indepSet.card * A.minMergeDeg tMid) +
          (20 * adjCompl.card) * (1239 * (A.minMergeDeg tMid - A.maxCorankAtLength regLen)) := by
      ring
    rw [hL, hR]
    exact Nat.add_le_add_left hTerm _
  have hRhsCap :
      998000 * (r * A.maxMergeDeg (tMid + regLen)) ≤
        1002501 * (indepSet.card * A.minMergeDeg tMid) := by
    have hTerm : (499 * r) * (2000 * A.maxMergeDeg (tMid + regLen)) ≤
        (501 * indepSet.card) * (2001 * A.minMergeDeg tMid) :=
      Nat.mul_le_mul hRVsIndep hMaxMidRegUpper
    calc 998000 * (r * A.maxMergeDeg (tMid + regLen))
        = (499 * r) * (2000 * A.maxMergeDeg (tMid + regLen)) := by ring
      _ ≤ (501 * indepSet.card) * (2001 * A.minMergeDeg tMid) := hTerm
      _ = 1002501 * (indepSet.card * A.minMergeDeg tMid) := by ring
  have hCrossContradiction :
      24901098000 * (indepSet.card * A.minMergeDeg tMid) ≤
        24841974780 * (indepSet.card * A.minMergeDeg tMid) := by
    calc 24901098000 * (indepSet.card * A.minMergeDeg tMid)
        = 998000 * (24951 * (indepSet.card * A.minMergeDeg tMid)) := by ring
      _ ≤ 998000 * (24780 * (indepSet.card * A.minMergeDeg tMid +
            adjCompl.card * (A.minMergeDeg tMid - A.maxCorankAtLength regLen))) :=
          Nat.mul_le_mul_left 998000 hLhsBoost
      _ = 24780 * (998000 * (indepSet.card * A.minMergeDeg tMid +
            adjCompl.card * (A.minMergeDeg tMid - A.maxCorankAtLength regLen))) := by ring
      _ ≤ 24780 * (998000 * (r * A.maxMergeDeg (tMid + regLen))) :=
          Nat.mul_le_mul_left 24780 (Nat.mul_le_mul_left 998000 hTotalEdges)
      _ ≤ 24780 * (1002501 * (indepSet.card * A.minMergeDeg tMid)) :=
          Nat.mul_le_mul_left 24780 hRhsCap
      _ = 24841974780 * (indepSet.card * A.minMergeDeg tMid) := by ring
  omega

/-- **Branch B cubic reset bound**: for every strongly connected synchronizing DFA on `n` states
satisfying `linearScale * D(n - 1) ≤ n` and `250 * D(n^2 / linearScale) < 61 * n`,
`resetThreshold ≤ (7 / 48 - 121 / 10^15) * n^3 + bandThreshold * n^2`. -/
theorem Automaton.resetThreshold_le_nearBijective_band {Q α : Type*}
    [Fintype Q] [DecidableEq Q] [Nonempty Q]
    (A : Automaton Q α) (hSC : A.IsStronglyConnected) (hSync : A.IsSynchronizing)
    (hSubLinear : linearScale * A.maxCorankAtLength (Fintype.card Q - 1) ≤ Fintype.card Q)
    (hSmallBand : 250 * A.maxCorankAtLength (Fintype.card Q ^ 2 / linearScale) <
      61 * Fintype.card Q) :
    (A.resetThreshold : ℚ) ≤
      (7 / 48 - 121 / 10 ^ 15 : ℚ) * (Fintype.card Q : ℚ) ^ 3 +
        (bandThreshold : ℚ) * (Fintype.card Q : ℚ) ^ 2 := by
  set n := Fintype.card Q
  by_cases hSmallN : n < bandThreshold
  · have hPFNat : 6 * A.resetThreshold ≤ n ^ 3 - n := A.six_mul_resetThreshold_le_cube_sub hSync
    have hPFLeCube : A.resetThreshold ≤ n ^ 3 := by omega
    have hCubeLeQuad : n ^ 3 ≤ bandThreshold * n ^ 2 := by
      calc n ^ 3 = n * n ^ 2 := by ring
        _ ≤ bandThreshold * n ^ 2 := Nat.mul_le_mul_right (n ^ 2) (le_of_lt hSmallN)
    have hCastLe : (A.resetThreshold : ℚ) ≤ (bandThreshold : ℚ) * (n : ℚ) ^ 2 := by
      exact_mod_cast hPFLeCube.trans hCubeLeQuad
    have hCubicPos : (0 : ℚ) ≤ (7 / 48 - 121 / 10 ^ 15 : ℚ) * (n : ℚ) ^ 3 := by positivity
    linarith
  · have hLargeN : bandThreshold ≤ n := not_lt.mp hSmallN
    have hNGeTenThousand : 10000 ≤ n := ten_thousand_le_bandThreshold.trans hLargeN
    set halfIdx := n / 2
    set topStrip := (501 * n) / 1000
    set capVal : ℚ := (1246 / 10000 : ℚ) * (n : ℚ) ^ 2 + 1
    have hHalfLeStrip : halfIdx ≤ topStrip := by dsimp [halfIdx, topStrip]; omega
    have hStripLePred : topStrip ≤ n - 1 := by dsimp [topStrip]; omega
    rw [← A.minCorankLength_pred_card_eq_resetThreshold,
      A.minCorankLength_eq_add_sum_corankGap hSync
        (hHalfLeStrip.trans hStripLePred) (by omega : n - 1 < n)]
    push_cast
    have hPrefix :
        (A.minCorankLength halfIdx : ℚ) ≤
          ((3 * (38 : ℚ)) / (16 * (linearScale : ℚ)) +
            1 / (8 * (2 : ℚ) ^ 39)) * (n : ℚ) ^ 3 +
          ((2 * (linearScale : ℚ) + (2 : ℚ) ^ 39 + 4) * (n : ℚ) ^ 2) := by
      have hRaw := A.minCorankLength_half_le_dyadic_prefix hSC hSync
        (numBins := 38) (by unfold linearScale; norm_num) (by omega) hSubLinear
      push_cast at hRaw
      simpa [show (38 : ℕ) + 1 = 39 by rfl] using hRaw
    have hCapOnStrip : ∀ r ∈ Finset.Ico halfIdx topStrip, (A.corankGap r : ℚ) ≤ capVal := by
      intro r hr
      rcases Finset.mem_Ico.mp hr with ⟨hrLow, hrHigh⟩
      have hNatCap := A.corankGap_le_nearBijective_band hSC hSync hLargeN hSubLinear
        hSmallBand hrLow hrHigh
      have hCast : (A.corankGap r : ℚ) ≤ (((1246 * n ^ 2) / 10000 : ℕ) : ℚ) + 1 := by
        exact_mod_cast hNatCap
      have hDiv := nat_div_cast_le_rat (1246 * n ^ 2) 10000
      push_cast at hDiv
      dsimp [capVal]
      linarith
    have hSuffix :
        (∑ r ∈ Finset.Ico halfIdx (n - 1), (A.corankGap r : ℚ)) ≤
          ((n : ℚ) ^ 3 - (halfIdx : ℚ) ^ 3) / 6 -
            (((topStrip : ℚ) ^ 3 - (halfIdx : ℚ) ^ 3) / 6 -
              ((topStrip : ℚ) - (halfIdx : ℚ)) * capVal) +
            (n : ℚ) ^ 2 :=
      A.sum_corankGap_with_subinterval_cap hSync le_rfl hHalfLeStrip hStripLePred hCapOnStrip
    have hCancelHalfCube :
        ((n : ℚ) ^ 3 - (halfIdx : ℚ) ^ 3) / 6 -
          (((topStrip : ℚ) ^ 3 - (halfIdx : ℚ) ^ 3) / 6 -
            ((topStrip : ℚ) - (halfIdx : ℚ)) * capVal) =
        ((n : ℚ) ^ 3 - (topStrip : ℚ) ^ 3) / 6 + ((topStrip : ℚ) - (halfIdx : ℚ)) * capVal := by
      ring
    rw [hCancelHalfCube] at hSuffix
    have hNGeTen : (10 : ℚ) ≤ (n : ℚ) := by exact_mod_cast (by omega : 10 ≤ n)
    have hStripLower : (501 / 1000 : ℚ) * (n : ℚ) - 1 ≤ (topStrip : ℚ) := by
      have hD := sub_one_le_nat_div_cast_rat (501 * n) 1000 (by decide)
      push_cast at hD
      dsimp [topStrip]
      linarith
    have hTopCube :
        ((n : ℚ) ^ 3 - (topStrip : ℚ) ^ 3) / 6 ≤
          ((1 - (501 / 1000 : ℚ) ^ 3) / 6) * (n : ℚ) ^ 3 + (n : ℚ) ^ 2 := by
      have hBasePos : (0 : ℚ) ≤ (501 / 1000 : ℚ) * (n : ℚ) - 1 := by linarith
      have hCubeGe : ((501 / 1000 : ℚ) * (n : ℚ) - 1) ^ 3 ≤ (topStrip : ℚ) ^ 3 :=
        pow_le_pow_left₀ hBasePos hStripLower 3
      have hExpand :
          ((n : ℚ) ^ 3 - ((501 / 1000 : ℚ) * (n : ℚ) - 1) ^ 3) / 6 =
            ((1 - (501 / 1000 : ℚ) ^ 3) / 6) * (n : ℚ) ^ 3 +
              ((501 / 1000 : ℚ) ^ 2 / 2) * (n : ℚ) ^ 2 -
              ((501 / 1000 : ℚ) / 2) * (n : ℚ) + 1 / 6 := by ring
      have hNSqPos : (0 : ℚ) ≤ (n : ℚ) ^ 2 := sq_nonneg _
      nlinarith
    have hDiffUpper : (topStrip : ℚ) - (halfIdx : ℚ) ≤ (1 / 1000 : ℚ) * (n : ℚ) + 1 := by
      have hTopU := nat_div_cast_le_rat (501 * n) 1000
      have hHalfL := sub_one_le_nat_div_cast_rat n 2 (by decide)
      push_cast at hTopU
      dsimp [topStrip, halfIdx]
      linarith
    have hCapTermUpper :
        ((topStrip : ℚ) - (halfIdx : ℚ)) * capVal ≤
          (1246 / 10000000 : ℚ) * (n : ℚ) ^ 3 + 2 * (n : ℚ) ^ 2 := by
      have hCapPos : 0 ≤ capVal := by dsimp [capVal]; positivity
      have hMul := mul_le_mul_of_nonneg_right hDiffUpper hCapPos
      have hExpand :
          ((1 / 1000 : ℚ) * (n : ℚ) + 1) * capVal =
            (1246 / 10000000 : ℚ) * (n : ℚ) ^ 3 + (1246 / 10000 : ℚ) * (n : ℚ) ^ 2 +
              (1 / 1000 : ℚ) * (n : ℚ) + 1 := by
        dsimp [capVal]; ring
      nlinarith
    have hCubicCoeff :
        ((3 * (38 : ℚ)) / (16 * (linearScale : ℚ)) + 1 / (8 * (2 : ℚ) ^ 39)) +
          ((1 - (501 / 1000 : ℚ) ^ 3) / 6) + (1246 / 10000000 : ℚ) ≤
        (7 / 48 - 121 / 10 ^ 15 : ℚ) := by
      unfold linearScale
      push_cast
      norm_num
    have hCubicScaled :
        ((3 * (38 : ℚ)) / (16 * (linearScale : ℚ)) + 1 / (8 * (2 : ℚ) ^ 39)) *
            (n : ℚ) ^ 3 +
          ((1 - (501 / 1000 : ℚ) ^ 3) / 6) * (n : ℚ) ^ 3 +
          (1246 / 10000000 : ℚ) * (n : ℚ) ^ 3 ≤
        (7 / 48 - 121 / 10 ^ 15 : ℚ) * (n : ℚ) ^ 3 := by
      have hM := mul_le_mul_of_nonneg_right hCubicCoeff (by positivity : (0 : ℚ) ≤ (n : ℚ) ^ 3)
      linarith
    have hQuadCoeff :
        (2 * (linearScale : ℚ) + (2 : ℚ) ^ 39 + 4) + 4 ≤ (bandThreshold : ℚ) := by
      unfold bandThreshold linearScale
      push_cast
      norm_num
    have hQuadScaled :
        (2 * (linearScale : ℚ) + (2 : ℚ) ^ 39 + 4) * (n : ℚ) ^ 2 + 4 * (n : ℚ) ^ 2 ≤
          (bandThreshold : ℚ) * (n : ℚ) ^ 2 := by
      have hM := mul_le_mul_of_nonneg_right hQuadCoeff (sq_nonneg (n : ℚ))
      linarith
    linarith

end LinearScaleWordCap

end CernyCubicResetBound
