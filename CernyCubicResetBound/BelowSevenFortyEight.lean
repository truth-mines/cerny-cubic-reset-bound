module

public import CernyCubicResetBound.WordCapAndPreimageLift
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# General Cubic Reset Bound `(7 / 48 - 1 / 10^{13}) n^3`

This module completes the four-branch asymptotic bound on synchronizing deterministic finite
automata, establishing a concrete `(7 / 48 - 1 / 10^13) n^3` asymptotic saving (and a
`(7 / 48 - 121 / 10^15) n^3 + O(n^2)` all-`n` bound) improving over Borisov's existential
sub-`7 / 48` witness `1 / (4000 * 50 * 10^14 * 2^(10^8))` (`hexagon:2611.00932v1`,
`doi:10.5281/zenodo.24463928`):

* **Branches A & B** (imported from `WordCapAndPreimageLift.lean` at `linearScale = 5 * 10^{11}`):
  handle strongly connected DFAs with linear short-word corank `n ≤ (5 * 10^{11}) * D(n - 1)`
  (using the `(31 / 500) c` Bernstein payment bound) or small quadratic-scale corank
  `250 * D(⌊n^2 / (5 * 10^{11})⌋) < 61 * n` (extended initial corank band `< 0.244`).
* **Branches C & D** (proved here): when `(5 * 10^{11}) * D(n - 1) ≤ n` and
  `61 * n ≤ 250 * D(⌊n^2 / (5 * 10^{11})⌋)`, a 23-step adaptive-width dyadic doubling
  schedule (118 certified sub-bins) either stops at a controlled-growth
  step `j < 23` (certified via Borisov's singularity-free block compression cap and 38-bin
  dyadic prefix bound) or reaches corank at least `(50012 / 100000) n > n / 2` at length `O(n^2)`,
  where Pin–Frankl directly saves more than `1.5 * 10^{-5} n^3`.
* **General DFA synthesis**: sink-SCC absorption transfers the uniform strongly connected bound
  `(7 / 48 - 121 / 10^{15}) n^3 + O(n^2)` to arbitrary synchronizing DFAs, yielding an explicit
  state-count threshold `thresholdStates` above which every `n`-state synchronizing DFA satisfies
  `resetThreshold ≤ (7 / 48 - 1 / 10^{13}) n^3`.
-/

@[expose] public section

namespace CernyCubicResetBound

/-- Leading `n^2` coefficient of the singularity-free block cap on the fixed rational strip
`[stripLow / 100000, stripHigh / 100000]` when `corank / n ∈ [subLow / 10^5, subHigh / 10^5]`
and `D(L_{stepIdx + 1}) / n ≤ nextHigh / 10^5` at `linearScale = 5 * 10^{11}`. -/
def fixedStripCapCoeff (stepIdx subLow subHigh nextHigh stripLow stripHigh mParam : ℕ) : ℚ :=
  let cSubLo : ℚ := (subLow : ℚ) / 100000
  let cSubHi : ℚ := (subHigh : ℚ) / 100000
  let cNextHi : ℚ := (nextHigh : ℚ) / 100000
  let uA : ℚ := (stripLow : ℚ) / 100000
  let pref : ℚ := 1 / 2 + cSubHi
  let num : ℚ := (1 - uA) * ((cNextHi - cSubLo) + 1 / (mParam : ℚ))
  let den : ℚ := (100000 + (subLow : ℚ) - 2 * (stripHigh : ℚ)) / 100000
  let om : ℚ := ((mParam + 1 : ℕ) : ℚ) * (2 : ℚ) ^ stepIdx / (5 * 10 ^ 11 : ℚ)
  cSubHi ^ 2 + pref * (num / den) + om

/-- Net cubic coefficient produced by the 38-bin dyadic prefix bound combined with the fixed-strip
saving on `[stripLow / 100000, stripHigh / 100000]` at `linearScale = 5 * 10^{11}`. -/
def fixedStripNetCubic (stepIdx subLow subHigh nextHigh stripLow stripHigh mParam : ℕ) : ℚ :=
  let uA : ℚ := (stripLow : ℚ) / 100000
  let uB : ℚ := (stripHigh : ℚ) / 100000
  let cap : ℚ := fixedStripCapCoeff stepIdx subLow subHigh nextHigh stripLow stripHigh mParam
  let prefCoeff : ℚ := (3 * (38 : ℚ)) / (16 * (5 * 10 ^ 11 : ℚ)) + 1 / (8 * (2 : ℚ) ^ 39)
  7 / 48 + prefCoeff - ((uB ^ 3 - uA ^ 3) / 6 - (uB - uA) * cap)

/-- Uniform quadratic coefficient `10^{15}` dominating all lower-order terms across Branches C & D. -/
def scheduleQuadConst : ℕ := 10 ^ 15

/-- Standalone rational rounding bound for fixed strips `[idxA, idxB)` matching target ratios
`[uA, uB]` up to `±1`. -/
lemma fixed_strip_cube_rounding_le {uA uB idxARat idxBRat nRat capCoeff linCoeff : ℚ}
    (hNGeTwo : 2 ≤ nRat)
    (hUANonneg : 0 ≤ uA) (hUAOne : uA ≤ 1)
    (hUBHalf : 1 / 2 ≤ uB) (hUBOne : uB ≤ 1)
    (hCapNonneg : 0 ≤ capCoeff) (hLinNonneg : 0 ≤ linCoeff)
    (hIdxANonneg : 0 ≤ idxARat) (_hALeB : idxARat ≤ idxBRat)
    (hIdxAGe : uA * nRat ≤ idxARat) (hIdxALe : idxARat ≤ uA * nRat + 1)
    (hIdxBGe : uB * nRat - 1 ≤ idxBRat) (hIdxBLe : idxBRat ≤ uB * nRat) :
    ((uB ^ 3 - uA ^ 3) / 6 - (uB - uA) * capCoeff) * nRat ^ 3 -
      (2 + linCoeff) * nRat ^ 2 ≤
    (idxBRat ^ 3 - idxARat ^ 3) / 6 -
      (idxBRat - idxARat) * (capCoeff * nRat ^ 2 + linCoeff * nRat) := by
  have hIdxBCube : uB ^ 3 * nRat ^ 3 - 4 * nRat ^ 2 ≤ idxBRat ^ 3 := by
    have hBasePos : 0 ≤ uB * nRat - 1 := by nlinarith
    have hPow := pow_le_pow_left₀ hBasePos hIdxBGe 3
    have hExp : (uB * nRat - 1) ^ 3 =
        uB ^ 3 * nRat ^ 3 - 3 * uB ^ 2 * nRat ^ 2 + 3 * uB * nRat - 1 := by ring
    have hUBSq : uB ^ 2 ≤ 1 := by nlinarith
    nlinarith
  have hIdxACube : idxARat ^ 3 ≤ uA ^ 3 * nRat ^ 3 + 7 * nRat ^ 2 := by
    have hPow := pow_le_pow_left₀ hIdxANonneg hIdxALe 3
    have hExp : (uA * nRat + 1) ^ 3 =
        uA ^ 3 * nRat ^ 3 + 3 * uA ^ 2 * nRat ^ 2 + 3 * uA * nRat + 1 := by ring
    have hUASq : uA ^ 2 ≤ 1 := by nlinarith
    nlinarith
  have hDiffLe : idxBRat - idxARat ≤ (uB - uA) * nRat := by linarith
  have hCapValPos : 0 ≤ capCoeff * nRat ^ 2 + linCoeff * nRat := by
    have hA : 0 ≤ capCoeff * nRat ^ 2 := mul_nonneg hCapNonneg (sq_nonneg _)
    have hB : 0 ≤ linCoeff * nRat := mul_nonneg hLinNonneg (by linarith)
    linarith
  have hMulCap :
      (idxBRat - idxARat) * (capCoeff * nRat ^ 2 + linCoeff * nRat) ≤
        (uB - uA) * capCoeff * nRat ^ 3 + linCoeff * nRat ^ 2 := by
    have hM := mul_le_mul_of_nonneg_right hDiffLe hCapValPos
    have hExp : ((uB - uA) * nRat) * (capCoeff * nRat ^ 2 + linCoeff * nRat) =
        (uB - uA) * capCoeff * nRat ^ 3 + (uB - uA) * (linCoeff * nRat ^ 2) := by ring
    have hWidthLeOne : uB - uA ≤ 1 := by linarith
    have hLinSqPos : 0 ≤ linCoeff * nRat ^ 2 := mul_nonneg hLinNonneg (sq_nonneg _)
    have hDrop : (uB - uA) * (linCoeff * nRat ^ 2) ≤ linCoeff * nRat ^ 2 := by nlinarith
    linarith
  have hNSqPos : 0 ≤ nRat ^ 2 := sq_nonneg _
  have hDist :
      ((uB ^ 3 - uA ^ 3) / 6 - (uB - uA) * capCoeff) * nRat ^ 3 =
        (uB ^ 3 * nRat ^ 3 - uA ^ 3 * nRat ^ 3) / 6 - (uB - uA) * capCoeff * nRat ^ 3 := by ring
  linarith

/-- Single variable-width sub-bin fixed-strip bound for Branch C. -/
lemma Automaton.resetThreshold_le_fixed_subBin {Q α : Type*}
    [Fintype Q] [DecidableEq Q] [Nonempty Q]
    (A : Automaton Q α) (hSC : A.IsStronglyConnected) (hSync : A.IsSynchronizing)
    (hSubLinear : linearScale * A.maxCorankAtLength (Fintype.card Q - 1) ≤ Fintype.card Q)
    {stepIdx subLow subHigh nextHigh stripLow stripHigh mParam : ℕ}
    (hStepLe : stepIdx ≤ 24)
    (hMPos : 1 ≤ mParam) (hMUpper : mParam ≤ 3000000)
    (hSubOrder : subLow ≤ subHigh) (hNextOrder : subHigh ≤ nextHigh)
    (hStripLow : 50000 ≤ stripLow) (hWidthGe : stripLow + 20 ≤ stripHigh)
    (hStripHigh : stripHigh ≤ 80000)
    (hDenSlack : 2 * stripHigh + 2 ≤ 100000 + subLow)
    (hCorankLow : subLow * Fintype.card Q ≤
      100000 * A.maxCorankAtLength
        (dyadicLengthSeq (Fintype.card Q ^ 2 / linearScale) (Fintype.card Q - 1) stepIdx))
    (hCorankHigh : 100000 * A.maxCorankAtLength
        (dyadicLengthSeq (Fintype.card Q ^ 2 / linearScale) (Fintype.card Q - 1) stepIdx) ≤
      subHigh * Fintype.card Q)
    (hCorankNext : 100000 * A.maxCorankAtLength
        (dyadicLengthSeq (Fintype.card Q ^ 2 / linearScale) (Fintype.card Q - 1) (stepIdx + 1)) ≤
      nextHigh * Fintype.card Q)
    (hCert : fixedStripNetCubic stepIdx subLow subHigh nextHigh stripLow stripHigh mParam ≤
      7 / 48 - 121 / 10 ^ 15) :
    (A.resetThreshold : ℚ) ≤
      (7 / 48 - 121 / 10 ^ 15 : ℚ) * (Fintype.card Q : ℚ) ^ 3 +
        (scheduleQuadConst : ℚ) * (Fintype.card Q : ℚ) ^ 2 := by
  set n := Fintype.card Q
  by_cases hSmallN : n < 10 ^ 8
  · have hPFNat : 6 * A.resetThreshold ≤ n ^ 3 - n := A.six_mul_resetThreshold_le_cube_sub hSync
    have hPFLeCube : A.resetThreshold ≤ n ^ 3 := by omega
    have hNLeQuad : n ≤ scheduleQuadConst := by
      unfold scheduleQuadConst at *
      omega
    have hCubeLeQuad : n ^ 3 ≤ scheduleQuadConst * n ^ 2 := by
      calc n ^ 3 = n * n ^ 2 := by ring
        _ ≤ scheduleQuadConst * n ^ 2 := Nat.mul_le_mul_right (n ^ 2) hNLeQuad
    have hCast : (A.resetThreshold : ℚ) ≤ (scheduleQuadConst : ℚ) * (n : ℚ) ^ 2 := by
      exact_mod_cast hPFLeCube.trans hCubeLeQuad
    have hCubicPos : (0 : ℚ) ≤ (7 / 48 - 121 / 10 ^ 15 : ℚ) * (n : ℚ) ^ 3 := by positivity
    linarith
  · have hLargeN : 10 ^ 8 ≤ n := not_lt.mp hSmallN
    have hNPos : 1 ≤ n := by omega
    have hNPosRat : (0 : ℚ) < (n : ℚ) := by positivity
    set curLen := dyadicLengthSeq (n ^ 2 / linearScale) (n - 1) stepIdx
    set nextLen := dyadicLengthSeq (n ^ 2 / linearScale) (n - 1) (stepIdx + 1)
    rcases A.exists_word_maxCorankAtLength hSync curLen with ⟨v, hvLen, hvCorankEq, _⟩
    set corank := n - (A.image Finset.univ v).card
    have hCLowNat : subLow * n ≤ 100000 * corank := by simpa [corank, hvCorankEq] using hCorankLow
    have hCHighNat : 100000 * corank ≤ subHigh * n := by
      simpa [corank, hvCorankEq] using hCorankHigh
    have hDoubleLeNext : 2 * v.length + (n - 1) ≤ nextLen := by
      dsimp [nextLen, curLen, dyadicLengthSeq] at hvLen ⊢
      omega
    have hDoubleCorankNat :
        100000 * A.maxCorankAtLength (2 * v.length + (n - 1)) ≤ nextHigh * n :=
      (Nat.mul_le_mul_left 100000 (A.maxCorankAtLength_mono hDoubleLeNext)).trans hCorankNext
    set halfIdx := n / 2
    set idxA := (stripLow * n + 99999) / 100000
    set idxB := (stripHigh * n) / 100000
    have hHalfLeA : halfIdx ≤ idxA := by
      dsimp [halfIdx, idxA]
      have hFifty : n / 2 = (50000 * n) / 100000 := by omega
      rw [hFifty]
      have hMulLe : 50000 * n ≤ stripLow * n + 99999 :=
        (Nat.mul_le_mul_right n hStripLow).trans (Nat.le_add_right _ 99999)
      exact Nat.div_le_div_right hMulLe
    have hALeB : idxA ≤ idxB := by
      dsimp [idxA, idxB]
      have hAddLe : stripLow * n + 99999 ≤ stripHigh * n := by
        have hStepB : stripLow * n + 99999 ≤ (stripLow + 20) * n := by
          have hExp : (stripLow + 20) * n = stripLow * n + 20 * n := Nat.add_mul stripLow 20 n
          rw [hExp]
          omega
        exact hStepB.trans (Nat.mul_le_mul_right n hWidthGe)
      exact Nat.div_le_div_right hAddLe
    have hBLePred : idxB ≤ n - 1 := by
      dsimp [idxB]
      have hTopMul : stripHigh * n ≤ 80000 * n := Nat.mul_le_mul_right n hStripHigh
      have hDivLe : (stripHigh * n) / 100000 ≤ (80000 * n) / 100000 :=
        Nat.div_le_div_right hTopMul
      omega
    set capCoeff := fixedStripCapCoeff stepIdx subLow subHigh nextHigh stripLow stripHigh mParam
    set linCoeff : ℚ := (((mParam + 1) * 2 ^ stepIdx + 1 : ℕ) : ℚ)
    set capVal : ℚ := capCoeff * (n : ℚ) ^ 2 + linCoeff * (n : ℚ)
    set omegaCost := (mParam + 1) * (v.length + (n - 1)) + 1
    have hOmegaBound :
        (omegaCost : ℚ) ≤
          (((mParam + 1 : ℕ) : ℚ) * (2 : ℚ) ^ stepIdx / (5 * 10 ^ 11 : ℚ)) * (n : ℚ) ^ 2 +
            linCoeff * (n : ℚ) := by
      have hSeqPow := dyadicLengthSeq_le_pow (n ^ 2 / linearScale) n stepIdx hNPos
      have hVAddLe : v.length + (n - 1) ≤
          2 ^ stepIdx * (n ^ 2 / linearScale) + 2 ^ stepIdx * n := by
        dsimp [curLen] at hvLen
        have hL : v.length + (n - 1) ≤ dyadicLengthSeq (n ^ 2 / linearScale) (n - 1) stepIdx + n :=
          by omega
        have hR : 2 ^ stepIdx * (n ^ 2 / linearScale + n) =
            2 ^ stepIdx * (n ^ 2 / linearScale) + 2 ^ stepIdx * n := Nat.mul_add _ _ _
        exact hL.trans (hSeqPow.trans (le_of_eq hR))
      have hOmNat : omegaCost ≤
          (mParam + 1) * 2 ^ stepIdx * (n ^ 2 / linearScale) +
            ((mParam + 1) * 2 ^ stepIdx + 1) * n := by
        dsimp [omegaCost]
        have hMul := Nat.mul_le_mul_left (mParam + 1) hVAddLe
        have hExp : (mParam + 1) * (2 ^ stepIdx * (n ^ 2 / linearScale) + 2 ^ stepIdx * n) =
            (mParam + 1) * 2 ^ stepIdx * (n ^ 2 / linearScale) +
              (mParam + 1) * 2 ^ stepIdx * n := by ring
        rw [hExp] at hMul
        have hOneLeN : 1 ≤ n := hNPos
        calc (mParam + 1) * (v.length + (n - 1)) + 1
            ≤ ((mParam + 1) * 2 ^ stepIdx * (n ^ 2 / linearScale) +
                (mParam + 1) * 2 ^ stepIdx * n) + n := add_le_add hMul hOneLeN
          _ = _ := by ring
      have hCastOm : (omegaCost : ℚ) ≤
          ((mParam + 1 : ℕ) : ℚ) * (2 : ℚ) ^ stepIdx * (((n ^ 2 / linearScale : ℕ) : ℚ)) +
            linCoeff * (n : ℚ) := by
        dsimp [linCoeff]
        have hC : (omegaCost : ℚ) ≤
            ((((mParam + 1) * 2 ^ stepIdx * (n ^ 2 / linearScale) +
              ((mParam + 1) * 2 ^ stepIdx + 1) * n : ℕ)) : ℚ) := by
          exact_mod_cast hOmNat
        push_cast at hC ⊢
        linarith
      have hDivScale := nat_div_cast_le_rat (n ^ 2) linearScale
      push_cast at hDivScale
      have hScaleEq : (linearScale : ℚ) = 5 * 10 ^ 11 := by unfold linearScale; norm_num
      rw [hScaleEq] at hDivScale
      have hMulDiv := mul_le_mul_of_nonneg_left hDivScale
        (by positivity : (0 : ℚ) ≤ ((mParam + 1 : ℕ) : ℚ) * (2 : ℚ) ^ stepIdx)
      have hRearr :
          ((mParam + 1 : ℕ) : ℚ) * (2 : ℚ) ^ stepIdx * ((n : ℚ) ^ 2 / (5 * 10 ^ 11 : ℚ)) =
            (((mParam + 1 : ℕ) : ℚ) * (2 : ℚ) ^ stepIdx / (5 * 10 ^ 11 : ℚ)) * (n : ℚ) ^ 2 := by
        ring
      linarith
    have hCapOnStrip : ∀ r ∈ Finset.Ico idxA idxB, (A.corankGap r : ℚ) ≤ capVal := by
      intro r hr
      rcases Finset.mem_Ico.mp hr with ⟨hrGeA, hrLtB⟩
      have hrLtPred : r + 1 < n := by omega
      have hRMulUpper : 100000 * r < stripHigh * n := by
        have hLt : 100000 * r < 100000 * idxB := Nat.mul_lt_mul_of_pos_left hrLtB (by decide)
        have hDivLe : 100000 * idxB ≤ stripHigh * n := by
          dsimp [idxB]
          exact Nat.mul_div_le (stripHigh * n) 100000
        exact lt_of_lt_of_le hLt hDivLe
      have hRMulLower : stripLow * n ≤ 100000 * r := by
        have hALow : stripLow * n ≤ 100000 * idxA := by
          dsimp [idxA]
          have hMod := Nat.div_add_mod (stripLow * n + 99999) 100000
          have hRem := Nat.mod_lt (stripLow * n + 99999) (by decide : 0 < 100000)
          omega
        exact hALow.trans (Nat.mul_le_mul_left 100000 hrGeA)
      have hCorankLeN : corank ≤ n := Nat.sub_le n _
      have hDenMarginNat :
          (100000 + subLow) * n ≤
            100000 * (2 * (n - r) - (n - corank)) + 2 * (stripHigh * n) := by
        have hExpL : (100000 + subLow) * n = 100000 * n + subLow * n :=
          Nat.add_mul 100000 subLow n
        rw [hExpL]
        omega
      have hTwoStripLt : 2 * (stripHigh * n) < (100000 + subLow) * n := by
        have hStrictCoeff : 2 * stripHigh < 100000 + subLow := by omega
        calc 2 * (stripHigh * n) = (2 * stripHigh) * n := by ring
          _ < (100000 + subLow) * n := Nat.mul_lt_mul_of_pos_right hStrictCoeff (by omega)
      have hDenPosNat : n - corank < 2 * (n - r) := by omega
      have hRaw := A.corankGap_le_singularityFree_cap_rat hSC hSync v hrLtPred hMPos hDenPosNat
      dsimp only at hRaw
      set cSubLo : ℚ := (subLow : ℚ) / 100000
      set cSubHi : ℚ := (subHigh : ℚ) / 100000
      set cNextHi : ℚ := (nextHigh : ℚ) / 100000
      set uA : ℚ := (stripLow : ℚ) / 100000
      set denRat : ℚ := (100000 + (subLow : ℚ) - 2 * (stripHigh : ℚ)) / 100000
      have hCorankLeHiRat : (corank : ℚ) ≤ cSubHi * (n : ℚ) := by
        dsimp [cSubHi]
        have hCast : (100000 : ℚ) * (corank : ℚ) ≤ (subHigh : ℚ) * (n : ℚ) := by
          exact_mod_cast hCHighNat
        linarith
      have hMinSqLe : min ((corank : ℚ) ^ 2) (((n : ℚ) * (corank : ℚ)) / 2) ≤
          cSubHi ^ 2 * (n : ℚ) ^ 2 := by
        refine (min_le_left _ _).trans ?_
        have hSq := pow_le_pow_left₀ (by positivity : (0 : ℚ) ≤ (corank : ℚ)) hCorankLeHiRat 2
        linarith [show (cSubHi * (n : ℚ)) ^ 2 = cSubHi ^ 2 * (n : ℚ) ^ 2 by ring]
      have hPrefLe : (n : ℚ) / 2 + min (corank : ℚ) ((n : ℚ) / 2) ≤
          (1 / 2 + cSubHi) * (n : ℚ) := by
        have hM : min (corank : ℚ) ((n : ℚ) / 2) ≤ (corank : ℚ) := min_le_left _ _
        linarith
      have hRemLe : ((n - r : ℕ) : ℚ) ≤ (1 - uA) * (n : ℚ) := by
        rw [Nat.cast_sub (by omega : r ≤ n)]
        dsimp [uA]
        have hCast : (stripLow : ℚ) * (n : ℚ) ≤ 100000 * (r : ℚ) := by
          exact_mod_cast hRMulLower
        linarith
      have hDefectLe :
          (((A.maxCorankAtLength (2 * v.length + (n - 1)) - corank) + n / mParam : ℕ) : ℚ) ≤
            ((cNextHi - cSubLo) + 1 / (mParam : ℚ)) * (n : ℚ) := by
        rw [Nat.cast_add]
        have hDiffNat :
            100000 * (A.maxCorankAtLength (2 * v.length + (n - 1)) - corank) + subLow * n ≤
              nextHigh * n := by
          have hSubLeNext : subLow * n ≤ nextHigh * n :=
            Nat.mul_le_mul_right n (hSubOrder.trans hNextOrder)
          omega
        have hDiffCast :
            (100000 : ℚ) * ((A.maxCorankAtLength (2 * v.length + (n - 1)) - corank : ℕ) : ℚ) +
              (subLow : ℚ) * (n : ℚ) ≤ (nextHigh : ℚ) * (n : ℚ) := by
          exact_mod_cast hDiffNat
        have hDivM := nat_div_cast_le_rat n mParam
        have hDivId : (n : ℚ) / (mParam : ℚ) = (1 / (mParam : ℚ)) * (n : ℚ) := by ring
        dsimp [cNextHi, cSubLo]
        linarith
      have hDenRatPos : 0 < denRat := by
        dsimp [denRat]
        have hCastSlack : 2 * (stripHigh : ℚ) + 2 ≤ 100000 + (subLow : ℚ) := by
          exact_mod_cast hDenSlack
        linarith
      have hDenGe : denRat * (n : ℚ) ≤ ((2 * (n - r) - (n - corank) : ℕ) : ℚ) := by
        dsimp [denRat]
        have hCast :
            (100000 + (subLow : ℚ)) * (n : ℚ) ≤
              100000 * ((2 * (n - r) - (n - corank) : ℕ) : ℚ) +
                2 * ((stripHigh : ℚ) * (n : ℚ)) := by
          exact_mod_cast hDenMarginNat
        linarith
      have hDenProdPos : 0 < denRat * (n : ℚ) := mul_pos hDenRatPos hNPosRat
      have hDenActPos : (0 : ℚ) < ((2 * (n - r) - (n - corank) : ℕ) : ℚ) :=
        lt_of_lt_of_le hDenProdPos hDenGe
      have hNumProd := mul_le_mul hRemLe hDefectLe (by positivity)
        (by
          have : stripLow ≤ 100000 := by omega
          have hU : uA ≤ 1 := by
            dsimp [uA]; rw [div_le_one (by norm_num)]; exact_mod_cast this
          linarith)
      have hQuoLe :
          ((((n - r : ℕ) : ℚ) *
            (((A.maxCorankAtLength (2 * v.length + (n - 1)) - corank) + n / mParam : ℕ) : ℚ)) /
            ((2 * (n - r) - (n - corank) : ℕ) : ℚ)) ≤
          (((1 - uA) * ((cNextHi - cSubLo) + 1 / (mParam : ℚ))) / denRat) * (n : ℚ) := by
        have hStepRight := div_le_div_of_nonneg_right hNumProd (le_of_lt hDenActPos)
        have hNonnegRhs :
            0 ≤ ((1 - uA) * (n : ℚ)) * (((cNextHi - cSubLo) + 1 / (mParam : ℚ)) * (n : ℚ)) :=
          (by positivity : (0 : ℚ) ≤ ((n - r : ℕ) : ℚ) *
            (((A.maxCorankAtLength (2 * v.length + (n - 1)) - corank) + n / mParam : ℕ) : ℚ)).trans
            hNumProd
        have hStepLeft := div_le_div_of_nonneg_left hNonnegRhs hDenProdPos hDenGe
        have hCancelN :
            (((1 - uA) * (n : ℚ)) * (((cNextHi - cSubLo) + 1 / (mParam : ℚ)) * (n : ℚ))) /
              (denRat * (n : ℚ)) =
            (((1 - uA) * ((cNextHi - cSubLo) + 1 / (mParam : ℚ))) / denRat) * (n : ℚ) := by
          field_simp [ne_of_gt hNPosRat, ne_of_gt hDenRatPos]
        exact hStepRight.trans (hStepLeft.trans (le_of_eq hCancelN))
      have hFullTerm := mul_le_mul hPrefLe hQuoLe (by positivity) (by dsimp [cSubHi]; positivity)
      have hExpandCap :
          cSubHi ^ 2 * (n : ℚ) ^ 2 +
            ((1 / 2 + cSubHi) * (n : ℚ)) *
              ((((1 - uA) * ((cNextHi - cSubLo) + 1 / (mParam : ℚ))) / denRat) * (n : ℚ)) +
            (((mParam + 1 : ℕ) : ℚ) * (2 : ℚ) ^ stepIdx / (5 * 10 ^ 11 : ℚ)) * (n : ℚ) ^ 2 +
            linCoeff * (n : ℚ) =
          capVal := by
        dsimp [capVal, capCoeff, fixedStripCapCoeff, cSubLo, cSubHi, cNextHi, uA, denRat]
        ring
      linarith
    rw [← A.minCorankLength_pred_card_eq_resetThreshold,
      A.minCorankLength_eq_add_sum_corankGap hSync
        (hHalfLeA.trans (hALeB.trans hBLePred)) (by omega : n - 1 < n)]
    push_cast
    have hPrefix :
        (A.minCorankLength halfIdx : ℚ) ≤
          ((3 * (38 : ℚ)) / (16 * (5 * 10 ^ 11 : ℚ)) +
            1 / (8 * (2 : ℚ) ^ 39)) * (n : ℚ) ^ 3 +
          ((2 * (5 * 10 ^ 11 : ℚ) + (2 : ℚ) ^ 39 + 4) * (n : ℚ) ^ 2) := by
      have hRaw := A.minCorankLength_half_le_dyadic_prefix hSC hSync
        (numBins := 38) (by unfold linearScale; norm_num) (by omega) hSubLinear
      have hScaleVal : (linearScale : ℚ) = 5 * 10 ^ 11 := by unfold linearScale; norm_num
      rw [hScaleVal] at hRaw
      push_cast at hRaw
      simpa [show (38 : ℕ) + 1 = 39 by rfl] using hRaw
    have hSuffix :
        (∑ r ∈ Finset.Ico halfIdx (n - 1), (A.corankGap r : ℚ)) ≤
          ((n : ℚ) ^ 3 - (halfIdx : ℚ) ^ 3) / 6 -
            (((idxB : ℚ) ^ 3 - (idxA : ℚ) ^ 3) / 6 -
              ((idxB : ℚ) - (idxA : ℚ)) * capVal) +
            (n : ℚ) ^ 2 :=
      A.sum_corankGap_with_subinterval_cap hSync hHalfLeA hALeB hBLePred hCapOnStrip
    have hNGeTwo : (2 : ℚ) ≤ (n : ℚ) := by exact_mod_cast (by omega : 2 ≤ n)
    have hHalfCube :
        ((n : ℚ) ^ 3 - (halfIdx : ℚ) ^ 3) / 6 ≤ (7 / 48 : ℚ) * (n : ℚ) ^ 3 + (n : ℚ) ^ 2 := by
      have hHalfGe : (n : ℚ) / 2 - 1 ≤ (halfIdx : ℚ) :=
        sub_one_le_nat_div_cast_rat n 2 (by decide)
      have hCubeGe : ((n : ℚ) / 2 - 1) ^ 3 ≤ (halfIdx : ℚ) ^ 3 :=
        pow_le_pow_left₀ (by linarith) hHalfGe 3
      have hExpand : ((n : ℚ) ^ 3 - ((n : ℚ) / 2 - 1) ^ 3) / 6 =
          (7 / 48 : ℚ) * (n : ℚ) ^ 3 + (1 / 8 : ℚ) * (n : ℚ) ^ 2 -
            (1 / 4 : ℚ) * (n : ℚ) + 1 / 6 := by ring
      have hNSq : (0 : ℚ) ≤ (n : ℚ) ^ 2 := sq_nonneg _
      linarith
    set uATarget : ℚ := (stripLow : ℚ) / 100000
    set uBTarget : ℚ := (stripHigh : ℚ) / 100000
    have hIdxAGe : uATarget * (n : ℚ) ≤ (idxA : ℚ) := by
      dsimp [uATarget, idxA]
      have hALow : stripLow * n ≤ 100000 * ((stripLow * n + 99999) / 100000) := by
        have hMod := Nat.div_add_mod (stripLow * n + 99999) 100000
        have hRem := Nat.mod_lt (stripLow * n + 99999) (by decide : 0 < 100000)
        omega
      have hCast : (stripLow : ℚ) * (n : ℚ) ≤
          100000 * (((stripLow * n + 99999) / 100000 : ℕ) : ℚ) := by exact_mod_cast hALow
      linarith
    have hIdxALe : (idxA : ℚ) ≤ uATarget * (n : ℚ) + 1 := by
      dsimp [uATarget, idxA]
      have hD := nat_div_cast_le_rat (stripLow * n + 99999) 100000
      push_cast at hD
      linarith
    have hIdxBLe : (idxB : ℚ) ≤ uBTarget * (n : ℚ) := by
      dsimp [uBTarget, idxB]
      have hD := nat_div_cast_le_rat (stripHigh * n) 100000
      rw [Nat.cast_mul] at hD
      linarith
    have hIdxBGe : uBTarget * (n : ℚ) - 1 ≤ (idxB : ℚ) := by
      dsimp [uBTarget, idxB]
      have hD := sub_one_le_nat_div_cast_rat (stripHigh * n) 100000 (by decide)
      rw [Nat.cast_mul] at hD
      linarith
    have hUAOne : uATarget ≤ 1 := by
      dsimp [uATarget]; rw [div_le_one (by norm_num)]
      exact_mod_cast (by omega : stripLow ≤ 100000)
    have hUBOne : uBTarget ≤ 1 := by
      dsimp [uBTarget]; rw [div_le_one (by norm_num)]
      exact_mod_cast (by omega : stripHigh ≤ 100000)
    have hUANonneg : 0 ≤ uATarget := by dsimp [uATarget]; positivity
    have hUBHalf : (1 / 2 : ℚ) ≤ uBTarget := by
      dsimp [uBTarget]; rw [le_div_iff₀ (by norm_num)]
      have : (50000 : ℚ) ≤ (stripHigh : ℚ) := by
        exact_mod_cast (by omega : 50000 ≤ stripHigh)
      linarith
    have hCapCoeffNonneg : 0 ≤ capCoeff := by
      dsimp [capCoeff, fixedStripCapCoeff]
      have hCastSlack : 2 * (stripHigh : ℚ) + 2 ≤ 100000 + (subLow : ℚ) := by
        exact_mod_cast hDenSlack
      have hDenP : (0 : ℚ) < (100000 + (subLow : ℚ) - 2 * (stripHigh : ℚ)) / 100000 :=
        by linarith
      have hNextGeLo : (subLow : ℚ) / 100000 ≤ (nextHigh : ℚ) / 100000 :=
        div_le_div_of_nonneg_right (by exact_mod_cast (hSubOrder.trans hNextOrder)) (by norm_num)
      have hOneSubUA : 0 ≤ 1 - (stripLow : ℚ) / 100000 := by
        have : (stripLow : ℚ) / 100000 ≤ 1 := hUAOne
        linarith
      have hNumP : 0 ≤ (1 - (stripLow : ℚ) / 100000) *
          (((nextHigh : ℚ) / 100000 - (subLow : ℚ) / 100000) + 1 / (mParam : ℚ)) :=
        mul_nonneg hOneSubUA (by linarith [show (0 : ℚ) ≤ 1 / (mParam : ℚ) by positivity])
      have hDivP : 0 ≤ ((1 - (stripLow : ℚ) / 100000) *
          (((nextHigh : ℚ) / 100000 - (subLow : ℚ) / 100000) + 1 / (mParam : ℚ))) /
          ((100000 + (subLow : ℚ) - 2 * (stripHigh : ℚ)) / 100000) :=
        div_nonneg hNumP (le_of_lt hDenP)
      positivity
    have hLinCoeffNonneg : 0 ≤ linCoeff := by
      change (0 : ℚ) ≤ (((mParam + 1) * 2 ^ stepIdx + 1 : ℕ) : ℚ)
      positivity
    have hStripRound := fixed_strip_cube_rounding_le hNGeTwo hUANonneg hUAOne hUBHalf hUBOne
      hCapCoeffNonneg hLinCoeffNonneg
      (by positivity : (0 : ℚ) ≤ (idxA : ℚ)) (by exact_mod_cast hALeB)
      hIdxAGe hIdxALe hIdxBGe hIdxBLe
    have hCapValDef : capVal = capCoeff * (n : ℚ) ^ 2 + linCoeff * (n : ℚ) := rfl
    rw [hCapValDef] at hSuffix
    have hQuadUpper :
        ((2 * (5 * 10 ^ 11 : ℚ) + (2 : ℚ) ^ 39 + 4) + 1 + 1 + (2 + linCoeff)) * (n : ℚ) ^ 2 ≤
          (scheduleQuadConst : ℚ) * (n : ℚ) ^ 2 := by
      have hCoeff :
          (2 * (5 * 10 ^ 11 : ℚ) + (2 : ℚ) ^ 39 + 4) + 1 + 1 + (2 + linCoeff) ≤
            (scheduleQuadConst : ℚ) := by
        have hPowLe : 2 ^ stepIdx ≤ 2 ^ 24 := Nat.pow_le_pow_right (by decide) hStepLe
        have hLinNat : (mParam + 1) * 2 ^ stepIdx + 1 ≤ 3000001 * 2 ^ 24 + 1 := by
          have hMLe : mParam + 1 ≤ 3000001 := by omega
          exact Nat.add_le_add_right (Nat.mul_le_mul hMLe hPowLe) 1
        have hLinRat : linCoeff ≤ ((3000001 * 2 ^ 24 + 1 : ℕ) : ℚ) := by
          dsimp [linCoeff]; exact_mod_cast hLinNat
        push_cast at hLinRat
        unfold scheduleQuadConst
        push_cast
        linarith [hLinRat, show (2 * (5 * 10 ^ 11 : ℚ) + (2 : ℚ) ^ 39 + 4) + 1 + 1 +
          (2 + (3000001 * (2 : ℚ) ^ 24 + 1)) ≤ (10 ^ 15 : ℚ) by norm_num]
      exact mul_le_mul_of_nonneg_right hCoeff (sq_nonneg (n : ℚ))
    have hQuadDist :
        ((2 * (5 * 10 ^ 11 : ℚ) + (2 : ℚ) ^ 39 + 4) + 1 + 1 + (2 + linCoeff)) * (n : ℚ) ^ 2 =
          (2 * (5 * 10 ^ 11 : ℚ) + (2 : ℚ) ^ 39 + 4) * (n : ℚ) ^ 2 + (n : ℚ) ^ 2 + (n : ℚ) ^ 2 +
            (2 + linCoeff) * (n : ℚ) ^ 2 := by ring
    rw [hQuadDist] at hQuadUpper
    have hCubicScaled := mul_le_mul_of_nonneg_right hCert
      (by positivity : (0 : ℚ) ≤ (n : ℚ) ^ 3)
    have hNetDist :
        fixedStripNetCubic stepIdx subLow subHigh nextHigh stripLow stripHigh mParam * (n : ℚ) ^ 3 =
          (7 / 48 : ℚ) * (n : ℚ) ^ 3 +
            ((3 * (38 : ℚ)) / (16 * (5 * 10 ^ 11 : ℚ)) + 1 / (8 * (2 : ℚ) ^ 39)) * (n : ℚ) ^ 3 -
            ((uBTarget ^ 3 - uATarget ^ 3) / 6 - (uBTarget - uATarget) * capCoeff) *
              (n : ℚ) ^ 3 := by
      dsimp [fixedStripNetCubic, uATarget, uBTarget, capCoeff]
      ring
    rw [hNetDist] at hCubicScaled
    linarith

/-- **Branch D (above-half corank at schedule end)**: if step 23 of the dyadic schedule
reaches corank at least `(50012 / 100000) n > n / 2`, Pin–Frankl from that corank onward saves
more than `1.5 * 10^{-5} n^3` while the prefix length is `O(n^2)`. -/
lemma Automaton.resetThreshold_le_above_half_corank {Q α : Type*}
    [Fintype Q] [DecidableEq Q] [Nonempty Q]
    (A : Automaton Q α) (hSync : A.IsSynchronizing)
    (hTopCorank : 50012 * Fintype.card Q ≤
      100000 * A.maxCorankAtLength
        (dyadicLengthSeq (Fintype.card Q ^ 2 / linearScale) (Fintype.card Q - 1) 23)) :
    (A.resetThreshold : ℚ) ≤
      (7 / 48 - 121 / 10 ^ 15 : ℚ) * (Fintype.card Q : ℚ) ^ 3 +
        (scheduleQuadConst : ℚ) * (Fintype.card Q : ℚ) ^ 2 := by
  set n := Fintype.card Q
  have hNPos : 1 ≤ n := Fintype.card_pos
  set topLen := dyadicLengthSeq (n ^ 2 / linearScale) (n - 1) 23
  rcases A.exists_word_maxCorankAtLength hSync topLen with ⟨v, hvLen, hvCorankEq, _⟩
  set corank := n - (A.image Finset.univ v).card
  have hCorankGe : 50012 * n ≤ 100000 * corank := by simpa [corank, hvCorankEq] using hTopCorank
  have hCorankLtN : corank < n := by
    have hImgPos : 1 ≤ (A.image Finset.univ v).card :=
      Finset.Nonempty.card_pos (A.image_nonempty Finset.univ_nonempty v)
    omega
  rw [← A.minCorankLength_pred_card_eq_resetThreshold,
    A.minCorankLength_eq_add_sum_corankGap hSync
      (by omega : corank ≤ n - 1) (by omega : n - 1 < n)]
  push_cast
  have hMinLeQuad : (A.minCorankLength corank : ℚ) ≤ (2 ^ 24 : ℚ) * (n : ℚ) ^ 2 := by
    have hCardAdd : (A.image Finset.univ v).card + corank ≤ n := by
      have hImgLe : (A.image Finset.univ v).card ≤ n := by simpa using A.card_image_le Finset.univ v
      omega
    have hMinNat := A.minCorankLength_le_of_card_add_le hCardAdd
    have hSeqPow := dyadicLengthSeq_le_pow (n ^ 2 / linearScale) n 23 hNPos
    have hDivLeSq : n ^ 2 / linearScale ≤ n ^ 2 := Nat.div_le_self _ _
    have hNLeSq : n ≤ n ^ 2 := by
      calc n = n * 1 := (mul_one n).symm
        _ ≤ n * n := Nat.mul_le_mul_left n hNPos
        _ = n ^ 2 := (sq n).symm
    have hNatBound : A.minCorankLength corank ≤ 2 ^ 24 * n ^ 2 := by
      have hTopBound : topLen + n ≤ 2 ^ 23 * (n ^ 2 + n ^ 2) :=
        hSeqPow.trans (Nat.mul_le_mul_left (2 ^ 23) (add_le_add hDivLeSq hNLeSq))
      have hEq : 2 ^ 23 * (n ^ 2 + n ^ 2) = 2 ^ 24 * n ^ 2 := by ring
      dsimp [topLen] at hvLen hTopBound
      omega
    exact_mod_cast hNatBound
  have hPF := A.sum_corankGap_with_subinterval_cap hSync
    (startIdx := corank) (idxA := corank) (idxB := corank) (capVal := 0)
    le_rfl le_rfl (by omega) (fun _ hr => by simp at hr)
  simp only [sub_self, zero_div, zero_mul, sub_zero] at hPF
  have hCRatGe : (50012 / 100000 : ℚ) * (n : ℚ) ≤ (corank : ℚ) := by
    have hCast : (50012 : ℚ) * (n : ℚ) ≤ 100000 * (corank : ℚ) := by exact_mod_cast hCorankGe
    linarith
  have hCubeGe : ((50012 / 100000 : ℚ) * (n : ℚ)) ^ 3 ≤ (corank : ℚ) ^ 3 :=
    pow_le_pow_left₀ (by positivity) hCRatGe 3
  have hCubicSaving :
      ((n : ℚ) ^ 3 - ((50012 / 100000 : ℚ) * (n : ℚ)) ^ 3) / 6 ≤
        (7 / 48 - 121 / 10 ^ 15 : ℚ) * (n : ℚ) ^ 3 := by
    have hCoeff : (1 - (50012 / 100000 : ℚ) ^ 3) / 6 ≤ 7 / 48 - 121 / 10 ^ 15 := by norm_num
    have hId : ((n : ℚ) ^ 3 - ((50012 / 100000 : ℚ) * (n : ℚ)) ^ 3) / 6 =
        ((1 - (50012 / 100000 : ℚ) ^ 3) / 6) * (n : ℚ) ^ 3 := by ring
    rw [hId]
    exact mul_le_mul_of_nonneg_right hCoeff (by positivity)
  have hQuadCoeff : (2 ^ 24 : ℚ) + 1 ≤ (scheduleQuadConst : ℚ) := by
    unfold scheduleQuadConst; push_cast; norm_num
  have hQuadScaled := mul_le_mul_of_nonneg_right hQuadCoeff (sq_nonneg (n : ℚ))
  linarith

/-- Tactic macro discharging all side conditions of `resetThreshold_le_fixed_subBin` by rational
normalization. -/
local macro "apply_subbin " hSC:ident hSync:ident hSub:ident
    step:num subLo:num subHi:num nextHi:num sLo:num sHi:num mVal:num
    hLoHyp:term "," hHiHyp:term "," hNextHyp:term : tactic =>
  `(tactic| exact Automaton.resetThreshold_le_fixed_subBin _ $hSC $hSync $hSub
      (stepIdx := $step) (subLow := $subLo) (subHigh := $subHi) (nextHigh := $nextHi)
      (stripLow := $sLo) (stripHigh := $sHi) (mParam := $mVal)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)
      $hLoHyp $hHiHyp $hNextHyp
      (by unfold fixedStripNetCubic fixedStripCapCoeff; push_cast; norm_num))

/-- **Branches C & D combined**: 23-step adaptive-width dyadic schedule covering all
strongly connected synchronizing DFAs with `linearScale * D(n - 1) ≤ n` and
`61 * n ≤ 250 * D(n^2 / linearScale)`. -/
theorem Automaton.resetThreshold_le_moderate_corank_schedule {Q α : Type*}
    [Fintype Q] [DecidableEq Q] [Nonempty Q]
    (A : Automaton Q α) (hSC : A.IsStronglyConnected) (hSync : A.IsSynchronizing)
    (hSubLinear : linearScale * A.maxCorankAtLength (Fintype.card Q - 1) ≤ Fintype.card Q)
    (hInitBand : 61 * Fintype.card Q ≤
      250 * A.maxCorankAtLength (Fintype.card Q ^ 2 / linearScale)) :
    (A.resetThreshold : ℚ) ≤
      (7 / 48 - 121 / 10 ^ 15 : ℚ) * (Fintype.card Q : ℚ) ^ 3 +
        (scheduleQuadConst : ℚ) * (Fintype.card Q : ℚ) ^ 2 := by
  set n := Fintype.card Q
  let cAt : ℕ → ℕ := fun k =>
    100000 * A.maxCorankAtLength (dyadicLengthSeq (n ^ 2 / linearScale) (n - 1) k)
  have hStart : 24400 * n ≤ cAt 0 := by
    dsimp [cAt, dyadicLengthSeq]
    have hMul := Nat.mul_le_mul_left 400 hInitBand
    linarith
  by_cases hStepA : 28380 * n ≤ cAt 1
  swap
  · have hNextLe : cAt 1 ≤ 28380 * n := le_of_lt (not_le.mp hStepA)
    have hCurTop : cAt 0 ≤ 28380 * n :=
      (Nat.mul_le_mul_left 100000 (A.maxCorankAtLength_mono (dyadicLengthSeq_mono _ _ 0))).trans hNextLe
    by_cases hSubAd : 27385 * n ≤ cAt 0
    · apply_subbin hSC hSync hSubLinear 0 27385 28380 28380 55705 56105 1069548 hSubAd, hCurTop, hNextLe
    have hUpperAd : cAt 0 ≤ 27385 * n := le_of_lt (not_le.mp hSubAd)
    by_cases hSubAc : 26390 * n ≤ cAt 0
    · apply_subbin hSC hSync hSubLinear 0 26390 27385 28380 54879 55279 1050110 hSubAc, hUpperAd, hNextLe
    have hUpperAc : cAt 0 ≤ 26390 * n := le_of_lt (not_le.mp hSubAc)
    by_cases hSubAb : 25395 * n ≤ cAt 0
    · apply_subbin hSC hSync hSubLinear 0 25395 26390 28380 53353 53753 997980 hSubAb, hUpperAc, hNextLe
    have hUpperAb : cAt 0 ≤ 25395 * n := le_of_lt (not_le.mp hSubAb)
    apply_subbin hSC hSync hSubLinear 0 24400 25395 28380 52027 52047 943718 hStart, hUpperAb, hNextLe
  by_cases hStepB : 31765 * n ≤ cAt 2
  swap
  · have hNextLe : cAt 2 ≤ 31765 * n := le_of_lt (not_le.mp hStepB)
    have hCurTop : cAt 1 ≤ 31765 * n :=
      (Nat.mul_le_mul_left 100000 (A.maxCorankAtLength_mono (dyadicLengthSeq_mono _ _ 1))).trans hNextLe
    by_cases hSubBd : 30918 * n ≤ cAt 1
    · apply_subbin hSC hSync hSubLinear 1 30918 31765 31765 58514 58914 804886 hSubBd, hCurTop, hNextLe
    have hUpperBd : cAt 1 ≤ 30918 * n := le_of_lt (not_le.mp hSubBd)
    by_cases hSubBc : 30072 * n ≤ cAt 1
    · apply_subbin hSC hSync hSubLinear 1 30072 30918 31765 57811 58211 790725 hSubBc, hUpperBd, hNextLe
    have hUpperBc : cAt 1 ≤ 30072 * n := le_of_lt (not_le.mp hSubBc)
    by_cases hSubBb : 29226 * n ≤ cAt 1
    · apply_subbin hSC hSync hSubLinear 1 29226 30072 31765 56209 56609 740004 hSubBb, hUpperBc, hNextLe
    have hUpperBb : cAt 1 ≤ 29226 * n := le_of_lt (not_le.mp hSubBb)
    apply_subbin hSC hSync hSubLinear 1 28380 29226 31765 55207 55227 703505 hStepA, hUpperBb, hNextLe
  by_cases hStepC : 34616 * n ≤ cAt 3
  swap
  · have hNextLe : cAt 3 ≤ 34616 * n := le_of_lt (not_le.mp hStepC)
    have hCurTop : cAt 2 ≤ 34616 * n :=
      (Nat.mul_le_mul_left 100000 (A.maxCorankAtLength_mono (dyadicLengthSeq_mono _ _ 2))).trans hNextLe
    by_cases hSubCd : 33903 * n ≤ cAt 2
    · apply_subbin hSC hSync hSubLinear 2 33903 34616 34616 60881 61281 604017 hSubCd, hCurTop, hNextLe
    have hUpperCd : cAt 2 ≤ 33903 * n := le_of_lt (not_le.mp hSubCd)
    by_cases hSubCc : 33190 * n ≤ cAt 2
    · apply_subbin hSC hSync hSubLinear 2 33190 33903 34616 60289 60689 593796 hSubCc, hUpperCd, hNextLe
    have hUpperCc : cAt 2 ≤ 33190 * n := le_of_lt (not_le.mp hSubCc)
    by_cases hSubCb : 32477 * n ≤ cAt 2
    · apply_subbin hSC hSync hSubLinear 2 32477 33190 34616 58797 59197 551578 hSubCb, hUpperCc, hNextLe
    have hUpperCb : cAt 2 ≤ 32477 * n := le_of_lt (not_le.mp hSubCb)
    apply_subbin hSC hSync hSubLinear 2 31765 32477 34616 57905 57925 522195 hStepB, hUpperCb, hNextLe
  by_cases hStepD : 37009 * n ≤ cAt 4
  swap
  · have hNextLe : cAt 4 ≤ 37009 * n := le_of_lt (not_le.mp hStepD)
    have hCurTop : cAt 3 ≤ 37009 * n :=
      (Nat.mul_le_mul_left 100000 (A.maxCorankAtLength_mono (dyadicLengthSeq_mono _ _ 3))).trans hNextLe
    by_cases hSubDd : 36410 * n ≤ cAt 3
    · apply_subbin hSC hSync hSubLinear 3 36410 37009 37009 62867 63267 452180 hSubDd, hCurTop, hNextLe
    have hUpperDd : cAt 3 ≤ 36410 * n := le_of_lt (not_le.mp hSubDd)
    by_cases hSubDc : 35812 * n ≤ cAt 3
    · apply_subbin hSC hSync hSubLinear 3 35812 36410 37009 62370 62770 444796 hSubDc, hUpperDd, hNextLe
    have hUpperDc : cAt 3 ≤ 35812 * n := le_of_lt (not_le.mp hSubDc)
    by_cases hSubDb : 35214 * n ≤ cAt 3
    · apply_subbin hSC hSync hSubLinear 3 35214 35812 37009 60673 61073 401749 hSubDb, hUpperDc, hNextLe
    have hUpperDb : cAt 3 ≤ 35214 * n := le_of_lt (not_le.mp hSubDb)
    apply_subbin hSC hSync hSubLinear 3 34616 35214 37009 60177 60197 386173 hStepC, hUpperDb, hNextLe
  by_cases hStepE : 39017 * n ≤ cAt 5
  swap
  · have hNextLe : cAt 5 ≤ 39017 * n := le_of_lt (not_le.mp hStepE)
    have hCurTop : cAt 4 ≤ 39017 * n :=
      (Nat.mul_le_mul_left 100000 (A.maxCorankAtLength_mono (dyadicLengthSeq_mono _ _ 4))).trans hNextLe
    by_cases hSubEd : 38515 * n ≤ cAt 4
    · apply_subbin hSC hSync hSubLinear 4 38515 39017 39017 64534 64934 337780 hSubEd, hCurTop, hNextLe
    have hUpperEd : cAt 4 ≤ 38515 * n := le_of_lt (not_le.mp hSubEd)
    by_cases hSubEc : 38013 * n ≤ cAt 4
    · apply_subbin hSC hSync hSubLinear 4 38013 38515 39017 63817 64217 323240 hSubEc, hUpperEd, hNextLe
    have hUpperEc : cAt 4 ≤ 38013 * n := le_of_lt (not_le.mp hSubEc)
    by_cases hSubEb : 37511 * n ≤ cAt 4
    · apply_subbin hSC hSync hSubLinear 4 37511 38013 39017 62500 62900 296767 hSubEb, hUpperEc, hNextLe
    have hUpperEb : cAt 4 ≤ 37511 * n := le_of_lt (not_le.mp hSubEb)
    apply_subbin hSC hSync hSubLinear 4 37009 37511 39017 62084 62104 284607 hStepD, hUpperEb, hNextLe
  by_cases hStepF : 40706 * n ≤ cAt 6
  swap
  · have hNextLe : cAt 6 ≤ 40706 * n := le_of_lt (not_le.mp hStepF)
    have hCurTop : cAt 5 ≤ 40706 * n :=
      (Nat.mul_le_mul_left 100000 (A.maxCorankAtLength_mono (dyadicLengthSeq_mono _ _ 5))).trans hNextLe
    by_cases hSubFd : 40283 * n ≤ cAt 5
    · apply_subbin hSC hSync hSubLinear 5 40283 40706 40706 65935 66335 251828 hSubFd, hCurTop, hNextLe
    have hUpperFd : cAt 5 ≤ 40283 * n := le_of_lt (not_le.mp hSubFd)
    by_cases hSubFc : 39861 * n ≤ cAt 5
    · apply_subbin hSC hSync hSubLinear 5 39861 40283 40706 65284 65684 240130 hSubFc, hUpperFd, hNextLe
    have hUpperFc : cAt 5 ≤ 39861 * n := le_of_lt (not_le.mp hSubFc)
    by_cases hSubFb : 39439 * n ≤ cAt 5
    · apply_subbin hSC hSync hSubLinear 5 39439 39861 40706 64034 64434 218566 hSubFb, hUpperFc, hNextLe
    have hUpperFb : cAt 5 ≤ 39439 * n := le_of_lt (not_le.mp hSubFb)
    apply_subbin hSC hSync hSubLinear 5 39017 39439 40706 63684 63704 209086 hStepE, hUpperFb, hNextLe
  by_cases hStepG : 42133 * n ≤ cAt 7
  swap
  · have hNextLe : cAt 7 ≤ 42133 * n := le_of_lt (not_le.mp hStepG)
    have hCurTop : cAt 6 ≤ 42133 * n :=
      (Nat.mul_le_mul_left 100000 (A.maxCorankAtLength_mono (dyadicLengthSeq_mono _ _ 6))).trans hNextLe
    by_cases hSubGd : 41776 * n ≤ cAt 6
    · apply_subbin hSC hSync hSubLinear 6 41776 42133 42133 67120 67520 187442 hSubGd, hCurTop, hNextLe
    have hUpperGd : cAt 6 ≤ 41776 * n := le_of_lt (not_le.mp hSubGd)
    by_cases hSubGc : 41419 * n ≤ cAt 6
    · apply_subbin hSC hSync hSubLinear 6 41419 41776 42133 66524 66924 178053 hSubGc, hUpperGd, hNextLe
    have hUpperGc : cAt 6 ≤ 41419 * n := le_of_lt (not_le.mp hSubGc)
    by_cases hSubGb : 41062 * n ≤ cAt 6
    · apply_subbin hSC hSync hSubLinear 6 41062 41419 42133 65327 65727 160543 hSubGb, hUpperGc, hNextLe
    have hUpperGb : cAt 6 ≤ 41062 * n := le_of_lt (not_le.mp hSubGb)
    apply_subbin hSC hSync hSubLinear 6 40706 41062 42133 65031 65051 153168 hStepF, hUpperGb, hNextLe
  by_cases hStepH : 43344 * n ≤ cAt 8
  swap
  · have hNextLe : cAt 8 ≤ 43344 * n := le_of_lt (not_le.mp hStepH)
    have hCurTop : cAt 7 ≤ 43344 * n :=
      (Nat.mul_le_mul_left 100000 (A.maxCorankAtLength_mono (dyadicLengthSeq_mono _ _ 7))).trans hNextLe
    by_cases hSubHd : 43041 * n ≤ cAt 7
    · apply_subbin hSC hSync hSubLinear 7 43041 43344 43344 68125 68525 139283 hSubHd, hCurTop, hNextLe
    have hUpperHd : cAt 7 ≤ 43041 * n := le_of_lt (not_le.mp hSubHd)
    by_cases hSubHc : 42738 * n ≤ cAt 7
    · apply_subbin hSC hSync hSubLinear 7 42738 43041 43344 67574 67974 131743 hSubHc, hUpperHd, hNextLe
    have hUpperHc : cAt 7 ≤ 42738 * n := le_of_lt (not_le.mp hSubHc)
    by_cases hSubHb : 42435 * n ≤ cAt 7
    · apply_subbin hSC hSync hSubLinear 7 42435 42738 43344 66422 66822 117629 hSubHb, hUpperHc, hNextLe
    have hUpperHb : cAt 7 ≤ 42435 * n := le_of_lt (not_le.mp hSubHb)
    apply_subbin hSC hSync hSubLinear 7 42133 42435 43344 66171 66191 111922 hStepG, hUpperHb, hNextLe
  by_cases hStepI : 44378 * n ≤ cAt 9
  swap
  · have hNextLe : cAt 9 ≤ 44378 * n := le_of_lt (not_le.mp hStepI)
    have hCurTop : cAt 8 ≤ 44378 * n :=
      (Nat.mul_le_mul_left 100000 (A.maxCorankAtLength_mono (dyadicLengthSeq_mono _ _ 8))).trans hNextLe
    by_cases hSubId : 44119 * n ≤ cAt 8
    · apply_subbin hSC hSync hSubLinear 8 44119 44378 44378 68983 69383 103347 hSubId, hCurTop, hNextLe
    have hUpperId : cAt 8 ≤ 44119 * n := le_of_lt (not_le.mp hSubId)
    by_cases hSubIc : 43861 * n ≤ cAt 8
    · apply_subbin hSC hSync hSubLinear 8 43861 44119 44378 68268 68668 94550 hSubIc, hUpperId, hNextLe
    have hUpperIc : cAt 8 ≤ 43861 * n := le_of_lt (not_le.mp hSubIc)
    by_cases hSubIb : 43602 * n ≤ cAt 8
    · apply_subbin hSC hSync hSubLinear 8 43602 43861 44378 67354 67754 85988 hSubIb, hUpperIc, hNextLe
    have hUpperIb : cAt 8 ≤ 43602 * n := le_of_lt (not_le.mp hSubIb)
    apply_subbin hSC hSync hSubLinear 8 43344 43602 44378 67139 67159 81583 hStepH, hUpperIb, hNextLe
  by_cases hStepJ : 45265 * n ≤ cAt 10
  swap
  · have hNextLe : cAt 10 ≤ 45265 * n := le_of_lt (not_le.mp hStepJ)
    have hCurTop : cAt 9 ≤ 45265 * n :=
      (Nat.mul_le_mul_left 100000 (A.maxCorankAtLength_mono (dyadicLengthSeq_mono _ _ 9))).trans hNextLe
    by_cases hSubJd : 45043 * n ≤ cAt 9
    · apply_subbin hSC hSync hSubLinear 9 45043 45265 45265 69719 70119 76569 hSubJd, hCurTop, hNextLe
    have hUpperJd : cAt 9 ≤ 45043 * n := le_of_lt (not_le.mp hSubJd)
    by_cases hSubJc : 44821 * n ≤ cAt 9
    · apply_subbin hSC hSync hSubLinear 9 44821 45043 45265 69035 69435 69494 hSubJc, hUpperJd, hNextLe
    have hUpperJc : cAt 9 ≤ 44821 * n := le_of_lt (not_le.mp hSubJc)
    by_cases hSubJb : 44599 * n ≤ cAt 9
    · apply_subbin hSC hSync hSubLinear 9 44599 44821 45265 68151 68551 62720 hSubJb, hUpperJc, hNextLe
    have hUpperJb : cAt 9 ≤ 44599 * n := le_of_lt (not_le.mp hSubJb)
    apply_subbin hSC hSync hSubLinear 9 44378 44599 45265 67967 67987 59340 hStepI, hUpperJb, hNextLe
  by_cases hStepK : 46045 * n ≤ cAt 11
  swap
  · have hNextLe : cAt 11 ≤ 46045 * n := le_of_lt (not_le.mp hStepK)
    have hCurTop : cAt 10 ≤ 46045 * n :=
      (Nat.mul_le_mul_left 100000 (A.maxCorankAtLength_mono (dyadicLengthSeq_mono _ _ 10))).trans hNextLe
    by_cases hSubKf : 45915 * n ≤ cAt 10
    · apply_subbin hSC hSync hSubLinear 10 45915 46045 46045 70367 70767 56321 hSubKf, hCurTop, hNextLe
    have hUpperKf : cAt 10 ≤ 45915 * n := le_of_lt (not_le.mp hSubKf)
    by_cases hSubKe : 45785 * n ≤ cAt 10
    · apply_subbin hSC hSync hSubLinear 10 45785 45915 46045 70259 70659 55840 hSubKe, hUpperKf, hNextLe
    have hUpperKe : cAt 10 ≤ 45785 * n := le_of_lt (not_le.mp hSubKe)
    by_cases hSubKd : 45655 * n ≤ cAt 10
    · apply_subbin hSC hSync hSubLinear 10 45655 45785 46045 69651 70051 50558 hSubKd, hUpperKe, hNextLe
    have hUpperKd : cAt 10 ≤ 45655 * n := le_of_lt (not_le.mp hSubKd)
    by_cases hSubKc : 45525 * n ≤ cAt 10
    · apply_subbin hSC hSync hSubLinear 10 45525 45655 46045 69143 69543 47310 hSubKc, hUpperKd, hNextLe
    have hUpperKc : cAt 10 ≤ 45525 * n := le_of_lt (not_le.mp hSubKc)
    by_cases hSubKb : 45395 * n ≤ cAt 10
    · apply_subbin hSC hSync hSubLinear 10 45395 45525 46045 68735 69135 45240 hSubKb, hUpperKc, hNextLe
    have hUpperKb : cAt 10 ≤ 45395 * n := le_of_lt (not_le.mp hSubKb)
    apply_subbin hSC hSync hSubLinear 10 45265 45395 46045 68627 68647 42817 hStepJ, hUpperKb, hNextLe
  by_cases hStepL : 46719 * n ≤ cAt 12
  swap
  · have hNextLe : cAt 12 ≤ 46719 * n := le_of_lt (not_le.mp hStepL)
    have hCurTop : cAt 11 ≤ 46719 * n :=
      (Nat.mul_le_mul_left 100000 (A.maxCorankAtLength_mono (dyadicLengthSeq_mono _ _ 11))).trans hNextLe
    by_cases hSubLf : 46606 * n ≤ cAt 11
    · apply_subbin hSC hSync hSubLinear 11 46606 46719 46719 70926 71326 41668 hSubLf, hCurTop, hNextLe
    have hUpperLf : cAt 11 ≤ 46606 * n := le_of_lt (not_le.mp hSubLf)
    by_cases hSubLe : 46494 * n ≤ cAt 11
    · apply_subbin hSC hSync hSubLinear 11 46494 46606 46719 70832 71232 41316 hSubLe, hUpperLf, hNextLe
    have hUpperLe : cAt 11 ≤ 46494 * n := le_of_lt (not_le.mp hSubLe)
    by_cases hSubLd : 46382 * n ≤ cAt 11
    · apply_subbin hSC hSync hSubLinear 11 46382 46494 46719 70240 70640 37069 hSubLd, hUpperLe, hNextLe
    have hUpperLd : cAt 11 ≤ 46382 * n := le_of_lt (not_le.mp hSubLd)
    by_cases hSubLc : 46269 * n ≤ cAt 11
    · apply_subbin hSC hSync hSubLinear 11 46269 46382 46719 69747 70147 34517 hSubLc, hUpperLd, hNextLe
    have hUpperLc : cAt 11 ≤ 46269 * n := le_of_lt (not_le.mp hSubLc)
    by_cases hSubLb : 46157 * n ≤ cAt 11
    · apply_subbin hSC hSync hSubLinear 11 46157 46269 46719 69353 69753 32908 hSubLb, hUpperLc, hNextLe
    have hUpperLb : cAt 11 ≤ 46157 * n := le_of_lt (not_le.mp hSubLb)
    apply_subbin hSC hSync hSubLinear 11 46045 46157 46719 69560 69580 32216 hStepK, hUpperLb, hNextLe
  by_cases hStepM : 47305 * n ≤ cAt 13
  swap
  · have hNextLe : cAt 13 ≤ 47305 * n := le_of_lt (not_le.mp hStepM)
    have hCurTop : cAt 12 ≤ 47305 * n :=
      (Nat.mul_le_mul_left 100000 (A.maxCorankAtLength_mono (dyadicLengthSeq_mono _ _ 12))).trans hNextLe
    by_cases hSubMf : 47207 * n ≤ cAt 12
    · apply_subbin hSC hSync hSubLinear 12 47207 47305 47305 71413 71813 30793 hSubMf, hCurTop, hNextLe
    have hUpperMf : cAt 12 ≤ 47207 * n := le_of_lt (not_le.mp hSubMf)
    by_cases hSubMe : 47109 * n ≤ cAt 12
    · apply_subbin hSC hSync hSubLinear 12 47109 47207 47305 71331 71731 30541 hSubMe, hUpperMf, hNextLe
    have hUpperMe : cAt 12 ≤ 47109 * n := le_of_lt (not_le.mp hSubMe)
    by_cases hSubMd : 47012 * n ≤ cAt 12
    · apply_subbin hSC hSync hSubLinear 12 47012 47109 47305 70750 71150 27126 hSubMd, hUpperMe, hNextLe
    have hUpperMd : cAt 12 ≤ 47012 * n := le_of_lt (not_le.mp hSubMd)
    by_cases hSubMc : 46914 * n ≤ cAt 12
    · apply_subbin hSC hSync hSubLinear 12 46914 47012 47305 70269 70669 25128 hSubMc, hUpperMd, hNextLe
    have hUpperMc : cAt 12 ≤ 46914 * n := le_of_lt (not_le.mp hSubMc)
    by_cases hSubMb : 46816 * n ≤ cAt 12
    · apply_subbin hSC hSync hSubLinear 12 46816 46914 47305 69888 70288 23893 hSubMb, hUpperMc, hNextLe
    have hUpperMb : cAt 12 ≤ 46816 * n := le_of_lt (not_le.mp hSubMb)
    apply_subbin hSC hSync hSubLinear 12 46719 46816 47305 70107 70127 23376 hStepL, hUpperMb, hNextLe
  by_cases hStepN : 47816 * n ≤ cAt 14
  swap
  · have hNextLe : cAt 14 ≤ 47816 * n := le_of_lt (not_le.mp hStepN)
    have hCurTop : cAt 13 ≤ 47816 * n :=
      (Nat.mul_le_mul_left 100000 (A.maxCorankAtLength_mono (dyadicLengthSeq_mono _ _ 13))).trans hNextLe
    by_cases hSubNf : 47730 * n ≤ cAt 13
    · apply_subbin hSC hSync hSubLinear 13 47730 47816 47816 71837 72237 22724 hSubNf, hCurTop, hNextLe
    have hUpperNf : cAt 13 ≤ 47730 * n := le_of_lt (not_le.mp hSubNf)
    by_cases hSubNe : 47645 * n ≤ cAt 13
    · apply_subbin hSC hSync hSubLinear 13 47645 47730 47816 71765 72165 22540 hSubNe, hUpperNf, hNextLe
    have hUpperNe : cAt 13 ≤ 47645 * n := le_of_lt (not_le.mp hSubNe)
    by_cases hSubNd : 47560 * n ≤ cAt 13
    · apply_subbin hSC hSync hSubLinear 13 47560 47645 47816 71195 71595 19820 hSubNd, hUpperNe, hNextLe
    have hUpperNd : cAt 13 ≤ 47560 * n := le_of_lt (not_le.mp hSubNd)
    by_cases hSubNc : 47475 * n ≤ cAt 13
    · apply_subbin hSC hSync hSubLinear 13 47475 47560 47816 70724 71124 18262 hSubNc, hUpperNd, hNextLe
    have hUpperNc : cAt 13 ≤ 47475 * n := le_of_lt (not_le.mp hSubNc)
    by_cases hSubNb : 47390 * n ≤ cAt 13
    · apply_subbin hSC hSync hSubLinear 13 47390 47475 47816 70354 70754 17316 hSubNb, hUpperNc, hNextLe
    have hUpperNb : cAt 13 ≤ 47390 * n := le_of_lt (not_le.mp hSubNb)
    apply_subbin hSC hSync hSubLinear 13 47305 47390 47816 70583 70603 16932 hStepM, hUpperNb, hNextLe
  by_cases hStepO : 48263 * n ≤ cAt 15
  swap
  · have hNextLe : cAt 15 ≤ 48263 * n := le_of_lt (not_le.mp hStepO)
    have hCurTop : cAt 14 ≤ 48263 * n :=
      (Nat.mul_le_mul_left 100000 (A.maxCorankAtLength_mono (dyadicLengthSeq_mono _ _ 14))).trans hNextLe
    by_cases hSubOf : 48188 * n ≤ cAt 14
    · apply_subbin hSC hSync hSubLinear 14 48188 48263 48263 72208 72608 16745 hSubOf, hCurTop, hNextLe
    have hUpperOf : cAt 14 ≤ 48188 * n := le_of_lt (not_le.mp hSubOf)
    by_cases hSubOe : 48114 * n ≤ cAt 14
    · apply_subbin hSC hSync hSubLinear 14 48114 48188 48263 71846 72246 15261 hSubOe, hUpperOf, hNextLe
    have hUpperOe : cAt 14 ≤ 48114 * n := le_of_lt (not_le.mp hSubOe)
    by_cases hSubOd : 48039 * n ≤ cAt 14
    · apply_subbin hSC hSync hSubLinear 14 48039 48114 48263 71584 71984 14456 hSubOd, hUpperOe, hNextLe
    have hUpperOd : cAt 14 ≤ 48039 * n := le_of_lt (not_le.mp hSubOd)
    by_cases hSubOc : 47965 * n ≤ cAt 14
    · apply_subbin hSC hSync hSubLinear 14 47965 48039 48263 71322 71722 13776 hSubOc, hUpperOd, hNextLe
    have hUpperOc : cAt 14 ≤ 47965 * n := le_of_lt (not_le.mp hSubOc)
    by_cases hSubOb : 47890 * n ≤ cAt 14
    · apply_subbin hSC hSync hSubLinear 14 47890 47965 48263 70760 71160 12527 hSubOb, hUpperOc, hNextLe
    have hUpperOb : cAt 14 ≤ 47890 * n := le_of_lt (not_le.mp hSubOb)
    apply_subbin hSC hSync hSubLinear 14 47816 47890 48263 70998 71018 12243 hStepN, hUpperOb, hNextLe
  by_cases hStepP : 48653 * n ≤ cAt 16
  swap
  · have hNextLe : cAt 16 ≤ 48653 * n := le_of_lt (not_le.mp hStepP)
    have hCurTop : cAt 15 ≤ 48653 * n :=
      (Nat.mul_le_mul_left 100000 (A.maxCorankAtLength_mono (dyadicLengthSeq_mono _ _ 15))).trans hNextLe
    by_cases hSubPf : 48588 * n ≤ cAt 15
    · apply_subbin hSC hSync hSubLinear 15 48588 48653 48653 72531 72931 12316 hSubPf, hCurTop, hNextLe
    have hUpperPf : cAt 15 ≤ 48588 * n := le_of_lt (not_le.mp hSubPf)
    by_cases hSubPe : 48523 * n ≤ cAt 15
    · apply_subbin hSC hSync hSubLinear 15 48523 48588 48653 72178 72578 11149 hSubPe, hUpperPf, hNextLe
    have hUpperPe : cAt 15 ≤ 48523 * n := le_of_lt (not_le.mp hSubPe)
    by_cases hSubPd : 48458 * n ≤ cAt 15
    · apply_subbin hSC hSync hSubLinear 15 48458 48523 48653 71924 72324 10525 hSubPd, hUpperPe, hNextLe
    have hUpperPd : cAt 15 ≤ 48458 * n := le_of_lt (not_le.mp hSubPd)
    by_cases hSubPc : 48393 * n ≤ cAt 15
    · apply_subbin hSC hSync hSubLinear 15 48393 48458 48653 71670 72070 10003 hSubPc, hUpperPd, hNextLe
    have hUpperPc : cAt 15 ≤ 48393 * n := le_of_lt (not_le.mp hSubPc)
    by_cases hSubPb : 48328 * n ≤ cAt 15
    · apply_subbin hSC hSync hSubLinear 15 48328 48393 48653 71416 71816 9559 hSubPb, hUpperPc, hNextLe
    have hUpperPb : cAt 15 ≤ 48328 * n := le_of_lt (not_le.mp hSubPb)
    apply_subbin hSC hSync hSubLinear 15 48263 48328 48653 71362 71382 8839 hStepO, hUpperPb, hNextLe
  by_cases hStepQ : 48992 * n ≤ cAt 17
  swap
  · have hNextLe : cAt 17 ≤ 48992 * n := le_of_lt (not_le.mp hStepQ)
    have hCurTop : cAt 16 ≤ 48992 * n :=
      (Nat.mul_le_mul_left 100000 (A.maxCorankAtLength_mono (dyadicLengthSeq_mono _ _ 16))).trans hNextLe
    by_cases hSubQf : 48935 * n ≤ cAt 16
    · apply_subbin hSC hSync hSubLinear 16 48935 48992 48992 72813 73213 9046 hSubQf, hCurTop, hNextLe
    have hUpperQf : cAt 16 ≤ 48935 * n := le_of_lt (not_le.mp hSubQf)
    by_cases hSubQe : 48879 * n ≤ cAt 16
    · apply_subbin hSC hSync hSubLinear 16 48879 48935 48992 72466 72866 8126 hSubQe, hUpperQf, hNextLe
    have hUpperQe : cAt 16 ≤ 48879 * n := le_of_lt (not_le.mp hSubQe)
    by_cases hSubQd : 48822 * n ≤ cAt 16
    · apply_subbin hSC hSync hSubLinear 16 48822 48879 48992 72219 72619 7646 hSubQd, hUpperQe, hNextLe
    have hUpperQd : cAt 16 ≤ 48822 * n := le_of_lt (not_le.mp hSubQd)
    by_cases hSubQc : 48766 * n ≤ cAt 16
    · apply_subbin hSC hSync hSubLinear 16 48766 48822 48992 71972 72372 7248 hSubQc, hUpperQd, hNextLe
    have hUpperQc : cAt 16 ≤ 48766 * n := le_of_lt (not_le.mp hSubQc)
    by_cases hSubQb : 48709 * n ≤ cAt 16
    · apply_subbin hSC hSync hSubLinear 16 48709 48766 48992 71725 72125 6912 hSubQb, hUpperQc, hNextLe
    have hUpperQb : cAt 16 ≤ 48709 * n := le_of_lt (not_le.mp hSubQb)
    apply_subbin hSC hSync hSubLinear 16 48653 48709 48992 71878 71898 6603 hStepP, hUpperQb, hNextLe
  by_cases hStepR : 49284 * n ≤ cAt 18
  swap
  · have hNextLe : cAt 18 ≤ 49284 * n := le_of_lt (not_le.mp hStepR)
    have hCurTop : cAt 17 ≤ 49284 * n :=
      (Nat.mul_le_mul_left 100000 (A.maxCorankAtLength_mono (dyadicLengthSeq_mono _ _ 17))).trans hNextLe
    by_cases hSubRf : 49235 * n ≤ cAt 17
    · apply_subbin hSC hSync hSubLinear 17 49235 49284 49284 73055 73455 6625 hSubRf, hCurTop, hNextLe
    have hUpperRf : cAt 17 ≤ 49235 * n := le_of_lt (not_le.mp hSubRf)
    by_cases hSubRe : 49186 * n ≤ cAt 17
    · apply_subbin hSC hSync hSubLinear 17 49186 49235 49284 72715 73115 5911 hSubRe, hUpperRf, hNextLe
    have hUpperRe : cAt 17 ≤ 49186 * n := le_of_lt (not_le.mp hSubRe)
    by_cases hSubRd : 49138 * n ≤ cAt 17
    · apply_subbin hSC hSync hSubLinear 17 49138 49186 49284 72474 72874 5542 hSubRd, hUpperRe, hNextLe
    have hUpperRd : cAt 17 ≤ 49138 * n := le_of_lt (not_le.mp hSubRd)
    by_cases hSubRc : 49089 * n ≤ cAt 17
    · apply_subbin hSC hSync hSubLinear 17 49089 49138 49284 72234 72634 5242 hSubRc, hUpperRd, hNextLe
    have hUpperRc : cAt 17 ≤ 49089 * n := le_of_lt (not_le.mp hSubRc)
    by_cases hSubRb : 49040 * n ≤ cAt 17
    · apply_subbin hSC hSync hSubLinear 17 49040 49089 49284 71993 72393 4988 hSubRb, hUpperRc, hNextLe
    have hUpperRb : cAt 17 ≤ 49040 * n := le_of_lt (not_le.mp hSubRb)
    apply_subbin hSC hSync hSubLinear 17 48992 49040 49284 72153 72173 4758 hStepQ, hUpperRb, hNextLe
  by_cases hStepS : 49531 * n ≤ cAt 19
  swap
  · have hNextLe : cAt 19 ≤ 49531 * n := le_of_lt (not_le.mp hStepS)
    have hCurTop : cAt 18 ≤ 49531 * n :=
      (Nat.mul_le_mul_left 100000 (A.maxCorankAtLength_mono (dyadicLengthSeq_mono _ _ 18))).trans hNextLe
    by_cases hSubSf : 49489 * n ≤ cAt 18
    · apply_subbin hSC hSync hSubLinear 18 49489 49531 49531 73260 73660 4837 hSubSf, hCurTop, hNextLe
    have hUpperSf : cAt 18 ≤ 49489 * n := le_of_lt (not_le.mp hSubSf)
    by_cases hSubSe : 49448 * n ≤ cAt 18
    · apply_subbin hSC hSync hSubLinear 18 49448 49489 49531 72925 73325 4285 hSubSe, hUpperSf, hNextLe
    have hUpperSe : cAt 18 ≤ 49448 * n := le_of_lt (not_le.mp hSubSe)
    by_cases hSubSd : 49407 * n ≤ cAt 18
    · apply_subbin hSC hSync hSubLinear 18 49407 49448 49531 72691 73091 4007 hSubSd, hUpperSe, hNextLe
    have hUpperSd : cAt 18 ≤ 49407 * n := le_of_lt (not_le.mp hSubSd)
    by_cases hSubSc : 49366 * n ≤ cAt 18
    · apply_subbin hSC hSync hSubLinear 18 49366 49407 49531 72457 72857 3781 hSubSc, hUpperSd, hNextLe
    have hUpperSc : cAt 18 ≤ 49366 * n := le_of_lt (not_le.mp hSubSc)
    by_cases hSubSb : 49325 * n ≤ cAt 18
    · apply_subbin hSC hSync hSubLinear 18 49325 49366 49531 72223 72623 3592 hSubSb, hUpperSc, hNextLe
    have hUpperSb : cAt 18 ≤ 49325 * n := le_of_lt (not_le.mp hSubSb)
    apply_subbin hSC hSync hSubLinear 18 49284 49325 49531 72389 72409 3422 hStepR, hUpperSb, hNextLe
  by_cases hStepT : 49732 * n ≤ cAt 20
  swap
  · have hNextLe : cAt 20 ≤ 49732 * n := le_of_lt (not_le.mp hStepT)
    have hCurTop : cAt 19 ≤ 49732 * n :=
      (Nat.mul_le_mul_left 100000 (A.maxCorankAtLength_mono (dyadicLengthSeq_mono _ _ 19))).trans hNextLe
    by_cases hSubTf : 49698 * n ≤ cAt 19
    · apply_subbin hSC hSync hSubLinear 19 49698 49732 49732 73427 73827 3516 hSubTf, hCurTop, hNextLe
    have hUpperTf : cAt 19 ≤ 49698 * n := le_of_lt (not_le.mp hSubTf)
    by_cases hSubTe : 49665 * n ≤ cAt 19
    · apply_subbin hSC hSync hSubLinear 19 49665 49698 49732 73099 73499 3096 hSubTe, hUpperTf, hNextLe
    have hUpperTe : cAt 19 ≤ 49665 * n := le_of_lt (not_le.mp hSubTe)
    by_cases hSubTd : 49631 * n ≤ cAt 19
    · apply_subbin hSC hSync hSubLinear 19 49631 49665 49732 72871 73271 2889 hSubTd, hUpperTe, hNextLe
    have hUpperTd : cAt 19 ≤ 49631 * n := le_of_lt (not_le.mp hSubTd)
    by_cases hSubTc : 49598 * n ≤ cAt 19
    · apply_subbin hSC hSync hSubLinear 19 49598 49631 49732 72643 73043 2720 hSubTc, hUpperTd, hNextLe
    have hUpperTc : cAt 19 ≤ 49598 * n := le_of_lt (not_le.mp hSubTc)
    by_cases hSubTb : 49564 * n ≤ cAt 19
    · apply_subbin hSC hSync hSubLinear 19 49564 49598 49732 72716 72916 2635 hSubTb, hUpperTc, hNextLe
    have hUpperTb : cAt 19 ≤ 49564 * n := le_of_lt (not_le.mp hSubTb)
    apply_subbin hSC hSync hSubLinear 19 49531 49564 49732 72688 72708 2510 hStepS, hUpperTb, hNextLe
  by_cases hStepU : 49884 * n ≤ cAt 21
  swap
  · have hNextLe : cAt 21 ≤ 49884 * n := le_of_lt (not_le.mp hStepU)
    have hCurTop : cAt 20 ≤ 49884 * n :=
      (Nat.mul_le_mul_left 100000 (A.maxCorankAtLength_mono (dyadicLengthSeq_mono _ _ 20))).trans hNextLe
    by_cases hSubUf : 49858 * n ≤ cAt 20
    · apply_subbin hSC hSync hSubLinear 20 49858 49884 49884 73553 73953 2540 hSubUf, hCurTop, hNextLe
    have hUpperUf : cAt 20 ≤ 49858 * n := le_of_lt (not_le.mp hSubUf)
    by_cases hSubUe : 49833 * n ≤ cAt 20
    · apply_subbin hSC hSync hSubLinear 20 49833 49858 49884 73232 73632 2227 hSubUe, hUpperUf, hNextLe
    have hUpperUe : cAt 20 ≤ 49833 * n := le_of_lt (not_le.mp hSubUe)
    by_cases hSubUd : 49808 * n ≤ cAt 20
    · apply_subbin hSC hSync hSubLinear 20 49808 49833 49884 73011 73411 2074 hSubUd, hUpperUe, hNextLe
    have hUpperUd : cAt 20 ≤ 49808 * n := le_of_lt (not_le.mp hSubUd)
    by_cases hSubUc : 49782 * n ≤ cAt 20
    · apply_subbin hSC hSync hSubLinear 20 49782 49808 49884 72890 73290 2007 hSubUc, hUpperUd, hNextLe
    have hUpperUc : cAt 20 ≤ 49782 * n := le_of_lt (not_le.mp hSubUc)
    by_cases hSubUb : 49757 * n ≤ cAt 20
    · apply_subbin hSC hSync hSubLinear 20 49757 49782 49884 72869 73069 1888 hSubUb, hUpperUc, hNextLe
    have hUpperUb : cAt 20 ≤ 49757 * n := le_of_lt (not_le.mp hSubUb)
    apply_subbin hSC hSync hSubLinear 20 49732 49757 49884 72948 72968 1841 hStepT, hUpperUb, hNextLe
  by_cases hStepV : 49981 * n ≤ cAt 22
  swap
  · have hNextLe : cAt 22 ≤ 49981 * n := le_of_lt (not_le.mp hStepV)
    have hCurTop : cAt 21 ≤ 49981 * n :=
      (Nat.mul_le_mul_left 100000 (A.maxCorankAtLength_mono (dyadicLengthSeq_mono _ _ 21))).trans hNextLe
    by_cases hSubVf : 49964 * n ≤ cAt 21
    · apply_subbin hSC hSync hSubLinear 21 49964 49981 49981 73334 73734 1595 hSubVf, hCurTop, hNextLe
    have hUpperVf : cAt 21 ≤ 49964 * n := le_of_lt (not_le.mp hSubVf)
    by_cases hSubVe : 49948 * n ≤ cAt 21
    · apply_subbin hSC hSync hSubLinear 21 49948 49964 49981 73320 73720 1592 hSubVe, hUpperVf, hNextLe
    have hUpperVe : cAt 21 ≤ 49948 * n := le_of_lt (not_le.mp hSubVe)
    by_cases hSubVd : 49932 * n ≤ cAt 21
    · apply_subbin hSC hSync hSubLinear 21 49932 49948 49981 73106 73506 1481 hSubVd, hUpperVe, hNextLe
    have hUpperVd : cAt 21 ≤ 49932 * n := le_of_lt (not_le.mp hSubVd)
    by_cases hSubVc : 49916 * n ≤ cAt 21
    · apply_subbin hSC hSync hSubLinear 21 49916 49932 49981 72993 73393 1433 hSubVc, hUpperVd, hNextLe
    have hUpperVc : cAt 21 ≤ 49916 * n := le_of_lt (not_le.mp hSubVc)
    by_cases hSubVb : 49900 * n ≤ cAt 21
    · apply_subbin hSC hSync hSubLinear 21 49900 49916 49981 73080 73280 1385 hSubVb, hUpperVc, hNextLe
    have hUpperVb : cAt 21 ≤ 49900 * n := le_of_lt (not_le.mp hSubVb)
    apply_subbin hSC hSync hSubLinear 21 49884 49900 49981 73267 73287 1386 hStepU, hUpperVb, hNextLe
  by_cases hStepW : 50012 * n ≤ cAt 23
  swap
  · have hNextLe : cAt 23 ≤ 50012 * n := le_of_lt (not_le.mp hStepW)
    have hCurTop : cAt 22 ≤ 50012 * n :=
      (Nat.mul_le_mul_left 100000 (A.maxCorankAtLength_mono (dyadicLengthSeq_mono _ _ 22))).trans hNextLe
    by_cases hSubWf : 50006 * n ≤ cAt 22
    · apply_subbin hSC hSync hSubLinear 22 50006 50012 50012 73359 73759 1129 hSubWf, hCurTop, hNextLe
    have hUpperWf : cAt 22 ≤ 50006 * n := le_of_lt (not_le.mp hSubWf)
    by_cases hSubWe : 50001 * n ≤ cAt 22
    · apply_subbin hSC hSync hSubLinear 22 50001 50006 50012 73354 73554 1047 hSubWe, hUpperWf, hNextLe
    have hUpperWe : cAt 22 ≤ 50001 * n := le_of_lt (not_le.mp hSubWe)
    by_cases hSubWd : 49996 * n ≤ cAt 22
    · apply_subbin hSC hSync hSubLinear 22 49996 50001 50012 73350 73550 1047 hSubWd, hUpperWe, hNextLe
    have hUpperWd : cAt 22 ≤ 49996 * n := le_of_lt (not_le.mp hSubWd)
    by_cases hSubWc : 49991 * n ≤ cAt 22
    · apply_subbin hSC hSync hSubLinear 22 49991 49996 50012 73346 73446 1012 hSubWc, hUpperWd, hNextLe
    have hUpperWc : cAt 22 ≤ 49991 * n := le_of_lt (not_le.mp hSubWc)
    by_cases hSubWb : 49986 * n ≤ cAt 22
    · apply_subbin hSC hSync hSubLinear 22 49986 49991 50012 73342 73442 1012 hSubWb, hUpperWc, hNextLe
    have hUpperWb : cAt 22 ≤ 49986 * n := le_of_lt (not_le.mp hSubWb)
    apply_subbin hSC hSync hSubLinear 22 49981 49986 50012 73638 73658 1085 hStepV, hUpperWb, hNextLe
  exact A.resetThreshold_le_above_half_corank hSync hStepW

/-! ### Four-branch synthesis and general DFA asymptotic reset bound -/

/-- Uniform quadratic coefficient across all four strongly connected branches. -/
noncomputable def stronglyConnectedQuadConst : ℕ :=
  max linearQuadConst (max bandThreshold scheduleQuadConst)

/-- **Uniform strongly connected cubic reset bound**: every strongly connected synchronizing DFA
on `n ≥ 1` states satisfies
`resetThreshold ≤ (7 / 48 - 121 / 10^{15}) n^3 + stronglyConnectedQuadConst * n^2`. -/
theorem Automaton.stronglyConnected_resetThreshold_le {Q α : Type*}
    [Fintype Q] [DecidableEq Q] [Nonempty Q]
    (A : Automaton Q α) (hSC : A.IsStronglyConnected) (hSync : A.IsSynchronizing) :
    (A.resetThreshold : ℚ) ≤
      (7 / 48 - 121 / 10 ^ 15 : ℚ) * (Fintype.card Q : ℚ) ^ 3 +
        (stronglyConnectedQuadConst : ℚ) * (Fintype.card Q : ℚ) ^ 2 := by
  set n := Fintype.card Q
  have hNSqPos : (0 : ℚ) ≤ (n : ℚ) ^ 2 := sq_nonneg _
  by_cases hBranchA : n ≤ linearScale * A.maxCorankAtLength (n - 1)
  · have hA := A.resetThreshold_le_linearScale_branch hSC hSync hBranchA
    have hQuadLe : (linearQuadConst : ℚ) ≤ (stronglyConnectedQuadConst : ℚ) := by
      unfold stronglyConnectedQuadConst
      exact_mod_cast le_max_left linearQuadConst (max bandThreshold scheduleQuadConst)
    have hMul := mul_le_mul_of_nonneg_right hQuadLe hNSqPos
    linarith
  · have hSubLinear : linearScale * A.maxCorankAtLength (n - 1) ≤ n :=
      le_of_lt (not_le.mp hBranchA)
    by_cases hBranchB : 250 * A.maxCorankAtLength (n ^ 2 / linearScale) < 61 * n
    · have hB := A.resetThreshold_le_nearBijective_band hSC hSync hSubLinear hBranchB
      have hQuadLe : (bandThreshold : ℚ) ≤ (stronglyConnectedQuadConst : ℚ) := by
        unfold stronglyConnectedQuadConst
        exact_mod_cast (le_max_left bandThreshold scheduleQuadConst).trans
          (le_max_right linearQuadConst _)
      have hMul := mul_le_mul_of_nonneg_right hQuadLe hNSqPos
      linarith
    · have hInitBand : 61 * n ≤ 250 * A.maxCorankAtLength (n ^ 2 / linearScale) :=
        not_lt.mp hBranchB
      have hCD := A.resetThreshold_le_moderate_corank_schedule hSC hSync hSubLinear hInitBand
      have hQuadLe : (scheduleQuadConst : ℚ) ≤ (stronglyConnectedQuadConst : ℚ) := by
        unfold stronglyConnectedQuadConst
        exact_mod_cast (le_max_right bandThreshold scheduleQuadConst).trans
          (le_max_right linearQuadConst _)
      have hMul := mul_le_mul_of_nonneg_right hQuadLe hNSqPos
      linarith

/-- **General synchronizing DFA bound with explicit quadratic error**: absorbing states outside
the unique sink strongly connected component adds at most `n^2` letters, yielding
`resetThreshold ≤ (7 / 48 - 121 / 10^{15}) n^3 + (stronglyConnectedQuadConst + 1) n^2` for ALL
synchronizing DFAs on `n ≥ 1` states. -/
theorem Automaton.general_resetThreshold_le_with_quad {Q α : Type*}
    [Fintype Q] [DecidableEq Q] [Nonempty Q]
    (A : Automaton Q α) (hSync : A.IsSynchronizing) :
    (A.resetThreshold : ℚ) ≤
      (7 / 48 - 121 / 10 ^ 15 : ℚ) * (Fintype.card Q : ℚ) ^ 3 +
        ((stronglyConnectedQuadConst + 1 : ℕ) : ℚ) * (Fintype.card Q : ℚ) ^ 2 := by
  have : Nonempty A.SinkState := by
    rcases A.sinkFinset_nonempty_of_isSynchronizing hSync with ⟨q, hq⟩
    exact ⟨⟨q, hq⟩⟩
  have hAbsorbNat := A.resetThreshold_le_sq_add_sinkAutomaton hSync
  have hSinkSC := A.sinkAutomaton_isStronglyConnected
  have hSinkSync := A.sinkAutomaton_isSynchronizing hSync
  have hSinkBound := A.sinkAutomaton.stronglyConnected_resetThreshold_le hSinkSC hSinkSync
  set n := Fintype.card Q
  set m := Fintype.card A.SinkState
  have hMLeN : m ≤ n := by
    dsimp [m, n, Automaton.SinkState]
    rw [Fintype.card_coe]
    exact Finset.card_le_univ A.sinkFinset
  have hMRatLe : (m : ℚ) ≤ (n : ℚ) := by exact_mod_cast hMLeN
  have hMCubeLe : (m : ℚ) ^ 3 ≤ (n : ℚ) ^ 3 := pow_le_pow_left₀ (by positivity) hMRatLe 3
  have hMSqLe : (m : ℚ) ^ 2 ≤ (n : ℚ) ^ 2 := pow_le_pow_left₀ (by positivity) hMRatLe 2
  have hAbsorbSqNat : (n - A.sinkFinset.card) ^ 2 ≤ n ^ 2 :=
    Nat.pow_le_pow_left (Nat.sub_le n A.sinkFinset.card) 2
  have hAbsorbCast : (A.resetThreshold : ℚ) ≤
      (n : ℚ) ^ 2 + (A.sinkAutomaton.resetThreshold : ℚ) := by
    have hStep : A.resetThreshold ≤ n ^ 2 + A.sinkAutomaton.resetThreshold :=
      hAbsorbNat.trans (Nat.add_le_add_right hAbsorbSqNat _)
    exact_mod_cast hStep
  have hCubicMono :
      (7 / 48 - 121 / 10 ^ 15 : ℚ) * (m : ℚ) ^ 3 ≤
        (7 / 48 - 121 / 10 ^ 15 : ℚ) * (n : ℚ) ^ 3 :=
    mul_le_mul_of_nonneg_left hMCubeLe (by norm_num)
  have hQuadMono :
      (stronglyConnectedQuadConst : ℚ) * (m : ℚ) ^ 2 ≤
        (stronglyConnectedQuadConst : ℚ) * (n : ℚ) ^ 2 :=
    mul_le_mul_of_nonneg_left hMSqLe (by positivity)
  push_cast
  linarith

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
            (quadConst : ℚ) * (Fintype.card Q : ℚ) ^ 2 :=
  ⟨stronglyConnectedQuadConst + 1, fun A hSync => A.general_resetThreshold_le_with_quad hSync⟩

/-- Explicit asymptotic state threshold `10^{15} * (stronglyConnectedQuadConst + 1)` above which
the quadratic error term is at most `(1 / 10^{15}) n^3`, upgrading `121 / 10^{15}` to
`120 / 10^{15} ≥ 1 / 10^{13}`. -/
noncomputable def asymptoticStateThreshold : ℕ :=
  10 ^ 15 * (stronglyConnectedQuadConst + 1)

/-- **Main Asymptotic Cubic Reset-Threshold Theorem (universe-polymorphic, `1 / 10^{13}` saving)**:
there exists an explicit state-count threshold `thresholdStates` such that EVERY synchronizing
deterministic finite automaton `A` on `n ≥ thresholdStates` states (over an arbitrary alphabet,
with no strong connectivity assumption) satisfies
`resetThreshold ≤ (7 / 48 - 1 / 10^{13}) n^3`. -/
theorem exists_threshold_resetThreshold_le_sub_ten_pow_thirteen :
    ∃ thresholdStates : ℕ,
      ∀ {Q α : Type*} [Fintype Q] [DecidableEq Q] [Nonempty Q]
        (A : Automaton Q α),
        A.IsSynchronizing →
        thresholdStates ≤ Fintype.card Q →
        (A.resetThreshold : ℚ) ≤
          (7 / 48 - 1 / 10 ^ 13 : ℚ) * (Fintype.card Q : ℚ) ^ 3 := by
  refine ⟨asymptoticStateThreshold, ?_⟩
  intro Q α _ _ _ A hSync hGeThresh
  set n := Fintype.card Q
  have hGen := A.general_resetThreshold_le_with_quad hSync
  have hThreshCast :
      (10 ^ 15 : ℚ) * ((stronglyConnectedQuadConst + 1 : ℕ) : ℚ) ≤ (n : ℚ) := by
    have hNat : 10 ^ 15 * (stronglyConnectedQuadConst + 1) ≤ n := hGeThresh
    exact_mod_cast hNat
  have hQuadToCubic :
      ((stronglyConnectedQuadConst + 1 : ℕ) : ℚ) * (n : ℚ) ^ 2 ≤
        (1 / 10 ^ 15 : ℚ) * (n : ℚ) ^ 3 := by
    have hMul := mul_le_mul_of_nonneg_right hThreshCast (sq_nonneg (n : ℚ))
    have hR : (n : ℚ) * (n : ℚ) ^ 2 = (n : ℚ) ^ 3 := by ring
    rw [hR] at hMul
    linarith
  have hCoeffLe :
      (7 / 48 - 121 / 10 ^ 15 : ℚ) + (1 / 10 ^ 15 : ℚ) ≤ (7 / 48 - 1 / 10 ^ 13 : ℚ) := by
    norm_num
  have hCubicLe :
      ((7 / 48 - 121 / 10 ^ 15 : ℚ) + (1 / 10 ^ 15 : ℚ)) * (n : ℚ) ^ 3 ≤
        (7 / 48 - 1 / 10 ^ 13 : ℚ) * (n : ℚ) ^ 3 :=
    mul_le_mul_of_nonneg_right hCoeffLe (by positivity)
  linarith

/-- Corollary at `1 / 10^{14}` saving (implied by the `10×` stronger `1 / 10^{13}` bound). -/
theorem exists_threshold_resetThreshold_le_sub_ten_pow_fourteen :
    ∃ thresholdStates : ℕ,
      ∀ {Q α : Type*} [Fintype Q] [DecidableEq Q] [Nonempty Q]
        (A : Automaton Q α),
        A.IsSynchronizing →
        thresholdStates ≤ Fintype.card Q →
        (A.resetThreshold : ℚ) ≤
          (7 / 48 - 1 / 10 ^ 14 : ℚ) * (Fintype.card Q : ℚ) ^ 3 := by
  rcases exists_threshold_resetThreshold_le_sub_ten_pow_thirteen with ⟨thresh, hThresh⟩
  refine ⟨thresh, fun A hSync hGe => (hThresh A hSync hGe).trans ?_⟩
  exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)

end CernyCubicResetBound
