module

public import CernyCubicResetBound.BelowSevenFortyEight
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Explicit All-`n` Small-Remainder Cubic Reset Bound `(41 / 250) n^3 + 42 n^2`

This module proves an unconditional, closed-form cubic upper bound on the reset threshold holding
for **every** state count `n ≥ 1` with a small `O(n^2)` remainder:

* **Strongly connected synchronizing DFAs (`n ≥ 1`)**:
  `resetThreshold(A) ≤ (41 / 250) n^3 + 41 n^2` (`= 0.164 n^3 + 41 n^2`).
* **Arbitrary synchronizing DFAs (`n ≥ 1`, any alphabet, no strong connectivity assumption)**:
  `resetThreshold(A) ≤ (41 / 250) n^3 + 42 n^2` (`= 0.164 n^3 + 42 n^2`).

## Comparison with External Prior Art

* **Strict all-`n` dominance over Borisov (November 2026, `hexagon:2611.00932v1` Result (2))**:
  Borisov's all-`n` small-remainder bound is `(24646 / 149769) n^3 + 50 n^2 ≈ 0.16456009 n^3 + 50 n^2`.
  Because both `41 / 250 = 0.164 < 24646 / 149769` and `42 < 50`, our bound is strictly smaller
  for **every single `n ≥ 1`** (`explicit_bound_lt_borisov_for_all_pos`).
* **Pin–Frankl (`(n^3 - n) / 6`)**: strictly improved for all `n ≥ 15,751`
  (`explicit_bound_lt_pin_frankl`).
* **Shitov (2019, `arXiv:1901.06542`, `(8257 / 49923) n^3`)**: strictly beats `(8257 / 49923) n^3`
  for all `n ≥ 30,114` (nearly halving Borisov's crossover `59,908`).
* **Hong (November 2026, `hexagon:2611.00172v1`, `(8242 / 49923) n^3`)**: strictly beats
  `(8242 / 49923) n^3` for all `n ≥ 38,383` (`2.4×` below Borisov's crossover `93,606`).
-/

@[expose] public section

namespace CernyCubicResetBound

open scoped BigOperators

/-! ### Exact short-word dyadic length and single-crossover Shitov monotonicity -/

lemma dyadicShortLen_eq (m k : ℕ) :
    dyadicLengthSeq m m k = (2 ^ (k + 1) - 1) * m := by
  induction k with
  | zero =>
      dsimp [dyadicLengthSeq]
      simp
  | succ prev ih =>
      dsimp [dyadicLengthSeq]
      rw [ih]
      have hOneLe : 1 ≤ 2 ^ (prev + 1) := Nat.one_le_two_pow
      have hSub : 2 * (2 ^ (prev + 1) - 1) + 1 = 2 ^ (prev + 2) - 1 := by
        have hPow : 2 ^ (prev + 2) = 2 * 2 ^ (prev + 1) := by ring
        omega
      calc 2 * ((2 ^ (prev + 1) - 1) * m) + m
          = (2 * (2 ^ (prev + 1) - 1) + 1) * m := by ring
        _ = (2 ^ (prev + 2) - 1) * m := by rw [hSub]

/-- Rational monotonicity certificate ensuring `x ↦ 2 * max(x - cLo/1000, 0) * shitovWeight x` is
nondecreasing across `[0, pStar / 1000]`. -/
def crossoverMonoOk (cLo pStar : ℕ) : Prop :=
  let cLoRat : ℚ := (cLo : ℚ) / 1000
  let xs : ℚ := (pStar : ℚ) / 1000
  xs ≤ 1 / 4 ∨
    (let a : ℚ := max cLoRat (1 / 4)
     0 ≤ -2 * (xs ^ 2 + xs * a + a ^ 2) + (1 + 2 * cLoRat) * (xs + a) - cLoRat ∧
     0 ≤ -6 * xs ^ 2 + 2 * (1 + 2 * cLoRat) * xs - cLoRat)

lemma shitov_prefix_mono_on_crossover {cLo pStar : ℕ} {cRat x : ℚ}
    (_hLe : cLo ≤ pStar) (hpHalf : pStar ≤ 500)
    (hcLow : (cLo : ℚ) / 1000 ≤ cRat)
    (hxNonneg : 0 ≤ x) (hxLeStar : x ≤ (pStar : ℚ) / 1000)
    (hMono : crossoverMonoOk cLo pStar) :
    2 * max (x - cRat) 0 * shitovWeight x ≤
      2 * max ((pStar : ℚ) / 1000 - (cLo : ℚ) / 1000) 0 *
        shitovWeight ((pStar : ℚ) / 1000) := by
  set cLoRat : ℚ := (cLo : ℚ) / 1000
  set xs : ℚ := (pStar : ℚ) / 1000
  have hXsNonneg : 0 ≤ xs := by dsimp [xs]; positivity
  have hXsHalf : xs ≤ 1 / 2 := by
    dsimp [xs]
    have hCast : (pStar : ℚ) ≤ 500 := by exact_mod_cast hpHalf
    linarith
  have hWxNonneg : 0 ≤ shitovWeight x := shitovWeight_nonneg hxNonneg (hxLeStar.trans hXsHalf)
  have hWxsNonneg : 0 ≤ shitovWeight xs := shitovWeight_nonneg hXsNonneg hXsHalf
  have hStepC : 2 * max (x - cRat) 0 * shitovWeight x ≤ 2 * max (x - cLoRat) 0 * shitovWeight x := by
    have hMaxLe : max (x - cRat) 0 ≤ max (x - cLoRat) 0 :=
      max_le_max (by linarith) le_rfl
    nlinarith
  refine hStepC.trans ?_
  by_cases hXLeC0 : x ≤ cLoRat
  · have hMaxZ : max (x - cLoRat) 0 = 0 := max_eq_right (by linarith)
    rw [hMaxZ]
    have hRhsPos : 0 ≤ 2 * max (xs - cLoRat) 0 * shitovWeight xs := by
      have : 0 ≤ max (xs - cLoRat) 0 := le_max_right _ _
      positivity
    linarith
  · have hC0LtX : cLoRat < x := not_le.mp hXLeC0
    have hMaxX : max (x - cLoRat) 0 = x - cLoRat := max_eq_left (by linarith)
    have hMaxXs : max (xs - cLoRat) 0 = xs - cLoRat := max_eq_left (by linarith)
    rw [hMaxX, hMaxXs]
    by_cases hXsLeQ : xs ≤ 1 / 4
    · have hXLeQ : x ≤ 1 / 4 := hxLeStar.trans hXsLeQ
      have hWx : shitovWeight x = 1 / 16 := by unfold shitovWeight; exact ite_eq_left_iff.mpr (fun h => absurd hXLeQ h)
      have hWxs : shitovWeight xs = 1 / 16 := by unfold shitovWeight; exact ite_eq_left_iff.mpr (fun h => absurd hXsLeQ h)
      rw [hWx, hWxs]
      linarith
    · rcases hMono with hContra | ⟨hGa, hGb⟩
      · exact absurd hContra hXsLeQ
      · have hQ : (1 / 4 : ℚ) < xs := not_le.mp hXsLeQ
        set a : ℚ := max cLoRat (1 / 4)
        set xClamp : ℚ := max x (1 / 4)
        have hStepClamp :
            2 * (x - cLoRat) * shitovWeight x ≤
              2 * (xClamp - cLoRat) * (xClamp * (1 / 2 - xClamp)) := by
          by_cases hXQ : x ≤ 1 / 4
          · have hWx : shitovWeight x = 1 / 16 := by unfold shitovWeight; exact ite_eq_left_iff.mpr (fun h => absurd hXQ h)
            have hClampEq : xClamp = 1 / 4 := max_eq_right hXQ
            rw [hWx, hClampEq]
            linarith
          · have hWx : shitovWeight x = x * (1 / 2 - x) := by unfold shitovWeight; exact ite_eq_right_iff.mpr (fun h => absurd h hXQ)
            have hClampEq : xClamp = x := max_eq_left (le_of_lt (not_le.mp hXQ))
            rw [hWx, hClampEq]
        have hWxs : shitovWeight xs = xs * (1 / 2 - xs) := by
          unfold shitovWeight; exact ite_eq_right_iff.mpr (fun h => absurd h hXsLeQ)
        rw [hWxs]
        refine hStepClamp.trans ?_
        have hALeClamp : a ≤ xClamp :=
          max_le_max (le_of_lt hC0LtX) le_rfl
        have hClampLeXs : xClamp ≤ xs :=
          max_le hxLeStar (le_of_lt hQ)
        have hALtXs : a < xs :=
          max_lt (lt_of_lt_of_le hC0LtX hxLeStar) hQ
        set gVal : ℚ :=
          -2 * (xs ^ 2 + xs * xClamp + xClamp ^ 2) + (1 + 2 * cLoRat) * (xs + xClamp) - cLoRat
        have hConcaveId :
            (xs - a) * gVal =
              (xs - xClamp) *
                (-2 * (xs ^ 2 + xs * a + a ^ 2) + (1 + 2 * cLoRat) * (xs + a) - cLoRat) +
              (xClamp - a) *
                (-6 * xs ^ 2 + 2 * (1 + 2 * cLoRat) * xs - cLoRat) +
              2 * (xs - a) * (xClamp - a) * (xs - xClamp) := by
          dsimp [gVal]
          ring
        have hProdNonneg : 0 ≤ (xs - a) * gVal := by
          rw [hConcaveId]
          have hSubPeakClamp : 0 ≤ xs - xClamp := by linarith
          have hSubClampAnchor : 0 ≤ xClamp - a := by linarith
          have hSubPeakAnchor : 0 ≤ xs - a := by linarith
          have hTermPeak : 0 ≤ (xs - xClamp) *
              (-2 * (xs ^ 2 + xs * a + a ^ 2) + (1 + 2 * cLoRat) * (xs + a) - cLoRat) :=
            mul_nonneg hSubPeakClamp hGa
          have hTermSlope : 0 ≤ (xClamp - a) * (-6 * xs ^ 2 + 2 * (1 + 2 * cLoRat) * xs - cLoRat) :=
            mul_nonneg hSubClampAnchor hGb
          have hTermCubic : 0 ≤ 2 * (xs - a) * (xClamp - a) * (xs - xClamp) := by positivity
          linarith
        have hGNonneg : 0 ≤ gVal := by
          by_contra hNeg
          have hLtZ : gVal < 0 := not_le.mp hNeg
          have hMulNeg : (xs - a) * gVal < 0 := mul_neg_of_pos_of_neg (by linarith) hLtZ
          linarith
        have hFactorDiff :
            2 * (xs - cLoRat) * (xs * (1 / 2 - xs)) -
              2 * (xClamp - cLoRat) * (xClamp * (1 / 2 - xClamp)) =
            (xs - xClamp) * gVal := by
          dsimp [gVal]
          ring
        have hDiffNonneg : 0 ≤ (xs - xClamp) * gVal :=
          mul_nonneg (by linarith) hGNonneg
        linarith

/-! ### Multi-bin AP plateau + exact Pin–Frankl prefix integration -/

/-- Leading `n^2` cap of `corankGap_ap_plateau_nat` on bin `[bLo / 1000, bHi / 1000)`. -/
def apBinCap (dHi apSteps bHi : ℕ) : ℚ :=
  ((apSteps : ℚ) * ((bHi : ℚ) / 1000) * (1 - (bHi : ℚ) / 1000) * ((dHi : ℚ) / 1000) +
    ((bHi : ℚ) / 1000) ^ 2) /
  ((apSteps : ℚ) * (1 - 2 * ((bHi : ℚ) / 1000)))

/-- Decidable well-formedness check for an AP bin partition of `[pStart, pEnd] ⊆ [1, 500]`. -/
def validApBins (pStart : ℕ) : List (ℕ × ℕ) → ℕ → Bool
  | [], pEnd => decide (1 ≤ pStart ∧ pStart = pEnd ∧ pEnd ≤ 500)
  | (bLo, bHi) :: rest, pEnd =>
      decide (1 ≤ pStart ∧ pStart = bLo ∧ bLo ≤ bHi ∧ bHi < 500) &&
        validApBins bHi rest pEnd

lemma validApBins_endpoints {pStart pEnd : ℕ} {bins : List (ℕ × ℕ)}
    (hValid : validApBins pStart bins pEnd = true) :
    1 ≤ pStart ∧ pStart ≤ pEnd ∧ pEnd ≤ 500 := by
  induction bins generalizing pStart with
  | nil =>
      simp only [validApBins, decide_eq_true_eq] at hValid
      omega
  | cons hd tl ih =>
      rcases hd with ⟨bLo, bHi⟩
      simp only [validApBins, Bool.and_eq_true, decide_eq_true_eq] at hValid
      rcases hValid with ⟨⟨hFirstBound, hEq, hLe, _⟩, hRest⟩
      rcases ih hRest with ⟨_, hHiLeEnd, hEnd500⟩
      omega

/-- Cubic coefficient accumulated across `bins : List (ℕ × ℕ)`. -/
def apBinsCubic (dHi apSteps : ℕ) : List (ℕ × ℕ) → ℚ
  | [] => 0
  | (bLo, bHi) :: rest =>
      (((bHi : ℚ) / 1000 - (bLo : ℚ) / 1000) * apBinCap dHi apSteps bHi) +
        apBinsCubic dHi apSteps rest

/-- Quadratic remainder coefficient accumulated across `bins : List (ℕ × ℕ)` for `n ≥ 15,376`. -/
def apBinsQuad (dHi apSteps : ℕ) : List (ℕ × ℕ) → ℚ
  | [] => 0
  | (bLo, bHi) :: rest =>
      (apBinCap dHi apSteps bHi +
        (apSteps : ℚ) * ((bHi : ℚ) / 1000 - (bLo : ℚ) / 1000) +
        (apSteps : ℚ) / 15376) +
        apBinsQuad dHi apSteps rest

lemma Automaton.sum_corankGap_single_ap_bin_le {Q α : Type*}
    [Fintype Q] [DecidableEq Q] [Nonempty Q]
    (A : Automaton Q α) (hSC : A.IsStronglyConnected) (hSync : A.IsSynchronizing)
    {dHi apSteps bLo bHi : ℕ}
    (hLargeN : 15376 ≤ Fintype.card Q)
    (hApPos : 1 ≤ apSteps)
    (hShort : 1000 * A.maxCorankAtLength (Fintype.card Q - 1) ≤ dHi * Fintype.card Q)
    (hbPos : 1 ≤ bLo) (hbOrder : bLo ≤ bHi) (hbHalf : bHi < 500) :
    let n := Fintype.card Q
    (∑ r ∈ Finset.Ico ((bLo * n) / 1000) ((bHi * n) / 1000), (A.corankGap r : ℚ)) ≤
      (((bHi : ℚ) / 1000 - (bLo : ℚ) / 1000) * apBinCap dHi apSteps bHi) * (n : ℚ) ^ 3 +
        (apBinCap dHi apSteps bHi +
          (apSteps : ℚ) * ((bHi : ℚ) / 1000 - (bLo : ℚ) / 1000) +
          (apSteps : ℚ) / 15376) * (n : ℚ) ^ 2 := by
  dsimp only
  set n := Fintype.card Q
  set cutLo := (bLo * n) / 1000
  set cutHi := (bHi * n) / 1000
  set loRat : ℚ := (bLo : ℚ) / 1000
  set hiRat : ℚ := (bHi : ℚ) / 1000
  set dRat : ℚ := (dHi : ℚ) / 1000
  set cap : ℚ := apBinCap dHi apSteps bHi
  have hCutLe : cutLo ≤ cutHi :=
    Nat.div_le_div_right (Nat.mul_le_mul_right n hbOrder)
  have hNPosRat : (0 : ℚ) < (n : ℚ) := by positivity
  have hOneSubTwoHiPos : 0 < 1 - 2 * hiRat := by
    dsimp [hiRat]
    have hCast : (bHi : ℚ) < 500 := by exact_mod_cast hbHalf
    linarith
  have hDenPos : 0 < (apSteps : ℚ) * (1 - 2 * hiRat) :=
    mul_pos (by positivity) hOneSubTwoHiPos
  have hCapNonneg : 0 ≤ cap := by
    dsimp [cap, apBinCap]
    have hHiLeOne : (bHi : ℚ) / 1000 ≤ 1 := by
      have : (bHi : ℚ) < 500 := by exact_mod_cast hbHalf
      linarith
    have hSubPos : 0 ≤ 1 - (bHi : ℚ) / 1000 := by linarith
    exact div_nonneg (by positivity) (le_of_lt hDenPos)
  have hPointwise : ∀ r ∈ Finset.Ico cutLo cutHi,
      (A.corankGap r : ℚ) ≤ cap * (n : ℚ) ^ 2 + (apSteps : ℚ) * (n : ℚ) := by
    intro r hr
    rcases Finset.mem_Ico.mp hr with ⟨hrGe, hrLt⟩
    have hCutLoPos : 1 ≤ cutLo := by
      dsimp [cutLo]
      have hMul : 1000 ≤ bLo * n := by
        calc 1000 ≤ 1 * 15376 := by decide
          _ ≤ bLo * n := Nat.mul_le_mul hbPos hLargeN
      exact (Nat.le_div_iff_mul_le (by decide : 0 < 1000)).mpr hMul
    have hrPos : 1 ≤ r := hCutLoPos.trans hrGe
    have hRMulLt : 1000 * r < bHi * n := by
      have hFirstBound : 1000 * r < 1000 * cutHi := Nat.mul_lt_mul_of_pos_left hrLt (by decide)
      have hSecondBound : 1000 * cutHi ≤ bHi * n := Nat.mul_div_le (bHi * n) 1000
      exact lt_of_lt_of_le hFirstBound hSecondBound
    have hrHalf : 2 * r < n := by
      have hHiMul : bHi * n < 500 * n := Nat.mul_lt_mul_of_pos_right hbHalf (by omega)
      omega
    have hRawNat := A.corankGap_ap_plateau_nat hSC hSync hrPos hrHalf hApPos
    have hRawRat :
        (apSteps : ℚ) * ((n : ℚ) - 2 * (r : ℚ)) * (A.corankGap r : ℚ) ≤
          (apSteps : ℚ) * (r : ℚ) * ((n : ℚ) - (r : ℚ)) *
              (A.maxCorankAtLength (n - 1) : ℚ) +
            (r : ℚ) ^ 2 * (n : ℚ) +
            (apSteps : ℚ) ^ 2 * ((n : ℚ) - 2 * (r : ℚ)) * (n : ℚ) := by
      have hCast :
          ((apSteps * (n - 2 * r) * A.corankGap r : ℕ) : ℚ) ≤
            ((apSteps * r * (n - r) * A.maxCorankAtLength (n - 1) +
              r ^ 2 * n + apSteps ^ 2 * (n - 2 * r) * n : ℕ) : ℚ) := by
        exact_mod_cast hRawNat
      push_cast [Nat.cast_sub (le_of_lt hrHalf), Nat.cast_sub (by omega : r ≤ n)] at hCast
      linarith
    have hRLeHi : (r : ℚ) ≤ hiRat * (n : ℚ) := by
      dsimp [hiRat]
      have hCast : (1000 : ℚ) * (r : ℚ) ≤ (bHi : ℚ) * (n : ℚ) := by
        exact_mod_cast (le_of_lt hRMulLt)
      linarith
    have hRSqLe : (r : ℚ) ^ 2 ≤ hiRat ^ 2 * (n : ℚ) ^ 2 := by
      have hPow := pow_le_pow_left₀ (by positivity : (0 : ℚ) ≤ (r : ℚ)) hRLeHi 2
      linarith [show (hiRat * (n : ℚ)) ^ 2 = hiRat ^ 2 * (n : ℚ) ^ 2 by ring]
    have hRNSubRLe : (r : ℚ) * ((n : ℚ) - (r : ℚ)) ≤ hiRat * (1 - hiRat) * (n : ℚ) ^ 2 := by
      have hDiff :
          hiRat * (1 - hiRat) * (n : ℚ) ^ 2 - (r : ℚ) * ((n : ℚ) - (r : ℚ)) =
            (hiRat * (n : ℚ) - (r : ℚ)) * ((1 - hiRat) * (n : ℚ) - (r : ℚ)) := by ring
      have hFactorLeft : 0 ≤ hiRat * (n : ℚ) - (r : ℚ) := by linarith
      have hFactorRight : 0 ≤ (1 - hiRat) * (n : ℚ) - (r : ℚ) := by nlinarith
      nlinarith
    have hShortRat : (A.maxCorankAtLength (n - 1) : ℚ) ≤ dRat * (n : ℚ) := by
      dsimp [dRat]
      have hCast : (1000 : ℚ) * (A.maxCorankAtLength (n - 1) : ℚ) ≤ (dHi : ℚ) * (n : ℚ) := by
        exact_mod_cast hShort
      linarith
    have hFirstProd :
        (apSteps : ℚ) * (r : ℚ) * ((n : ℚ) - (r : ℚ)) * (A.maxCorankAtLength (n - 1) : ℚ) ≤
          ((apSteps : ℚ) * hiRat * (1 - hiRat) * dRat) * (n : ℚ) ^ 3 := by
      have hFirstBound :
          (r : ℚ) * ((n : ℚ) - (r : ℚ)) * (A.maxCorankAtLength (n - 1) : ℚ) ≤
            (hiRat * (1 - hiRat) * (n : ℚ) ^ 2) * (dRat * (n : ℚ)) := by
        refine mul_le_mul hRNSubRLe hShortRat (by positivity) ?_
        have hSubHi : 0 ≤ 1 - hiRat := by linarith
        positivity
      have hSecondBound := mul_le_mul_of_nonneg_left hFirstBound (by positivity : (0 : ℚ) ≤ (apSteps : ℚ))
      linarith
    have hSecondProd : (r : ℚ) ^ 2 * (n : ℚ) ≤ hiRat ^ 2 * (n : ℚ) ^ 3 := by
      have hM := mul_le_mul_of_nonneg_right hRSqLe (le_of_lt hNPosRat)
      linarith
    have hSubGap :
        (apSteps : ℚ) * ((n : ℚ) - 2 * (r : ℚ)) *
            ((A.corankGap r : ℚ) - (apSteps : ℚ) * (n : ℚ)) ≤
          ((apSteps : ℚ) * hiRat * (1 - hiRat) * dRat + hiRat ^ 2) * (n : ℚ) ^ 3 := by
      linarith
    have hDenLower :
        (apSteps : ℚ) * (1 - 2 * hiRat) * (n : ℚ) ≤
          (apSteps : ℚ) * ((n : ℚ) - 2 * (r : ℚ)) := by
      have hSubGe : (1 - 2 * hiRat) * (n : ℚ) ≤ (n : ℚ) - 2 * (r : ℚ) := by linarith
      have hM := mul_le_mul_of_nonneg_left hSubGe (by positivity : (0 : ℚ) ≤ (apSteps : ℚ))
      linarith
    have hActDenPos : 0 < (apSteps : ℚ) * ((n : ℚ) - 2 * (r : ℚ)) :=
      lt_of_lt_of_le (mul_pos hDenPos hNPosRat) hDenLower
    have hNumNonneg :
        0 ≤ ((apSteps : ℚ) * hiRat * (1 - hiRat) * dRat + hiRat ^ 2) * (n : ℚ) ^ 3 := by
      have : 0 ≤ 1 - hiRat := by linarith
      positivity
    have hDivActual :
        (A.corankGap r : ℚ) - (apSteps : ℚ) * (n : ℚ) ≤
          (((apSteps : ℚ) * hiRat * (1 - hiRat) * dRat + hiRat ^ 2) * (n : ℚ) ^ 3) /
            ((apSteps : ℚ) * ((n : ℚ) - 2 * (r : ℚ))) := by
      rw [le_div_iff₀ hActDenPos]
      linarith
    have hDivLower :
        (((apSteps : ℚ) * hiRat * (1 - hiRat) * dRat + hiRat ^ 2) * (n : ℚ) ^ 3) /
          ((apSteps : ℚ) * ((n : ℚ) - 2 * (r : ℚ))) ≤
        (((apSteps : ℚ) * hiRat * (1 - hiRat) * dRat + hiRat ^ 2) * (n : ℚ) ^ 3) /
          ((apSteps : ℚ) * (1 - 2 * hiRat) * (n : ℚ)) :=
      div_le_div_of_nonneg_left hNumNonneg (mul_pos hDenPos hNPosRat) hDenLower
    have hSimpCap :
        (((apSteps : ℚ) * hiRat * (1 - hiRat) * dRat + hiRat ^ 2) * (n : ℚ) ^ 3) /
          ((apSteps : ℚ) * (1 - 2 * hiRat) * (n : ℚ)) =
        cap * (n : ℚ) ^ 2 := by
      dsimp [cap, apBinCap, hiRat, dRat]
      field_simp [ne_of_gt hNPosRat, ne_of_gt hDenPos]
    linarith
  have hCountLe : ((cutHi - cutLo : ℕ) : ℚ) ≤ (hiRat - loRat) * (n : ℚ) + 1 := by
    rw [Nat.cast_sub hCutLe]
    have hU := nat_div_cast_le_rat (bHi * n) 1000
    have hL := sub_one_le_nat_div_cast_rat (bLo * n) 1000 (by decide)
    push_cast at hU hL
    dsimp [cutHi, cutLo, hiRat, loRat]
    linarith
  have hSumLe :
      (∑ r ∈ Finset.Ico cutLo cutHi, (A.corankGap r : ℚ)) ≤
        ((cutHi - cutLo : ℕ) : ℚ) * (cap * (n : ℚ) ^ 2 + (apSteps : ℚ) * (n : ℚ)) := by
    calc (∑ r ∈ Finset.Ico cutLo cutHi, (A.corankGap r : ℚ))
        ≤ ∑ _r ∈ Finset.Ico cutLo cutHi, (cap * (n : ℚ) ^ 2 + (apSteps : ℚ) * (n : ℚ)) :=
          Finset.sum_le_sum hPointwise
      _ = _ := by simp [Nat.card_Ico]; ring
  have hMulCount := mul_le_mul_of_nonneg_right hCountLe
    (show 0 ≤ cap * (n : ℚ) ^ 2 + (apSteps : ℚ) * (n : ℚ) by
      exact add_nonneg (mul_nonneg hCapNonneg (sq_nonneg _)) (by positivity))
  have hNGeCut : (15376 : ℚ) ≤ (n : ℚ) := by exact_mod_cast hLargeN
  have hLinToSq : (apSteps : ℚ) * (n : ℚ) ≤ ((apSteps : ℚ) / 15376) * (n : ℚ) ^ 2 := by
    have hFirstBound : (15376 : ℚ) * (n : ℚ) ≤ (n : ℚ) ^ 2 := by nlinarith
    have hSecondBound := mul_le_mul_of_nonneg_left hFirstBound (by positivity : (0 : ℚ) ≤ (apSteps : ℚ) / 15376)
    linarith
  have hExpand :
      ((hiRat - loRat) * (n : ℚ) + 1) * (cap * (n : ℚ) ^ 2 + (apSteps : ℚ) * (n : ℚ)) =
        ((hiRat - loRat) * cap) * (n : ℚ) ^ 3 +
          (cap + (apSteps : ℚ) * (hiRat - loRat)) * (n : ℚ) ^ 2 +
          (apSteps : ℚ) * (n : ℚ) := by ring
  linarith

lemma Automaton.sum_corankGap_ap_bins_le {Q α : Type*}
    [Fintype Q] [DecidableEq Q] [Nonempty Q]
    (A : Automaton Q α) (hSC : A.IsStronglyConnected) (hSync : A.IsSynchronizing)
    {dHi apSteps pStart pEnd : ℕ} (bins : List (ℕ × ℕ))
    (hLargeN : 15376 ≤ Fintype.card Q)
    (hApPos : 1 ≤ apSteps)
    (hShort : 1000 * A.maxCorankAtLength (Fintype.card Q - 1) ≤ dHi * Fintype.card Q)
    (hValid : validApBins pStart bins pEnd = true) :
    let n := Fintype.card Q
    (∑ r ∈ Finset.Ico ((pStart * n) / 1000) ((pEnd * n) / 1000), (A.corankGap r : ℚ)) ≤
      apBinsCubic dHi apSteps bins * (n : ℚ) ^ 3 +
        apBinsQuad dHi apSteps bins * (n : ℚ) ^ 2 := by
  dsimp only
  induction bins generalizing pStart with
  | nil =>
      simp only [validApBins, decide_eq_true_eq] at hValid
      rcases hValid with ⟨_, rfl, _⟩
      simp [apBinsCubic, apBinsQuad]
  | cons hd tl ih =>
      rcases hd with ⟨bLo, bHi⟩
      simp only [validApBins, Bool.and_eq_true, decide_eq_true_eq] at hValid
      rcases hValid with ⟨⟨hbLoPos, hStartEq, hbOrder, hbHalf⟩, hRest⟩
      subst pStart
      rcases validApBins_endpoints hRest with ⟨_, hbHiLeEnd, _⟩
      set n := Fintype.card Q
      have hCutLeft : (bLo * n) / 1000 ≤ (bHi * n) / 1000 :=
        Nat.div_le_div_right (Nat.mul_le_mul_right n hbOrder)
      have hCutRight : (bHi * n) / 1000 ≤ (pEnd * n) / 1000 :=
        Nat.div_le_div_right (Nat.mul_le_mul_right n hbHiLeEnd)
      rw [← Finset.sum_Ico_consecutive _ hCutLeft hCutRight]
      have hHead := A.sum_corankGap_single_ap_bin_le hSC hSync hLargeN hApPos hShort
        hbLoPos hbOrder hbHalf
      have hTail := ih hRest
      dsimp [apBinsCubic, apBinsQuad]
      linarith

lemma Automaton.sum_corankGap_pf_to_half_le {Q α : Type*}
    [Fintype Q] [DecidableEq Q] [Nonempty Q]
    (A : Automaton Q α) (hSync : A.IsSynchronizing)
    {pEnd : ℕ} (hLargeN : 15376 ≤ Fintype.card Q)
    (hpPos : 1 ≤ pEnd) (hpHalf : pEnd ≤ 500) :
    let n := Fintype.card Q
    (∑ r ∈ Finset.Ico ((pEnd * n) / 1000) (n / 2), (A.corankGap r : ℚ)) ≤
      ((1 / 8 - ((pEnd : ℚ) / 1000) ^ 3) / 6) * (n : ℚ) ^ 3 +
        (1 / 2 : ℚ) * (n : ℚ) ^ 2 := by
  dsimp only
  set n := Fintype.card Q
  set cutEnd := (pEnd * n) / 1000
  set halfIdx := n / 2
  have hCutLeHalf : cutEnd ≤ halfIdx := by
    dsimp [cutEnd, halfIdx]
    have hHalfEq : n / 2 = (500 * n) / 1000 := by omega
    rw [hHalfEq]
    exact Nat.div_le_div_right (Nat.mul_le_mul_right n hpHalf)
  have hPF :
      (∑ r ∈ Finset.Ico cutEnd halfIdx, (A.corankGap r : ℚ)) ≤
        ∑ r ∈ Finset.Ico cutEnd halfIdx, ((r + 2).choose 2 : ℚ) := by
    refine Finset.sum_le_sum (fun r hr => ?_)
    have hrLt : r < halfIdx := (Finset.mem_Ico.mp hr).2
    exact_mod_cast A.corankGap_le_choose_add_two hSync (by dsimp [halfIdx] at hrLt; omega)
  have hSix := six_mul_sum_choose_cast_rat hCutLeHalf
  have hHalfU : (halfIdx : ℚ) ≤ (n : ℚ) / 2 := nat_div_cast_le_rat n 2
  have hNGe : (15376 : ℚ) ≤ (n : ℚ) := by exact_mod_cast hLargeN
  have hHalfPoly :
      (halfIdx : ℚ) * ((halfIdx : ℚ) + 1) * ((halfIdx : ℚ) + 2) ≤
        (1 / 8 : ℚ) * (n : ℚ) ^ 3 + (n : ℚ) ^ 2 := by
    have hHPos : (0 : ℚ) ≤ (halfIdx : ℚ) := by positivity
    have hProdTwo : (halfIdx : ℚ) * ((halfIdx : ℚ) + 1) ≤
        ((n : ℚ) / 2) * ((n : ℚ) / 2 + 1) :=
      mul_le_mul hHalfU (by linarith) (by positivity) (by positivity)
    have hProdThree : (halfIdx : ℚ) * ((halfIdx : ℚ) + 1) * ((halfIdx : ℚ) + 2) ≤
        ((n : ℚ) / 2) * ((n : ℚ) / 2 + 1) * ((n : ℚ) / 2 + 2) :=
      mul_le_mul hProdTwo (by linarith) (by positivity) (by positivity)
    nlinarith
  have hCutL : ((pEnd : ℚ) / 1000) * (n : ℚ) - 1 ≤ (cutEnd : ℚ) := by
    have hD := sub_one_le_nat_div_cast_rat (pEnd * n) 1000 (by decide)
    push_cast at hD
    dsimp [cutEnd]
    linarith
  have hPEndPos : (1 : ℚ) ≤ (pEnd : ℚ) := by exact_mod_cast hpPos
  have hPEndHalf : (pEnd : ℚ) / 1000 ≤ 1 / 2 := by
    have : (pEnd : ℚ) ≤ 500 := by exact_mod_cast hpHalf
    linarith
  have hBasePos : 0 ≤ ((pEnd : ℚ) / 1000) * (n : ℚ) - 1 := by nlinarith
  have hCutPoly :
      ((pEnd : ℚ) / 1000) ^ 3 * (n : ℚ) ^ 3 - (n : ℚ) ^ 2 ≤
        (cutEnd : ℚ) * ((cutEnd : ℚ) + 1) * ((cutEnd : ℚ) + 2) := by
    have hPow := pow_le_pow_left₀ hBasePos hCutL 3
    have hCutGeCube : (cutEnd : ℚ) ^ 3 ≤
        (cutEnd : ℚ) * ((cutEnd : ℚ) + 1) * ((cutEnd : ℚ) + 2) := by
      have hCP : (0 : ℚ) ≤ (cutEnd : ℚ) := by positivity
      nlinarith
    have hExp : (((pEnd : ℚ) / 1000) * (n : ℚ) - 1) ^ 3 =
        ((pEnd : ℚ) / 1000) ^ 3 * (n : ℚ) ^ 3 -
          3 * ((pEnd : ℚ) / 1000) ^ 2 * (n : ℚ) ^ 2 +
          3 * ((pEnd : ℚ) / 1000) * (n : ℚ) - 1 := by ring
    have hPSq : ((pEnd : ℚ) / 1000) ^ 2 ≤ 1 / 4 := by nlinarith
    nlinarith
  have hNSqPos : (0 : ℚ) ≤ (n : ℚ) ^ 2 := sq_nonneg _
  linarith

/-- Unified single-crossover prefix bound on `minCorankLength (n / 2)`. -/
def crossoverPrefixCubic (dHi cLo pStar apSteps pEnd : ℕ) (bins : List (ℕ × ℕ)) : ℚ :=
  let shC := 2 * max ((pStar : ℚ) / 1000 - (cLo : ℚ) / 1000) 0 *
    shitovWeight ((pStar : ℚ) / 1000)
  let apC := apBinsCubic dHi apSteps bins + (1 / 8 - ((pEnd : ℚ) / 1000) ^ 3) / 6
  max shC apC

def crossoverPrefixQuad (vf dHi apSteps : ℕ) (bins : List (ℕ × ℕ)) : ℚ :=
  let shQ := (vf : ℚ) / 2 + 1
  let apQ := 1 + apBinsQuad dHi apSteps bins + 1 / 2
  max shQ apQ

lemma Automaton.minCorankLength_half_le_crossover {Q α : Type*}
    [Fintype Q] [DecidableEq Q] [Nonempty Q]
    (A : Automaton Q α) (hSC : A.IsStronglyConnected) (hSync : A.IsSynchronizing)
    (v : List α) {vf dHi cLo pStar apSteps pEnd : ℕ} (bins : List (ℕ × ℕ))
    (hLargeN : 15376 ≤ Fintype.card Q)
    (hApPos : 1 ≤ apSteps) (hcLeStar : cLo ≤ pStar)
    (hValid : validApBins pStar bins pEnd = true)
    (hMono : crossoverMonoOk cLo pStar)
    (hShort : 1000 * A.maxCorankAtLength (Fintype.card Q - 1) ≤ dHi * Fintype.card Q)
    (hvLen : v.length ≤ vf * (Fintype.card Q - 1))
    (hCorankLo : cLo * Fintype.card Q ≤
      1000 * (Fintype.card Q - (A.image Finset.univ v).card))
    (hCorankLeHalf : Fintype.card Q - (A.image Finset.univ v).card ≤ Fintype.card Q / 2) :
    let n := Fintype.card Q
    (A.minCorankLength (n / 2) : ℚ) ≤
      crossoverPrefixCubic dHi cLo pStar apSteps pEnd bins * (n : ℚ) ^ 3 +
        crossoverPrefixQuad vf dHi apSteps bins * (n : ℚ) ^ 2 := by
  dsimp only
  set n := Fintype.card Q
  set corank := n - (A.image Finset.univ v).card
  set cRat : ℚ := (corank : ℚ) / (n : ℚ)
  have hNPosRat : (0 : ℚ) < (n : ℚ) := by positivity
  rcases validApBins_endpoints hValid with ⟨hpStarPos, hpStarLeEnd, hpEndHalf⟩
  have hpStarHalf : pStar ≤ 500 := hpStarLeEnd.trans hpEndHalf
  rcases A.exists_shitov_prefix_anchor hSync v (by omega) hCorankLeHalf with
    ⟨rho, hRhoLeHalf, hLambdaRhoNat, hShitovRat⟩
  set cutStar := (pStar * n) / 1000
  by_cases hRhoLeCut : rho ≤ cutStar
  · have hxLeStar : (rho : ℚ) / (n : ℚ) ≤ (pStar : ℚ) / 1000 := by
      have hCastRho : (rho : ℚ) ≤ (cutStar : ℚ) := by exact_mod_cast hRhoLeCut
      have hDiv := nat_div_cast_le_rat (pStar * n) 1000
      push_cast at hDiv
      rw [div_le_iff₀ hNPosRat]
      dsimp [cutStar] at hCastRho
      linarith
    have hcLowRat : (cLo : ℚ) / 1000 ≤ cRat := by
      dsimp [cRat]
      rw [le_div_iff₀ hNPosRat]
      have hCast : (cLo : ℚ) * (n : ℚ) ≤ 1000 * (corank : ℚ) := by exact_mod_cast hCorankLo
      linarith
    have hMonoBound := shitov_prefix_mono_on_crossover hcLeStar hpStarHalf hcLowRat
      (by positivity) hxLeStar hMono
    have hShCubic := mul_le_mul_of_nonneg_right hMonoBound
      (by positivity : (0 : ℚ) ≤ (n : ℚ) ^ 3)
    have hVLenLe : (v.length : ℚ) ≤ (vf : ℚ) * (n : ℚ) := by
      have hNat : v.length ≤ vf * n :=
        hvLen.trans (Nat.mul_le_mul_left vf (Nat.sub_le n 1))
      exact_mod_cast hNat
    have hVMul : ((n : ℚ) / 2) * (v.length : ℚ) ≤ ((vf : ℚ) / 2) * (n : ℚ) ^ 2 := by
      have hM := mul_le_mul_of_nonneg_left hVLenLe (by positivity : (0 : ℚ) ≤ (n : ℚ) / 2)
      linarith
    have hLeMaxC :
        2 * max ((pStar : ℚ) / 1000 - (cLo : ℚ) / 1000) 0 *
            shitovWeight ((pStar : ℚ) / 1000) ≤
          crossoverPrefixCubic dHi cLo pStar apSteps pEnd bins :=
      le_max_left _ _
    have hLeMaxQ :
        (vf : ℚ) / 2 + 1 ≤ crossoverPrefixQuad vf dHi apSteps bins :=
      le_max_left _ _
    have hMC := mul_le_mul_of_nonneg_right hLeMaxC (by positivity : (0 : ℚ) ≤ (n : ℚ) ^ 3)
    have hMQ := mul_le_mul_of_nonneg_right hLeMaxQ (sq_nonneg (n : ℚ))
    linarith
  · have hCutLeRho : cutStar ≤ rho := le_of_lt (not_le.mp hRhoLeCut)
    have hRhoLtN : rho < n := lt_of_le_of_lt hRhoLeHalf (by omega)
    have hLambdaCutNat : A.minCorankLength cutStar ≤ n ^ 2 :=
      (A.minCorankLength_mono hSync hCutLeRho hRhoLtN).trans hLambdaRhoNat
    have hLambdaCutRat : (A.minCorankLength cutStar : ℚ) ≤ (n : ℚ) ^ 2 := by
      exact_mod_cast hLambdaCutNat
    set cutEnd := (pEnd * n) / 1000
    have hCutStarLeEnd : cutStar ≤ cutEnd :=
      Nat.div_le_div_right (Nat.mul_le_mul_right n hpStarLeEnd)
    have hCutEndLeHalf : cutEnd ≤ n / 2 := by
      have hHalfEq : n / 2 = (500 * n) / 1000 := by omega
      rw [hHalfEq]
      exact Nat.div_le_div_right (Nat.mul_le_mul_right n hpEndHalf)
    rw [A.minCorankLength_eq_add_sum_corankGap hSync
      (hCutStarLeEnd.trans hCutEndLeHalf) (by omega : n / 2 < n)]
    push_cast
    rw [← Finset.sum_Ico_consecutive _ hCutStarLeEnd hCutEndLeHalf]
    have hApPart := A.sum_corankGap_ap_bins_le hSC hSync bins hLargeN hApPos hShort hValid
    have hPfPart := A.sum_corankGap_pf_to_half_le hSync hLargeN
      (hpStarPos.trans hpStarLeEnd) hpEndHalf
    have hLeMaxC :
        apBinsCubic dHi apSteps bins + (1 / 8 - ((pEnd : ℚ) / 1000) ^ 3) / 6 ≤
          crossoverPrefixCubic dHi cLo pStar apSteps pEnd bins :=
      le_max_right _ _
    have hLeMaxQ :
        1 + apBinsQuad dHi apSteps bins + 1 / 2 ≤
          crossoverPrefixQuad vf dHi apSteps bins :=
      le_max_right _ _
    have hMC := mul_le_mul_of_nonneg_right hLeMaxC (by positivity : (0 : ℚ) ≤ (n : ℚ) ^ 3)
    have hMQ := mul_le_mul_of_nonneg_right hLeMaxQ (sq_nonneg (n : ℚ))
    dsimp [cutStar, cutEnd] at hLambdaCutRat ⊢
    linarith

/-! ### Suffix modes (`NoStrip` and `Strip`) and large-`n` budget conversion -/

lemma Automaton.sum_corankGap_half_to_top_le {Q α : Type*}
    [Fintype Q] [DecidableEq Q] [Nonempty Q]
    (A : Automaton Q α) (hSync : A.IsSynchronizing)
    (hLargeN : 15376 ≤ Fintype.card Q) :
    let n := Fintype.card Q
    (∑ r ∈ Finset.Ico (n / 2) (n - 1), (A.corankGap r : ℚ)) ≤
      (7 / 48 : ℚ) * (n : ℚ) ^ 3 + (n : ℚ) ^ 2 := by
  dsimp only
  set n := Fintype.card Q
  set halfIdx := n / 2
  have hLe : halfIdx ≤ n - 1 := by dsimp [halfIdx]; omega
  have hPF := A.sum_corankGap_with_subinterval_cap hSync
    (startIdx := halfIdx) (idxA := halfIdx) (idxB := halfIdx) (capVal := 0)
    le_rfl le_rfl hLe (fun _ hr => by simp at hr)
  simp only [sub_self, zero_div, zero_mul, sub_zero] at hPF
  -- Wait: `hPF` has `+ n^2`, and `(n^3 - halfIdx^3) / 6 ≤ (7/48) n^3 + (1/4) n^2`...
  -- Let's use `six_mul_sum_choose_cast_rat` directly so the remainder is `≤ (1/2) n^2 ≤ n^2`!
  clear hPF
  have hSumChoose :
      (∑ r ∈ Finset.Ico halfIdx (n - 1), (A.corankGap r : ℚ)) ≤
        ∑ r ∈ Finset.Ico halfIdx (n - 1), ((r + 2).choose 2 : ℚ) := by
    refine Finset.sum_le_sum (fun r hr => ?_)
    have hrLt : r < n - 1 := (Finset.mem_Ico.mp hr).2
    exact_mod_cast A.corankGap_le_choose_add_two hSync (by omega)
  have hSix := six_mul_sum_choose_cast_rat hLe
  rw [Nat.cast_sub (by omega : 1 ≤ n)] at hSix
  push_cast at hSix
  have hNGe : (15376 : ℚ) ≤ (n : ℚ) := by exact_mod_cast hLargeN
  have hHalfL : (n : ℚ) / 2 - 1 ≤ (halfIdx : ℚ) :=
    sub_one_le_nat_div_cast_rat n 2 (by decide)
  have hHalfPoly :
      (1 / 8 : ℚ) * (n : ℚ) ^ 3 - (n : ℚ) ^ 2 ≤
        (halfIdx : ℚ) * ((halfIdx : ℚ) + 1) * ((halfIdx : ℚ) + 2) := by
    have hPow := pow_le_pow_left₀ (by linarith) hHalfL 3
    have hCubeLe : (halfIdx : ℚ) ^ 3 ≤
        (halfIdx : ℚ) * ((halfIdx : ℚ) + 1) * ((halfIdx : ℚ) + 2) := by
      have hHP : (0 : ℚ) ≤ (halfIdx : ℚ) := by positivity
      nlinarith
    have hExp : ((n : ℚ) / 2 - 1) ^ 3 =
        (1 / 8 : ℚ) * (n : ℚ) ^ 3 - (3 / 4 : ℚ) * (n : ℚ) ^ 2 + (3 / 2 : ℚ) * (n : ℚ) - 1 := by
      ring
    nlinarith
  have hTopPoly :
      ((n : ℚ) - 1) * (((n : ℚ) - 1) + 1) * (((n : ℚ) - 1) + 2) ≤ (n : ℚ) ^ 3 := by
    nlinarith
  have hNSqPos : (0 : ℚ) ≤ (n : ℚ) ^ 2 := sq_nonneg _
  linarith

lemma cubic_quad_to_fortyOne_twoFifty {n : ℕ} {totCubic totQuad : ℚ}
    (hLargeN : 15376 ≤ n)
    (hCubicLe : totCubic ≤ 41 / 250)
    (hEffQuad : totQuad - (41 / 250 - totCubic) * 15376 ≤ 41) :
    totCubic * (n : ℚ) ^ 3 + totQuad * (n : ℚ) ^ 2 ≤
      (41 / 250 : ℚ) * (n : ℚ) ^ 3 + 41 * (n : ℚ) ^ 2 := by
  have hNGe : (15376 : ℚ) ≤ (n : ℚ) := by exact_mod_cast hLargeN
  have hMarginNonneg : 0 ≤ 41 / 250 - totCubic := by linarith
  have hScaleN :
      (41 / 250 - totCubic) * 15376 ≤ (41 / 250 - totCubic) * (n : ℚ) :=
    mul_le_mul_of_nonneg_left hNGe hMarginNonneg
  have hMulSq := mul_le_mul_of_nonneg_right hScaleN (sq_nonneg (n : ℚ))
  have hQuadBound := mul_le_mul_of_nonneg_right hEffQuad (sq_nonneg (n : ℚ))
  nlinarith

/-- Certificate condition for `NoStrip` (crossover prefix + plain `7 / 48` suffix). -/
def noStripCertOk (vf dHi cLo pStar apSteps pEnd : ℕ) (bins : List (ℕ × ℕ)) : Prop :=
  let totC := 7 / 48 + crossoverPrefixCubic dHi cLo pStar apSteps pEnd bins
  let totQ := crossoverPrefixQuad vf dHi apSteps bins + 1
  totC ≤ 41 / 250 ∧ totQ - (41 / 250 - totC) * 15376 ≤ 41

lemma Automaton.resetThreshold_le_noStrip_word {Q α : Type*}
    [Fintype Q] [DecidableEq Q] [Nonempty Q]
    (A : Automaton Q α) (hSC : A.IsStronglyConnected) (hSync : A.IsSynchronizing)
    {stepIdx vf dHi cLo pStar apSteps pEnd : ℕ} (bins : List (ℕ × ℕ))
    (hLargeN : 15376 ≤ Fintype.card Q)
    (hVfEq : 2 ^ (stepIdx + 1) - 1 = vf)
    (hVfMax : vf ≤ 127)
    (hApPos : 1 ≤ apSteps) (hcLeStar : cLo ≤ pStar)
    (hValid : validApBins pStar bins pEnd = true)
    (hMono : crossoverMonoOk cLo pStar)
    (hCert : noStripCertOk vf dHi cLo pStar apSteps pEnd bins)
    (hShort : 1000 * A.maxCorankAtLength (Fintype.card Q - 1) ≤ dHi * Fintype.card Q)
    (hCorankLo : cLo * Fintype.card Q ≤
      1000 * A.maxCorankAtLength
        (dyadicLengthSeq (Fintype.card Q - 1) (Fintype.card Q - 1) stepIdx)) :
    (A.resetThreshold : ℚ) ≤
      (41 / 250 : ℚ) * (Fintype.card Q : ℚ) ^ 3 + 41 * (Fintype.card Q : ℚ) ^ 2 := by
  set n := Fintype.card Q
  set curLen := dyadicLengthSeq (n - 1) (n - 1) stepIdx
  rcases A.exists_word_maxCorankAtLength hSync curLen with ⟨v, hvLenRaw, hvCorankEq, _⟩
  have hvLen : v.length ≤ vf * (n - 1) := by
    rw [← hVfEq, ← dyadicShortLen_eq (n - 1) stepIdx]
    exact hvLenRaw
  set corank := n - (A.image Finset.univ v).card
  have hCLo : cLo * n ≤ 1000 * corank := by simpa [corank, hvCorankEq] using hCorankLo
  by_cases hAboveHalf : n / 2 < corank
  · have hCorankLtN : corank < n := by
      have hImgPos : 1 ≤ (A.image Finset.univ v).card :=
        Finset.Nonempty.card_pos (A.image_nonempty Finset.univ_nonempty v)
      omega
    rw [← A.minCorankLength_pred_card_eq_resetThreshold,
      A.minCorankLength_eq_add_sum_corankGap hSync
        (by omega : corank ≤ n - 1) (by omega : n - 1 < n)]
    push_cast
    have hMinLeNSq : (A.minCorankLength corank : ℚ) ≤ (n : ℚ) ^ 2 := by
      have hImgLe : (A.image Finset.univ v).card ≤ n := by simpa using A.card_image_le Finset.univ v
      have hMinV := A.minCorankLength_le_of_card_add_le (by omega : (A.image Finset.univ v).card + corank ≤ n)
      have hVLeNSq : v.length ≤ n ^ 2 := by
        calc v.length ≤ vf * (n - 1) := hvLen
          _ ≤ 127 * n := Nat.mul_le_mul hVfMax (Nat.sub_le n 1)
          _ ≤ n * n := Nat.mul_le_mul_right n (by omega : 127 ≤ n)
          _ = n ^ 2 := (sq n).symm
      exact_mod_cast (hMinV.trans hVLeNSq)
    have hSubSum :
        (∑ r ∈ Finset.Ico corank (n - 1), (A.corankGap r : ℚ)) ≤
          (∑ r ∈ Finset.Ico (n / 2) (n - 1), (A.corankGap r : ℚ)) :=
      Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.Ico_subset_Ico (le_of_lt hAboveHalf) le_rfl)
        (fun _ _ _ => by positivity)
    have hHalfTop := A.sum_corankGap_half_to_top_le hSync hLargeN
    have hCoeff : (7 / 48 : ℚ) ≤ 41 / 250 := by norm_num
    have hCubeLe := mul_le_mul_of_nonneg_right hCoeff (by positivity : (0 : ℚ) ≤ (n : ℚ) ^ 3)
    have hNSqPos : (0 : ℚ) ≤ (n : ℚ) ^ 2 := sq_nonneg _
    linarith
  · have hCorankLeHalf : corank ≤ n / 2 := not_lt.mp hAboveHalf
    have hPref := A.minCorankLength_half_le_crossover hSC hSync v bins hLargeN
      hApPos hcLeStar hValid hMono hShort hvLen hCLo hCorankLeHalf
    have hSuff := A.sum_corankGap_half_to_top_le hSync hLargeN
    rw [← A.minCorankLength_pred_card_eq_resetThreshold,
      A.minCorankLength_eq_add_sum_corankGap hSync
        (by omega : n / 2 ≤ n - 1) (by omega : n - 1 < n)]
    push_cast
    have hRaw :
        (A.minCorankLength (n / 2) : ℚ) +
            (∑ r ∈ Finset.Ico (n / 2) (n - 1), (A.corankGap r : ℚ)) ≤
          (7 / 48 + crossoverPrefixCubic dHi cLo pStar apSteps pEnd bins) * (n : ℚ) ^ 3 +
            (crossoverPrefixQuad vf dHi apSteps bins + 1) * (n : ℚ) ^ 2 := by
      linarith
    exact hRaw.trans (cubic_quad_to_fortyOne_twoFifty hLargeN hCert.1 hCert.2)

/-- Linear-word upper-half block cap coefficient (`|v| = O(n)`, so `omegaCost` is purely `O(n)`). -/
def linearStripCapCoeff (subLow subHigh nextHigh stripLow stripHigh mParam : ℕ) : ℚ :=
  let cSubLo : ℚ := (subLow : ℚ) / 1000
  let cSubHi : ℚ := (subHigh : ℚ) / 1000
  let cNextHi : ℚ := (nextHigh : ℚ) / 1000
  let uA : ℚ := (stripLow : ℚ) / 100000
  let pref : ℚ := 1 / 2 + cSubHi
  let num : ℚ := (1 - uA) * ((cNextHi - cSubLo) + 1 / (mParam : ℚ))
  let den : ℚ := (100000 + 100 * (subLow : ℚ) - 2 * (stripHigh : ℚ)) / 100000
  cSubHi ^ 2 + pref * (num / den)

/-- Certificate condition for `Strip` (crossover prefix + linear-word upper-half block cap). -/
def stripCertOk (vf dHi subLow subHigh nextHigh pStar apSteps pEnd : ℕ)
    (bins : List (ℕ × ℕ)) (stripLow stripHigh mParam : ℕ) : Prop :=
  let uA : ℚ := (stripLow : ℚ) / 100000
  let uB : ℚ := (stripHigh : ℚ) / 100000
  let cap := linearStripCapCoeff subLow subHigh nextHigh stripLow stripHigh mParam
  let saving := (uB ^ 3 - uA ^ 3) / 6 - (uB - uA) * cap
  let totC := 7 / 48 + crossoverPrefixCubic dHi subLow pStar apSteps pEnd bins - saving
  let linC : ℚ := (((mParam + 1) * (vf + 1) : ℕ) : ℚ)
  let totQ := crossoverPrefixQuad vf dHi apSteps bins + 4 + (uB - uA) * linC
  totC ≤ 41 / 250 ∧ totQ - (41 / 250 - totC) * 15376 ≤ 41

lemma fixed_strip_cube_rounding_tight_le {uA uB idxARat idxBRat nRat capCoeff linCoeff : ℚ}
    (hNGeTwo : 2 ≤ nRat)
    (hUANonneg : 0 ≤ uA) (hUAOne : uA ≤ 1)
    (hUBHalf : 1 / 2 ≤ uB) (hUBOne : uB ≤ 1)
    (hCapNonneg : 0 ≤ capCoeff) (hLinNonneg : 0 ≤ linCoeff)
    (hIdxANonneg : 0 ≤ idxARat) (_hALeB : idxARat ≤ idxBRat)
    (hIdxAGe : uA * nRat ≤ idxARat) (hIdxALe : idxARat ≤ uA * nRat + 1)
    (hIdxBGe : uB * nRat - 1 ≤ idxBRat) (hIdxBLe : idxBRat ≤ uB * nRat) :
    ((uB ^ 3 - uA ^ 3) / 6 - (uB - uA) * capCoeff) * nRat ^ 3 -
      (2 + (uB - uA) * linCoeff) * nRat ^ 2 ≤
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
        (uB - uA) * capCoeff * nRat ^ 3 + ((uB - uA) * linCoeff) * nRat ^ 2 := by
    have hM := mul_le_mul_of_nonneg_right hDiffLe hCapValPos
    linarith [show ((uB - uA) * nRat) * (capCoeff * nRat ^ 2 + linCoeff * nRat) =
      (uB - uA) * capCoeff * nRat ^ 3 + ((uB - uA) * linCoeff) * nRat ^ 2 by ring]
  have hNSqPos : 0 ≤ nRat ^ 2 := sq_nonneg _
  linarith

lemma Automaton.resetThreshold_le_strip_word {Q α : Type*}
    [Fintype Q] [DecidableEq Q] [Nonempty Q]
    (A : Automaton Q α) (hSC : A.IsStronglyConnected) (hSync : A.IsSynchronizing)
    {stepIdx vf dHi subLow subHigh nextHigh pStar apSteps pEnd : ℕ}
    (bins : List (ℕ × ℕ)) {stripLow stripHigh mParam : ℕ}
    (hLargeN : 15376 ≤ Fintype.card Q)
    (hVfEq : 2 ^ (stepIdx + 1) - 1 = vf)
    (hMPos : 1 ≤ mParam)
    (hSubOrder : subLow ≤ subHigh) (hNextOrder : subHigh ≤ nextHigh)
    (hSubHalf : subHigh ≤ 500)
    (hStripLow : 50000 ≤ stripLow) (hWidthGe : stripLow + 20 ≤ stripHigh)
    (hStripHigh : stripHigh ≤ 80000)
    (hDenSlack : 2 * stripHigh + 2 ≤ 100000 + 100 * subLow)
    (hApPos : 1 ≤ apSteps) (hcLeStar : subLow ≤ pStar)
    (hValid : validApBins pStar bins pEnd = true)
    (hMono : crossoverMonoOk subLow pStar)
    (hCert : stripCertOk vf dHi subLow subHigh nextHigh pStar apSteps pEnd bins
      stripLow stripHigh mParam)
    (hShort : 1000 * A.maxCorankAtLength (Fintype.card Q - 1) ≤ dHi * Fintype.card Q)
    (hCorankLo : subLow * Fintype.card Q ≤
      1000 * A.maxCorankAtLength
        (dyadicLengthSeq (Fintype.card Q - 1) (Fintype.card Q - 1) stepIdx))
    (hCorankHi : 1000 * A.maxCorankAtLength
        (dyadicLengthSeq (Fintype.card Q - 1) (Fintype.card Q - 1) stepIdx) ≤
      subHigh * Fintype.card Q)
    (hCorankNext : 1000 * A.maxCorankAtLength
        (dyadicLengthSeq (Fintype.card Q - 1) (Fintype.card Q - 1) (stepIdx + 1)) ≤
      nextHigh * Fintype.card Q) :
    (A.resetThreshold : ℚ) ≤
      (41 / 250 : ℚ) * (Fintype.card Q : ℚ) ^ 3 + 41 * (Fintype.card Q : ℚ) ^ 2 := by
  set n := Fintype.card Q
  have hNPosRat : (0 : ℚ) < (n : ℚ) := by positivity
  set curLen := dyadicLengthSeq (n - 1) (n - 1) stepIdx
  set nextLen := dyadicLengthSeq (n - 1) (n - 1) (stepIdx + 1)
  rcases A.exists_word_maxCorankAtLength hSync curLen with ⟨v, hvLenRaw, hvCorankEq, _⟩
  have hvLen : v.length ≤ vf * (n - 1) := by
    rw [← hVfEq, ← dyadicShortLen_eq (n - 1) stepIdx]
    exact hvLenRaw
  set corank := n - (A.image Finset.univ v).card
  have hCLo : subLow * n ≤ 1000 * corank := by simpa [corank, hvCorankEq] using hCorankLo
  have hCHi : 1000 * corank ≤ subHigh * n := by simpa [corank, hvCorankEq] using hCorankHi
  have hCorankLeHalf : corank ≤ n / 2 := by
    have : 1000 * corank ≤ 500 * n := hCHi.trans (Nat.mul_le_mul_right n hSubHalf)
    omega
  have hDoubleLeNext : 2 * v.length + (n - 1) ≤ nextLen := by
    dsimp [nextLen, curLen, dyadicLengthSeq] at hvLenRaw ⊢
    omega
  have hDoubleCorankNat :
      1000 * A.maxCorankAtLength (2 * v.length + (n - 1)) ≤ nextHigh * n :=
    (Nat.mul_le_mul_left 1000 (A.maxCorankAtLength_mono hDoubleLeNext)).trans hCorankNext
  have hPref := A.minCorankLength_half_le_crossover hSC hSync v bins hLargeN
    hApPos hcLeStar hValid hMono hShort hvLen hCLo hCorankLeHalf
  set halfIdx := n / 2
  set idxA := (stripLow * n + 99999) / 100000
  set idxB := (stripHigh * n) / 100000
  have hHalfLeA : halfIdx ≤ idxA := by
    dsimp [halfIdx, idxA]
    have hFifty : n / 2 = (50000 * n) / 100000 := by omega
    rw [hFifty]
    exact Nat.div_le_div_right
      ((Nat.mul_le_mul_right n hStripLow).trans (Nat.le_add_right _ 99999))
  have hALeB : idxA ≤ idxB := by
    dsimp [idxA, idxB]
    have hStepMargin : stripLow * n + 99999 ≤ (stripLow + 20) * n := by
      have hExp : (stripLow + 20) * n = stripLow * n + 20 * n := Nat.add_mul stripLow 20 n
      rw [hExp]
      -- Note `20 * 15376 = 307520 ≥ 99999`!
      omega
    exact Nat.div_le_div_right (hStepMargin.trans (Nat.mul_le_mul_right n hWidthGe))
  have hBLePred : idxB ≤ n - 1 := by
    dsimp [idxB]
    have hDivLe : (stripHigh * n) / 100000 ≤ (80000 * n) / 100000 :=
      Nat.div_le_div_right (Nat.mul_le_mul_right n hStripHigh)
    omega
  set capCoeff := linearStripCapCoeff subLow subHigh nextHigh stripLow stripHigh mParam
  set linCoeff : ℚ := (((mParam + 1) * (vf + 1) : ℕ) : ℚ)
  set capVal : ℚ := capCoeff * (n : ℚ) ^ 2 + linCoeff * (n : ℚ)
  set omegaCost := (mParam + 1) * (v.length + (n - 1)) + 1
  have hOmegaBound : (omegaCost : ℚ) ≤ linCoeff * (n : ℚ) := by
    have hVAdd : v.length + (n - 1) ≤ (vf + 1) * (n - 1) := by
      calc v.length + (n - 1) ≤ vf * (n - 1) + (n - 1) := Nat.add_le_add_right hvLen (n - 1)
        _ = (vf + 1) * (n - 1) := by ring
    have hMul := Nat.mul_le_mul_left (mParam + 1) hVAdd
    have hPosProd : 1 ≤ (mParam + 1) * (vf + 1) :=
      Nat.mul_le_mul (Nat.le_add_left 1 mParam) (Nat.le_add_left 1 vf)
    have hSubProd : (mParam + 1) * ((vf + 1) * (n - 1)) + 1 ≤
        ((mParam + 1) * (vf + 1)) * n := by
      have hId : (mParam + 1) * ((vf + 1) * (n - 1)) =
          ((mParam + 1) * (vf + 1)) * (n - 1) := by ring
      rw [hId, Nat.mul_sub_left_distrib, mul_one]
      have hLeN : (mParam + 1) * (vf + 1) ≤ ((mParam + 1) * (vf + 1)) * n :=
        Nat.le_mul_of_pos_right _ (by omega)
      omega
    have hOmNat : omegaCost ≤ ((mParam + 1) * (vf + 1)) * n := by
      dsimp [omegaCost]; omega
    have hCast : (omegaCost : ℚ) ≤ ((((mParam + 1) * (vf + 1)) * n : ℕ) : ℚ) := by
      exact_mod_cast hOmNat
    rw [Nat.cast_mul] at hCast
    exact hCast
  have hCapOnStrip : ∀ r ∈ Finset.Ico idxA idxB, (A.corankGap r : ℚ) ≤ capVal := by
    intro r hr
    rcases Finset.mem_Ico.mp hr with ⟨hrGeA, hrLtB⟩
    have hrLtPred : r + 1 < n := by omega
    have hRMulUpper : 100000 * r < stripHigh * n := by
      have hFirstBound : 100000 * r < 100000 * idxB := Nat.mul_lt_mul_of_pos_left hrLtB (by decide)
      have hSecondBound : 100000 * idxB ≤ stripHigh * n := Nat.mul_div_le (stripHigh * n) 100000
      exact lt_of_lt_of_le hFirstBound hSecondBound
    have hRMulLower : stripLow * n ≤ 100000 * r := by
      have hALow : stripLow * n ≤ 100000 * idxA := by
        dsimp [idxA]
        have hMod := Nat.div_add_mod (stripLow * n + 99999) 100000
        have hRem := Nat.mod_lt (stripLow * n + 99999) (by decide : 0 < 100000)
        omega
      exact hALow.trans (Nat.mul_le_mul_left 100000 hrGeA)
    have hCorankLeN : corank ≤ n := Nat.sub_le n _
    have hCLoHundred : (100 * subLow) * n ≤ 100000 * corank := by
      have hM := Nat.mul_le_mul_left 100 hCLo
      linarith
    have hDenMarginNat :
        (100000 + 100 * subLow) * n ≤
          100000 * (2 * (n - r) - (n - corank)) + 2 * (stripHigh * n) := by
      rw [Nat.add_mul 100000 (100 * subLow) n]
      omega
    have hTwoStripLt : 2 * (stripHigh * n) < (100000 + 100 * subLow) * n := by
      have hStrictCoeff : 2 * stripHigh < 100000 + 100 * subLow := by omega
      calc 2 * (stripHigh * n) = (2 * stripHigh) * n := by ring
        _ < (100000 + 100 * subLow) * n := Nat.mul_lt_mul_of_pos_right hStrictCoeff (by omega)
    have hDenPosNat : n - corank < 2 * (n - r) := by omega
    have hRaw := A.corankGap_le_singularityFree_cap_rat hSC hSync v hrLtPred hMPos hDenPosNat
    dsimp only at hRaw
    set cSubLo : ℚ := (subLow : ℚ) / 1000
    set cSubHi : ℚ := (subHigh : ℚ) / 1000
    set cNextHi : ℚ := (nextHigh : ℚ) / 1000
    set uA : ℚ := (stripLow : ℚ) / 100000
    set denRat : ℚ := (100000 + 100 * (subLow : ℚ) - 2 * (stripHigh : ℚ)) / 100000
    have hCorankLeHiRat : (corank : ℚ) ≤ cSubHi * (n : ℚ) := by
      dsimp [cSubHi]
      have hCast : (1000 : ℚ) * (corank : ℚ) ≤ (subHigh : ℚ) * (n : ℚ) := by exact_mod_cast hCHi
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
      have hCast : (stripLow : ℚ) * (n : ℚ) ≤ 100000 * (r : ℚ) := by exact_mod_cast hRMulLower
      linarith
    have hDefectLe :
        (((A.maxCorankAtLength (2 * v.length + (n - 1)) - corank) + n / mParam : ℕ) : ℚ) ≤
          ((cNextHi - cSubLo) + 1 / (mParam : ℚ)) * (n : ℚ) := by
      rw [Nat.cast_add]
      have hDiffNat :
          1000 * (A.maxCorankAtLength (2 * v.length + (n - 1)) - corank) + subLow * n ≤
            nextHigh * n := by
        have hSubLeNext : subLow * n ≤ nextHigh * n :=
          Nat.mul_le_mul_right n (hSubOrder.trans hNextOrder)
        omega
      have hDiffCast :
          (1000 : ℚ) * ((A.maxCorankAtLength (2 * v.length + (n - 1)) - corank : ℕ) : ℚ) +
            (subLow : ℚ) * (n : ℚ) ≤ (nextHigh : ℚ) * (n : ℚ) := by
        exact_mod_cast hDiffNat
      have hDivM := nat_div_cast_le_rat n mParam
      have hExpandRhs :
          ((cNextHi - cSubLo) + 1 / (mParam : ℚ)) * (n : ℚ) =
            (cNextHi - cSubLo) * (n : ℚ) + (n : ℚ) / (mParam : ℚ) := by ring
      rw [hExpandRhs]
      dsimp [cNextHi, cSubLo]
      linarith
    have hDenRatPos : 0 < denRat := by
      dsimp [denRat]
      have hCastSlack : 2 * (stripHigh : ℚ) + 2 ≤ 100000 + 100 * (subLow : ℚ) := by
        exact_mod_cast hDenSlack
      linarith
    have hDenGe : denRat * (n : ℚ) ≤ ((2 * (n - r) - (n - corank) : ℕ) : ℚ) := by
      dsimp [denRat]
      have hCast :
          (100000 + 100 * (subLow : ℚ)) * (n : ℚ) ≤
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
          linCoeff * (n : ℚ) =
        capVal := by
      dsimp [capVal, capCoeff, linearStripCapCoeff, cSubLo, cSubHi, cNextHi, uA, denRat]
      ring
    linarith
  have hSuffix := A.sum_corankGap_with_subinterval_cap hSync hHalfLeA hALeB hBLePred hCapOnStrip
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
    have : (50000 : ℚ) ≤ (stripHigh : ℚ) := by exact_mod_cast (by omega : 50000 ≤ stripHigh)
    linarith
  have hCapCoeffNonneg : 0 ≤ capCoeff := by
    dsimp [capCoeff, linearStripCapCoeff]
    have hCastSlack : 2 * (stripHigh : ℚ) + 2 ≤ 100000 + 100 * (subLow : ℚ) := by
      exact_mod_cast hDenSlack
    have hDenP : (0 : ℚ) < (100000 + 100 * (subLow : ℚ) - 2 * (stripHigh : ℚ)) / 100000 :=
      by linarith
    have hNextGeLo : (subLow : ℚ) / 1000 ≤ (nextHigh : ℚ) / 1000 :=
      div_le_div_of_nonneg_right (by exact_mod_cast (hSubOrder.trans hNextOrder)) (by norm_num)
    have hOneSubUA : 0 ≤ 1 - (stripLow : ℚ) / 100000 := by
      have : (stripLow : ℚ) / 100000 ≤ 1 := hUAOne
      linarith
    have hNumP : 0 ≤ (1 - (stripLow : ℚ) / 100000) *
        (((nextHigh : ℚ) / 1000 - (subLow : ℚ) / 1000) + 1 / (mParam : ℚ)) :=
      mul_nonneg hOneSubUA (by linarith [show (0 : ℚ) ≤ 1 / (mParam : ℚ) by positivity])
    have hDivP := div_nonneg hNumP (le_of_lt hDenP)
    positivity
  have hLinCoeffNonneg : 0 ≤ linCoeff := by dsimp [linCoeff]; positivity
  have hStripRound := fixed_strip_cube_rounding_tight_le hNGeTwo hUANonneg hUAOne hUBHalf hUBOne
    hCapCoeffNonneg hLinCoeffNonneg
    (by positivity : (0 : ℚ) ≤ (idxA : ℚ)) (by exact_mod_cast hALeB)
    hIdxAGe hIdxALe hIdxBGe hIdxBLe
  have hCapValDef : capVal = capCoeff * (n : ℚ) ^ 2 + linCoeff * (n : ℚ) := rfl
  rw [hCapValDef] at hSuffix
  rw [← A.minCorankLength_pred_card_eq_resetThreshold,
    A.minCorankLength_eq_add_sum_corankGap hSync
      (hHalfLeA.trans (hALeB.trans hBLePred)) (by omega : n - 1 < n)]
  push_cast
  have hRaw :
      (A.minCorankLength halfIdx : ℚ) +
          (∑ r ∈ Finset.Ico halfIdx (n - 1), (A.corankGap r : ℚ)) ≤
        (7 / 48 + crossoverPrefixCubic dHi subLow pStar apSteps pEnd bins -
          ((uBTarget ^ 3 - uATarget ^ 3) / 6 - (uBTarget - uATarget) * capCoeff)) * (n : ℚ) ^ 3 +
        (crossoverPrefixQuad vf dHi apSteps bins + 4 + (uBTarget - uATarget) * linCoeff) *
          (n : ℚ) ^ 2 := by
    linarith
  exact hRaw.trans (cubic_quad_to_fortyOne_twoFifty hLargeN hCert.1 hCert.2)

/-! ### Tactic macros and unconditional all-`n` small-remainder theorems -/

local macro "apply_nostrip_word " hSC:ident hSync:ident hLargeN:ident
    step:num vfVal:num dHiVal:num cLoVal:num pStarVal:num apSVal:num pEndVal:num
    binsTerm:term "," hShortHyp:ident "," hLoHyp:ident : tactic =>
  `(tactic| exact Automaton.resetThreshold_le_noStrip_word _ $hSC $hSync
      (stepIdx := $step) (vf := $vfVal) (dHi := $dHiVal) (cLo := $cLoVal)
      (pStar := $pStarVal) (apSteps := $apSVal) (pEnd := $pEndVal) $binsTerm
      $hLargeN (by decide) (by decide) (by decide) (by decide) (by decide)
      (by norm_num [crossoverMonoOk])
      (by norm_num [noStripCertOk, crossoverPrefixCubic, crossoverPrefixQuad,
            apBinsCubic, apBinsQuad, apBinCap, shitovWeight])
      $hShortHyp $hLoHyp)

local macro "apply_strip_word " hSC:ident hSync:ident hLargeN:ident
    step:num vfVal:num dHiVal:num subLoVal:num subHiVal:num nextHiVal:num
    pStarVal:num apSVal:num pEndVal:num binsTerm:term ","
    sLoVal:num sHiVal:num mVal:num ","
    hShortHyp:ident "," hLoHyp:ident "," hHiHyp:ident "," hNextHyp:ident : tactic =>
  `(tactic| exact Automaton.resetThreshold_le_strip_word _ $hSC $hSync
      (stepIdx := $step) (vf := $vfVal) (dHi := $dHiVal)
      (subLow := $subLoVal) (subHigh := $subHiVal) (nextHigh := $nextHiVal)
      (pStar := $pStarVal) (apSteps := $apSVal) (pEnd := $pEndVal) $binsTerm
      (stripLow := $sLoVal) (stripHigh := $sHiVal) (mParam := $mVal)
      $hLargeN (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by norm_num [crossoverMonoOk])
      (by norm_num [stripCertOk, linearStripCapCoeff, crossoverPrefixCubic, crossoverPrefixQuad,
            apBinsCubic, apBinsQuad, apBinCap, shitovWeight])
      $hShortHyp $hLoHyp $hHiHyp $hNextHyp)

lemma Automaton.resetThreshold_le_fortyOne_twoFifty_belowSixtyEight {Q α : Type*}
    [Fintype Q] [DecidableEq Q] [Nonempty Q]
    (A : Automaton Q α) (hSC : A.IsStronglyConnected) (hSync : A.IsSynchronizing)
    (hLargeN : 15376 ≤ Fintype.card Q)
    (hBelowBandE :
      1000 * A.maxCorankAtLength
        (dyadicLengthSeq (Fintype.card Q - 1) (Fintype.card Q - 1) 0) ≤
        68 * Fintype.card Q) :
    (A.resetThreshold : ℚ) ≤
      (41 / 250 : ℚ) * (Fintype.card Q : ℚ) ^ 3 + 41 * (Fintype.card Q : ℚ) ^ 2 := by
  set n := Fintype.card Q
  let cAt : ℕ → ℕ := fun k =>
    1000 * A.maxCorankAtLength (dyadicLengthSeq (n - 1) (n - 1) k)
  by_cases hBandD : 65 * n ≤ cAt 0
  · have hDHiCur : cAt 0 ≤ 68 * n := hBelowBandE
    by_cases hMidDA : 70 * n ≤ cAt 1
    swap
    · have hNextLe : cAt 1 ≤ 70 * n := le_of_lt (not_le.mp hMidDA)
      have hCurTop : cAt 0 ≤ 70 * n :=
        (Nat.mul_le_mul_left 1000 (A.maxCorankAtLength_mono (dyadicLengthSeq_mono _ _ 0))).trans hNextLe
      by_cases hSubDAd : 68 * n ≤ cAt 0
      · apply_strip_word hSC hSync hLargeN 0 1 68 68 70 70 221 1 221 [], 50000 51869 200, hDHiCur, hSubDAd, hCurTop, hNextLe
      have hUpDAd : cAt 0 ≤ 68 * n := le_of_lt (not_le.mp hSubDAd)
      by_cases hSubDAc : 67 * n ≤ cAt 0
      · apply_strip_word hSC hSync hLargeN 0 1 68 67 68 70 217 1 217 [], 50000 51172 400, hDHiCur, hSubDAc, hUpDAd, hNextLe
      have hUpDAc : cAt 0 ≤ 67 * n := le_of_lt (not_le.mp hSubDAc)
      by_cases hSubDAb : 66 * n ≤ cAt 0
      · apply_strip_word hSC hSync hLargeN 0 1 68 66 67 70 217 1 217 [], 50000 51814 400, hDHiCur, hSubDAb, hUpDAc, hNextLe
      have hUpDAb : cAt 0 ≤ 66 * n := le_of_lt (not_le.mp hSubDAb)
      apply_strip_word hSC hSync hLargeN 0 1 68 65 66 70 217 45 310 [(217, 240), (240, 263), (263, 286), (286, 310)], 50000 51786 400, hDHiCur, hBandD, hUpDAb, hNextLe
    by_cases hMidDB : 77 * n ≤ cAt 2
    swap
    · have hNextLe : cAt 2 ≤ 77 * n := le_of_lt (not_le.mp hMidDB)
      have hCurTop : cAt 1 ≤ 77 * n :=
        (Nat.mul_le_mul_left 1000 (A.maxCorankAtLength_mono (dyadicLengthSeq_mono _ _ 1))).trans hNextLe
      by_cases hSubDBd : 75 * n ≤ cAt 1
      · apply_strip_word hSC hSync hLargeN 1 3 68 75 77 77 225 1 225 [], 50000 51312 200, hDHiCur, hSubDBd, hCurTop, hNextLe
      have hUpDBd : cAt 1 ≤ 75 * n := le_of_lt (not_le.mp hSubDBd)
      by_cases hSubDBc : 73 * n ≤ cAt 1
      · apply_strip_word hSC hSync hLargeN 1 3 68 73 75 77 225 1 225 [], 50000 51277 200, hDHiCur, hSubDBc, hUpDBd, hNextLe
      have hUpDBc : cAt 1 ≤ 73 * n := le_of_lt (not_le.mp hSubDBc)
      by_cases hSubDBb : 71 * n ≤ cAt 1
      · apply_strip_word hSC hSync hLargeN 1 3 68 71 73 77 221 75 310 [(221, 243), (243, 265), (265, 287), (287, 310)], 50000 51242 200, hDHiCur, hSubDBb, hUpDBc, hNextLe
      have hUpDBb : cAt 1 ≤ 71 * n := le_of_lt (not_le.mp hSubDBb)
      apply_strip_word hSC hSync hLargeN 1 3 68 70 71 77 221 75 310 [(221, 243), (243, 265), (265, 287), (287, 310)], 50000 51224 400, hDHiCur, hMidDA, hUpDBb, hNextLe
    by_cases hMidDC : 86 * n ≤ cAt 3
    swap
    · have hNextLe : cAt 3 ≤ 86 * n := le_of_lt (not_le.mp hMidDC)
      have hCurTop : cAt 2 ≤ 86 * n :=
        (Nat.mul_le_mul_left 1000 (A.maxCorankAtLength_mono (dyadicLengthSeq_mono _ _ 2))).trans hNextLe
      by_cases hSubDCd : 83 * n ≤ cAt 2
      · apply_strip_word hSC hSync hLargeN 2 7 68 83 86 86 229 75 310 [(229, 249), (249, 269), (269, 289), (289, 310)], 50000 50829 100, hDHiCur, hSubDCd, hCurTop, hNextLe
      have hUpDCd : cAt 2 ≤ 83 * n := le_of_lt (not_le.mp hSubDCd)
      by_cases hSubDCc : 81 * n ≤ cAt 2
      · apply_strip_word hSC hSync hLargeN 2 7 68 81 83 86 229 110 310 [(229, 249), (249, 269), (269, 289), (289, 310)], 50000 50809 100, hDHiCur, hSubDCc, hUpDCd, hNextLe
      have hUpDCc : cAt 2 ≤ 81 * n := le_of_lt (not_le.mp hSubDCc)
      by_cases hSubDCb : 79 * n ≤ cAt 2
      · apply_strip_word hSC hSync hLargeN 2 7 68 79 81 86 225 110 310 [(225, 246), (246, 267), (267, 288), (288, 310)], 50000 50789 200, hDHiCur, hSubDCb, hUpDCc, hNextLe
      have hUpDCb : cAt 2 ≤ 79 * n := le_of_lt (not_le.mp hSubDCb)
      apply_strip_word hSC hSync hLargeN 2 7 68 77 79 86 225 110 310 [(225, 246), (246, 267), (267, 288), (288, 310)], 50000 51347 200, hDHiCur, hMidDB, hUpDCb, hNextLe
    by_cases hMidDD : 99 * n ≤ cAt 4
    swap
    · have hNextLe : cAt 4 ≤ 99 * n := le_of_lt (not_le.mp hMidDD)
      have hCurTop : cAt 3 ≤ 99 * n :=
        (Nat.mul_le_mul_left 1000 (A.maxCorankAtLength_mono (dyadicLengthSeq_mono _ _ 3))).trans hNextLe
      by_cases hSubDDd : 95 * n ≤ cAt 3
      · apply_strip_word hSC hSync hLargeN 3 15 68 95 99 99 241 75 310 [(241, 258), (258, 275), (275, 292), (292, 310)], 50000 50474 50, hDHiCur, hSubDDd, hCurTop, hNextLe
      have hUpDDd : cAt 3 ≤ 95 * n := le_of_lt (not_le.mp hSubDDd)
      by_cases hSubDDc : 92 * n ≤ cAt 3
      · apply_strip_word hSC hSync hLargeN 3 15 68 92 95 99 237 75 310 [(237, 255), (255, 273), (273, 291), (291, 310)], 50000 50459 100, hDHiCur, hSubDDc, hUpDDd, hNextLe
      have hUpDDc : cAt 3 ≤ 92 * n := le_of_lt (not_le.mp hSubDDc)
      by_cases hSubDDb : 89 * n ≤ cAt 3
      · apply_strip_word hSC hSync hLargeN 3 15 68 89 92 99 233 110 310 [(233, 252), (252, 271), (271, 290), (290, 310)], 50000 50889 100, hDHiCur, hSubDDb, hUpDDc, hNextLe
      have hUpDDb : cAt 3 ≤ 89 * n := le_of_lt (not_le.mp hSubDDb)
      apply_strip_word hSC hSync hLargeN 3 15 68 86 89 99 233 75 310 [(233, 252), (252, 271), (271, 290), (290, 310)], 50000 50859 200, hDHiCur, hMidDC, hUpDDb, hNextLe
    apply_nostrip_word hSC hSync hLargeN 4 31 68 99 242 130 340 [(242, 261), (261, 281), (281, 300), (300, 320), (320, 340)], hDHiCur, hMidDD
  have hBelowBandD : cAt 0 ≤ 65 * n := le_of_lt (not_le.mp hBandD)
  by_cases hBandC : 62 * n ≤ cAt 0
  · have hDHiCur : cAt 0 ≤ 65 * n := hBelowBandD
    by_cases hMidCA : 67 * n ≤ cAt 1
    swap
    · have hNextLe : cAt 1 ≤ 67 * n := le_of_lt (not_le.mp hMidCA)
      have hCurTop : cAt 0 ≤ 67 * n :=
        (Nat.mul_le_mul_left 1000 (A.maxCorankAtLength_mono (dyadicLengthSeq_mono _ _ 0))).trans hNextLe
      by_cases hSubCAd : 65 * n ≤ cAt 0
      · apply_strip_word hSC hSync hLargeN 0 1 65 65 67 67 217 1 217 [], 50000 51786 200, hDHiCur, hSubCAd, hCurTop, hNextLe
      have hUpCAd : cAt 0 ≤ 65 * n := le_of_lt (not_le.mp hSubCAd)
      by_cases hSubCAc : 64 * n ≤ cAt 0
      · apply_strip_word hSC hSync hLargeN 0 1 65 64 65 67 217 1 217 [], 50000 51119 400, hDHiCur, hSubCAc, hUpCAd, hNextLe
      have hUpCAc : cAt 0 ≤ 64 * n := le_of_lt (not_le.mp hSubCAc)
      by_cases hSubCAb : 63 * n ≤ cAt 0
      · apply_strip_word hSC hSync hLargeN 0 1 65 63 64 67 213 75 310 [(213, 237), (237, 261), (261, 285), (285, 310)], 50000 51102 400, hDHiCur, hSubCAb, hUpCAc, hNextLe
      have hUpCAb : cAt 0 ≤ 63 * n := le_of_lt (not_le.mp hSubCAb)
      apply_strip_word hSC hSync hLargeN 0 1 65 62 63 67 213 75 310 [(213, 237), (237, 261), (261, 285), (285, 310)], 50000 51084 400, hDHiCur, hBandC, hUpCAb, hNextLe
    by_cases hMidCB : 75 * n ≤ cAt 2
    swap
    · have hNextLe : cAt 2 ≤ 75 * n := le_of_lt (not_le.mp hMidCB)
      have hCurTop : cAt 1 ≤ 75 * n :=
        (Nat.mul_le_mul_left 1000 (A.maxCorankAtLength_mono (dyadicLengthSeq_mono _ _ 1))).trans hNextLe
      by_cases hSubCBd : 73 * n ≤ cAt 1
      · apply_strip_word hSC hSync hLargeN 1 3 65 73 75 75 225 1 225 [], 50000 51277 200, hDHiCur, hSubCBd, hCurTop, hNextLe
      have hUpCBd : cAt 1 ≤ 73 * n := le_of_lt (not_le.mp hSubCBd)
      by_cases hSubCBc : 71 * n ≤ cAt 1
      · apply_strip_word hSC hSync hLargeN 1 3 65 71 73 75 221 45 310 [(221, 243), (243, 265), (265, 287), (287, 310)], 50000 51242 200, hDHiCur, hSubCBc, hUpCBd, hNextLe
      have hUpCBc : cAt 1 ≤ 71 * n := le_of_lt (not_le.mp hSubCBc)
      by_cases hSubCBb : 69 * n ≤ cAt 1
      · apply_strip_word hSC hSync hLargeN 1 3 65 69 71 75 217 110 310 [(217, 240), (240, 263), (263, 286), (286, 310)], 50000 51207 200, hDHiCur, hSubCBb, hUpCBc, hNextLe
      have hUpCBb : cAt 1 ≤ 69 * n := le_of_lt (not_le.mp hSubCBb)
      apply_strip_word hSC hSync hLargeN 1 3 65 67 69 75 217 110 310 [(217, 240), (240, 263), (263, 286), (286, 310)], 50000 51172 400, hDHiCur, hMidCA, hUpCBb, hNextLe
    by_cases hMidCC : 84 * n ≤ cAt 3
    swap
    · have hNextLe : cAt 3 ≤ 84 * n := le_of_lt (not_le.mp hMidCC)
      have hCurTop : cAt 2 ≤ 84 * n :=
        (Nat.mul_le_mul_left 1000 (A.maxCorankAtLength_mono (dyadicLengthSeq_mono _ _ 2))).trans hNextLe
      by_cases hSubCCd : 81 * n ≤ cAt 2
      · apply_strip_word hSC hSync hLargeN 2 7 65 81 84 84 229 45 310 [(229, 249), (249, 269), (269, 289), (289, 310)], 50000 50809 100, hDHiCur, hSubCCd, hCurTop, hNextLe
      have hUpCCd : cAt 2 ≤ 81 * n := le_of_lt (not_le.mp hSubCCd)
      by_cases hSubCCc : 79 * n ≤ cAt 2
      · apply_strip_word hSC hSync hLargeN 2 7 65 79 81 84 225 110 310 [(225, 246), (246, 267), (267, 288), (288, 310)], 50000 50789 100, hDHiCur, hSubCCc, hUpCCd, hNextLe
      have hUpCCc : cAt 2 ≤ 79 * n := le_of_lt (not_le.mp hSubCCc)
      by_cases hSubCCb : 77 * n ≤ cAt 2
      · apply_strip_word hSC hSync hLargeN 2 7 65 77 79 84 225 75 310 [(225, 246), (246, 267), (267, 288), (288, 310)], 50000 50769 200, hDHiCur, hSubCCb, hUpCCc, hNextLe
      have hUpCCb : cAt 2 ≤ 77 * n := le_of_lt (not_le.mp hSubCCb)
      apply_strip_word hSC hSync hLargeN 2 7 65 75 77 84 221 110 310 [(221, 243), (243, 265), (265, 287), (287, 310)], 50000 51312 200, hDHiCur, hMidCB, hUpCCb, hNextLe
    by_cases hMidCD : 97 * n ≤ cAt 4
    swap
    · have hNextLe : cAt 4 ≤ 97 * n := le_of_lt (not_le.mp hMidCD)
      have hCurTop : cAt 3 ≤ 97 * n :=
        (Nat.mul_le_mul_left 1000 (A.maxCorankAtLength_mono (dyadicLengthSeq_mono _ _ 3))).trans hNextLe
      by_cases hSubCDd : 93 * n ≤ cAt 3
      · apply_strip_word hSC hSync hLargeN 3 15 65 93 97 97 237 75 310 [(237, 255), (255, 273), (273, 291), (291, 310)], 50000 50464 50, hDHiCur, hSubCDd, hCurTop, hNextLe
      have hUpCDd : cAt 3 ≤ 93 * n := le_of_lt (not_le.mp hSubCDd)
      by_cases hSubCDc : 90 * n ≤ cAt 3
      · apply_strip_word hSC hSync hLargeN 3 15 65 90 93 97 237 75 310 [(237, 255), (255, 273), (273, 291), (291, 310)], 50000 50449 100, hDHiCur, hSubCDc, hUpCDd, hNextLe
      have hUpCDc : cAt 3 ≤ 90 * n := le_of_lt (not_le.mp hSubCDc)
      by_cases hSubCDb : 87 * n ≤ cAt 3
      · apply_strip_word hSC hSync hLargeN 3 15 65 87 90 97 233 110 310 [(233, 252), (252, 271), (271, 290), (290, 310)], 50000 50434 100, hDHiCur, hSubCDb, hUpCDc, hNextLe
      have hUpCDb : cAt 3 ≤ 87 * n := le_of_lt (not_le.mp hSubCDb)
      apply_strip_word hSC hSync hLargeN 3 15 65 84 87 97 229 75 310 [(229, 249), (249, 269), (269, 289), (289, 310)], 50000 50839 200, hDHiCur, hMidCC, hUpCDb, hNextLe
    apply_nostrip_word hSC hSync hLargeN 4 31 65 97 240 130 340 [(240, 260), (260, 280), (280, 300), (300, 320), (320, 340)], hDHiCur, hMidCD
  have hBelowBandC : cAt 0 ≤ 62 * n := le_of_lt (not_le.mp hBandC)
  by_cases hBandB : 56 * n ≤ cAt 0
  · have hDHiCur : cAt 0 ≤ 62 * n := hBelowBandC
    by_cases hMidBA : 60 * n ≤ cAt 1
    swap
    · have hNextLe : cAt 1 ≤ 60 * n := le_of_lt (not_le.mp hMidBA)
      have hCurTop : cAt 0 ≤ 60 * n :=
        (Nat.mul_le_mul_left 1000 (A.maxCorankAtLength_mono (dyadicLengthSeq_mono _ _ 0))).trans hNextLe
      by_cases hSubBAc : 58 * n ≤ cAt 0
      · apply_strip_word hSC hSync hLargeN 0 1 62 58 60 60 209 75 310 [(209, 234), (234, 259), (259, 284), (284, 310)], 50000 51014 200, hDHiCur, hSubBAc, hCurTop, hNextLe
      have hUpBAc : cAt 0 ≤ 58 * n := le_of_lt (not_le.mp hSubBAc)
      by_cases hSubBAb : 57 * n ≤ cAt 0
      · apply_strip_word hSC hSync hLargeN 0 1 62 57 58 60 209 45 310 [(209, 234), (234, 259), (259, 284), (284, 310)], 50000 51566 400, hDHiCur, hSubBAb, hUpBAc, hNextLe
      have hUpBAb : cAt 0 ≤ 57 * n := le_of_lt (not_le.mp hSubBAb)
      apply_strip_word hSC hSync hLargeN 0 1 62 56 57 60 205 110 310 [(205, 231), (231, 257), (257, 283), (283, 310)], 50000 50979 400, hDHiCur, hBandB, hUpBAb, hNextLe
    by_cases hMidBB : 67 * n ≤ cAt 2
    swap
    · have hNextLe : cAt 2 ≤ 67 * n := le_of_lt (not_le.mp hMidBB)
      have hCurTop : cAt 1 ≤ 67 * n :=
        (Nat.mul_le_mul_left 1000 (A.maxCorankAtLength_mono (dyadicLengthSeq_mono _ _ 1))).trans hNextLe
      by_cases hSubBBc : 64 * n ≤ cAt 1
      · apply_strip_word hSC hSync hLargeN 1 3 62 64 67 67 213 45 310 [(213, 237), (237, 261), (261, 285), (285, 310)], 50000 51119 200, hDHiCur, hSubBBc, hCurTop, hNextLe
      have hUpBBc : cAt 1 ≤ 64 * n := le_of_lt (not_le.mp hSubBBc)
      by_cases hSubBBb : 62 * n ≤ cAt 1
      · apply_strip_word hSC hSync hLargeN 1 3 62 62 64 67 213 45 310 [(213, 237), (237, 261), (261, 285), (285, 310)], 50000 51084 400, hDHiCur, hSubBBb, hUpBBc, hNextLe
      have hUpBBb : cAt 1 ≤ 62 * n := le_of_lt (not_le.mp hSubBBb)
      apply_strip_word hSC hSync hLargeN 1 3 62 60 62 67 209 110 355 [(209, 245), (245, 282), (282, 318), (318, 355)], 50000 51049 400, hDHiCur, hMidBA, hUpBBb, hNextLe
    by_cases hMidBC : 74 * n ≤ cAt 3
    swap
    · have hNextLe : cAt 3 ≤ 74 * n := le_of_lt (not_le.mp hMidBC)
      have hCurTop : cAt 2 ≤ 74 * n :=
        (Nat.mul_le_mul_left 1000 (A.maxCorankAtLength_mono (dyadicLengthSeq_mono _ _ 2))).trans hNextLe
      by_cases hSubBCc : 71 * n ≤ cAt 2
      · apply_strip_word hSC hSync hLargeN 2 7 62 71 74 74 217 75 310 [(217, 240), (240, 263), (263, 286), (286, 310)], 50000 50709 200, hDHiCur, hSubBCc, hCurTop, hNextLe
      have hUpBCc : cAt 2 ≤ 71 * n := le_of_lt (not_le.mp hSubBCc)
      by_cases hSubBCb : 69 * n ≤ cAt 2
      · apply_strip_word hSC hSync hLargeN 2 7 62 69 71 74 217 110 310 [(217, 240), (240, 263), (263, 286), (286, 310)], 50000 50689 200, hDHiCur, hSubBCb, hUpBCc, hNextLe
      have hUpBCb : cAt 2 ≤ 69 * n := le_of_lt (not_le.mp hSubBCb)
      apply_strip_word hSC hSync hLargeN 2 7 62 67 69 74 213 110 355 [(213, 248), (248, 284), (284, 319), (319, 355)], 50000 51172 200, hDHiCur, hMidBB, hUpBCb, hNextLe
    by_cases hMidBD : 83 * n ≤ cAt 4
    swap
    · have hNextLe : cAt 4 ≤ 83 * n := le_of_lt (not_le.mp hMidBD)
      have hCurTop : cAt 3 ≤ 83 * n :=
        (Nat.mul_le_mul_left 1000 (A.maxCorankAtLength_mono (dyadicLengthSeq_mono _ _ 3))).trans hNextLe
      by_cases hSubBDc : 80 * n ≤ cAt 3
      · apply_strip_word hSC hSync hLargeN 3 15 62 80 83 83 225 110 310 [(225, 246), (246, 267), (267, 288), (288, 310)], 50000 50399 100, hDHiCur, hSubBDc, hCurTop, hNextLe
      have hUpBDc : cAt 3 ≤ 80 * n := le_of_lt (not_le.mp hSubBDc)
      by_cases hSubBDb : 77 * n ≤ cAt 3
      · apply_strip_word hSC hSync hLargeN 3 15 62 77 80 83 225 75 310 [(225, 246), (246, 267), (267, 288), (288, 310)], 50000 50769 100, hDHiCur, hSubBDb, hUpBDc, hNextLe
      have hUpBDb : cAt 3 ≤ 77 * n := le_of_lt (not_le.mp hSubBDb)
      apply_strip_word hSC hSync hLargeN 3 15 62 74 77 83 221 110 310 [(221, 243), (243, 265), (265, 287), (287, 310)], 50000 50739 200, hDHiCur, hMidBC, hUpBDb, hNextLe
    apply_nostrip_word hSC hSync hLargeN 4 31 62 83 228 130 340 [(228, 250), (250, 272), (272, 295), (295, 317), (317, 340)], hDHiCur, hMidBD
  have hBelowBandB : cAt 0 ≤ 56 * n := le_of_lt (not_le.mp hBandB)
  by_cases hBandA : 50 * n ≤ cAt 0
  · have hDHiCur : cAt 0 ≤ 56 * n := hBelowBandB
    by_cases hMidAA : 57 * n ≤ cAt 1
    swap
    · have hNextLe : cAt 1 ≤ 57 * n := le_of_lt (not_le.mp hMidAA)
      have hCurTop : cAt 0 ≤ 57 * n :=
        (Nat.mul_le_mul_left 1000 (A.maxCorankAtLength_mono (dyadicLengthSeq_mono _ _ 0))).trans hNextLe
      by_cases hSubAAc : 54 * n ≤ cAt 0
      · apply_strip_word hSC hSync hLargeN 0 1 56 54 57 57 205 45 310 [(205, 231), (231, 257), (257, 283), (283, 310)], 50000 50944 400, hDHiCur, hSubAAc, hCurTop, hNextLe
      have hUpAAc : cAt 0 ≤ 54 * n := le_of_lt (not_le.mp hSubAAc)
      by_cases hSubAAb : 52 * n ≤ cAt 0
      · apply_strip_word hSC hSync hLargeN 0 1 56 52 54 57 201 75 355 [(201, 239), (239, 278), (278, 316), (316, 355)], 50000 50909 400, hDHiCur, hSubAAb, hUpAAc, hNextLe
      have hUpAAb : cAt 0 ≤ 52 * n := le_of_lt (not_le.mp hSubAAb)
      apply_strip_word hSC hSync hLargeN 0 1 56 50 52 57 197 110 355 [(197, 236), (236, 276), (276, 315), (315, 355)], 50000 50874 400, hDHiCur, hBandA, hUpAAb, hNextLe
    by_cases hMidAB : 67 * n ≤ cAt 2
    swap
    · have hNextLe : cAt 2 ≤ 67 * n := le_of_lt (not_le.mp hMidAB)
      have hCurTop : cAt 1 ≤ 67 * n :=
        (Nat.mul_le_mul_left 1000 (A.maxCorankAtLength_mono (dyadicLengthSeq_mono _ _ 1))).trans hNextLe
      by_cases hSubABc : 63 * n ≤ cAt 1
      · apply_strip_word hSC hSync hLargeN 1 3 56 63 67 67 213 45 310 [(213, 237), (237, 261), (261, 285), (285, 310)], 50000 51102 200, hDHiCur, hSubABc, hCurTop, hNextLe
      have hUpABc : cAt 1 ≤ 63 * n := le_of_lt (not_le.mp hSubABc)
      by_cases hSubABb : 60 * n ≤ cAt 1
      · apply_strip_word hSC hSync hLargeN 1 3 56 60 63 67 205 75 355 [(205, 242), (242, 280), (280, 317), (317, 355)], 50000 51049 200, hDHiCur, hSubABb, hUpABc, hNextLe
      have hUpABb : cAt 1 ≤ 60 * n := le_of_lt (not_le.mp hSubABb)
      apply_strip_word hSC hSync hLargeN 1 3 56 57 60 67 201 110 355 [(201, 239), (239, 278), (278, 316), (316, 355)], 50000 50569 400, hDHiCur, hMidAA, hUpABb, hNextLe
    apply_nostrip_word hSC hSync hLargeN 2 7 56 67 212 95 380 [(212, 245), (245, 279), (279, 312), (312, 346), (346, 380)], hDHiCur, hMidAB
  have hBelowBandA : cAt 0 ≤ 50 * n := le_of_lt (not_le.mp hBandA)
  by_cases hLowE : 44 * n ≤ cAt 0
  · apply_nostrip_word hSC hSync hLargeN 0 1 50 44 188 95 380 [(188, 226), (226, 264), (264, 303), (303, 341), (341, 380)], hBelowBandA, hLowE
  have hBelowLowE : cAt 0 ≤ 44 * n := le_of_lt (not_le.mp hLowE)
  by_cases hLowD : 35 * n ≤ cAt 0
  · apply_nostrip_word hSC hSync hLargeN 0 1 44 35 176 65 380 [(176, 216), (216, 257), (257, 298), (298, 339), (339, 380)], hBelowLowE, hLowD
  have hBelowLowD : cAt 0 ≤ 35 * n := le_of_lt (not_le.mp hLowD)
  by_cases hLowC : 24 * n ≤ cAt 0
  · apply_nostrip_word hSC hSync hLargeN 0 1 35 24 158 65 410 [(158, 208), (208, 258), (258, 309), (309, 359), (359, 410)], hBelowLowD, hLowC
  have hBelowLowC : cAt 0 ≤ 24 * n := le_of_lt (not_le.mp hLowC)
  by_cases hLowB : 12 * n ≤ cAt 0
  · apply_nostrip_word hSC hSync hLargeN 0 1 24 12 132 65 410 [(132, 187), (187, 243), (243, 298), (298, 354), (354, 410)], hBelowLowC, hLowB
  have hBelowLowB : cAt 0 ≤ 12 * n := le_of_lt (not_le.mp hLowB)
  have hZeroLe : 0 * n ≤ cAt 0 := by simp
  apply_nostrip_word hSC hSync hLargeN 0 1 12 0 104 65 410 [(104, 165), (165, 226), (226, 287), (287, 348), (348, 410)], hBelowLowB, hZeroLe

/-- **Unconditional All-`n` Small-Remainder Bound (Strongly Connected Case)**:
every strongly connected synchronizing DFA on `n ≥ 1` states satisfies
`resetThreshold ≤ (41 / 250) n^3 + 41 n^2`. -/
theorem Automaton.stronglyConnected_resetThreshold_le_fortyOne_twoFifty {Q α : Type*}
    [Fintype Q] [DecidableEq Q] [Nonempty Q]
    (A : Automaton Q α) (hSC : A.IsStronglyConnected) (hSync : A.IsSynchronizing) :
    (A.resetThreshold : ℚ) ≤
      (41 / 250 : ℚ) * (Fintype.card Q : ℚ) ^ 3 + 41 * (Fintype.card Q : ℚ) ^ 2 := by
  set n := Fintype.card Q
  by_cases hSmallN : n ≤ 15375
  · have hPFNat : 6 * A.resetThreshold ≤ n ^ 3 - n := A.six_mul_resetThreshold_le_cube_sub hSync
    have hPFLeCube : 6 * A.resetThreshold ≤ n ^ 3 := by omega
    have hPFCast : 6 * (A.resetThreshold : ℚ) ≤ (n : ℚ) ^ 3 := by exact_mod_cast hPFLeCube
    have hNLe : (n : ℚ) ≤ 15375 := by exact_mod_cast hSmallN
    have hNSqNonneg : (0 : ℚ) ≤ (n : ℚ) ^ 2 := sq_nonneg (n : ℚ)
    have hSlack : (1 / 375 : ℚ) * (n : ℚ) ^ 3 ≤ 41 * (n : ℚ) ^ 2 := by
      have hMul := mul_le_mul_of_nonneg_right hNLe hNSqNonneg
      linarith [show (n : ℚ) * (n : ℚ) ^ 2 = (n : ℚ) ^ 3 by ring]
    linarith
  · have hLargeN : 15376 ≤ n := by omega
    let cAt : ℕ → ℕ := fun k =>
      1000 * A.maxCorankAtLength (dyadicLengthSeq (n - 1) (n - 1) k)
    have hDTop : cAt 0 ≤ 1000 * n := by
      dsimp [cAt, dyadicLengthSeq]
      exact Nat.mul_le_mul_left 1000 (le_of_lt (A.maxCorankAtLength_lt_card (n - 1)))
    by_cases hHighBase : 112 * n ≤ cAt 0
    · apply_nostrip_word hSC hSync hLargeN 0 1 1000 112 256 1 256 [], hDTop, hHighBase
    have hBelowHigh : cAt 0 ≤ 112 * n := le_of_lt (not_le.mp hHighBase)
    by_cases hBandI : 101 * n ≤ cAt 0
    · have hDHiCur : cAt 0 ≤ 112 * n := hBelowHigh
      by_cases hMidIA : 115 * n ≤ cAt 1
      swap
      · have hNextLe : cAt 1 ≤ 115 * n := le_of_lt (not_le.mp hMidIA)
        have hCurTop : cAt 0 ≤ 115 * n :=
          (Nat.mul_le_mul_left 1000 (A.maxCorankAtLength_mono (dyadicLengthSeq_mono _ _ 0))).trans hNextLe
        by_cases hSubIAb : 108 * n ≤ cAt 0
        · apply_strip_word hSC hSync hLargeN 0 1 112 108 115 115 253 1 253 [], 50000 51889 200, hDHiCur, hSubIAb, hCurTop, hNextLe
        have hUpIAb : cAt 0 ≤ 108 * n := le_of_lt (not_le.mp hSubIAb)
        apply_strip_word hSC hSync hLargeN 0 1 112 101 108 115 245 1 245 [], 50000 51009 200, hDHiCur, hBandI, hUpIAb, hNextLe
      have hHighEnd : 112 * n ≤ cAt 1 := (Nat.mul_le_mul_right n (by decide : 112 ≤ 115)).trans hMidIA
      apply_nostrip_word hSC hSync hLargeN 1 3 1000 112 256 1 256 [], hDTop, hHighEnd
    have hBelowBandI : cAt 0 ≤ 101 * n := le_of_lt (not_le.mp hBandI)
    by_cases hBandH : 90 * n ≤ cAt 0
    · have hDHiCur : cAt 0 ≤ 101 * n := hBelowBandI
      by_cases hMidHA : 105 * n ≤ cAt 1
      swap
      · have hNextLe : cAt 1 ≤ 105 * n := le_of_lt (not_le.mp hMidHA)
        have hCurTop : cAt 0 ≤ 105 * n :=
          (Nat.mul_le_mul_left 1000 (A.maxCorankAtLength_mono (dyadicLengthSeq_mono _ _ 0))).trans hNextLe
        by_cases hSubHAb : 97 * n ≤ cAt 0
        · apply_strip_word hSC hSync hLargeN 0 1 101 97 105 105 245 1 245 [], 50000 51697 200, hDHiCur, hSubHAb, hCurTop, hNextLe
        have hUpHAb : cAt 0 ≤ 97 * n := le_of_lt (not_le.mp hSubHAb)
        apply_strip_word hSC hSync hLargeN 0 1 101 90 97 105 237 1 237 [], 50000 51574 400, hDHiCur, hBandH, hUpHAb, hNextLe
      by_cases hMidHB : 115 * n ≤ cAt 2
      swap
      · have hNextLe : cAt 2 ≤ 115 * n := le_of_lt (not_le.mp hMidHB)
        have hCurTop : cAt 1 ≤ 115 * n :=
          (Nat.mul_le_mul_left 1000 (A.maxCorankAtLength_mono (dyadicLengthSeq_mono _ _ 1))).trans hNextLe
        by_cases hSubHBb : 110 * n ≤ cAt 1
        · apply_strip_word hSC hSync hLargeN 1 3 101 110 115 115 253 1 253 [], 50000 51924 100, hDHiCur, hSubHBb, hCurTop, hNextLe
        have hUpHBb : cAt 1 ≤ 110 * n := le_of_lt (not_le.mp hSubHBb)
        apply_strip_word hSC hSync hLargeN 1 3 101 105 110 115 249 1 249 [], 50000 51049 100, hDHiCur, hMidHA, hUpHBb, hNextLe
      have hHighEnd : 112 * n ≤ cAt 2 := (Nat.mul_le_mul_right n (by decide : 112 ≤ 115)).trans hMidHB
      apply_nostrip_word hSC hSync hLargeN 2 7 1000 112 256 1 256 [], hDTop, hHighEnd
    have hBelowBandH : cAt 0 ≤ 90 * n := le_of_lt (not_le.mp hBandH)
    by_cases hBandG : 80 * n ≤ cAt 0
    · have hDHiCur : cAt 0 ≤ 90 * n := hBelowBandH
      by_cases hMidGA : 90 * n ≤ cAt 1
      swap
      · have hNextLe : cAt 1 ≤ 90 * n := le_of_lt (not_le.mp hMidGA)
        have hCurTop : cAt 0 ≤ 90 * n :=
          (Nat.mul_le_mul_left 1000 (A.maxCorankAtLength_mono (dyadicLengthSeq_mono _ _ 0))).trans hNextLe
        by_cases hSubGAb : 85 * n ≤ cAt 0
        · apply_strip_word hSC hSync hLargeN 0 1 90 85 90 90 233 1 233 [], 50000 51487 200, hDHiCur, hSubGAb, hCurTop, hNextLe
        have hUpGAb : cAt 0 ≤ 85 * n := le_of_lt (not_le.mp hSubGAb)
        apply_strip_word hSC hSync hLargeN 0 1 90 80 85 90 229 1 229 [], 50000 51399 400, hDHiCur, hBandG, hUpGAb, hNextLe
      by_cases hMidGB : 105 * n ≤ cAt 2
      swap
      · have hNextLe : cAt 2 ≤ 105 * n := le_of_lt (not_le.mp hMidGB)
        have hCurTop : cAt 1 ≤ 105 * n :=
          (Nat.mul_le_mul_left 1000 (A.maxCorankAtLength_mono (dyadicLengthSeq_mono _ _ 1))).trans hNextLe
        by_cases hSubGBb : 97 * n ≤ cAt 1
        · apply_strip_word hSC hSync hLargeN 1 3 90 97 105 105 245 1 245 [], 50000 50969 100, hDHiCur, hSubGBb, hCurTop, hNextLe
        have hUpGBb : cAt 1 ≤ 97 * n := le_of_lt (not_le.mp hSubGBb)
        apply_strip_word hSC hSync hLargeN 1 3 90 90 97 105 237 1 237 [], 50000 51574 400, hDHiCur, hMidGA, hUpGBb, hNextLe
      by_cases hMidGC : 115 * n ≤ cAt 3
      swap
      · have hNextLe : cAt 3 ≤ 115 * n := le_of_lt (not_le.mp hMidGC)
        have hCurTop : cAt 2 ≤ 115 * n :=
          (Nat.mul_le_mul_left 1000 (A.maxCorankAtLength_mono (dyadicLengthSeq_mono _ _ 2))).trans hNextLe
        by_cases hSubGCb : 110 * n ≤ cAt 2
        · apply_strip_word hSC hSync hLargeN 2 7 90 110 115 115 253 1 253 [], 50000 51099 100, hDHiCur, hSubGCb, hCurTop, hNextLe
        have hUpGCb : cAt 2 ≤ 110 * n := le_of_lt (not_le.mp hSubGCb)
        apply_strip_word hSC hSync hLargeN 2 7 90 105 110 115 249 1 249 [], 50000 50524 100, hDHiCur, hMidGB, hUpGCb, hNextLe
      have hHighEnd : 112 * n ≤ cAt 3 := (Nat.mul_le_mul_right n (by decide : 112 ≤ 115)).trans hMidGC
      apply_nostrip_word hSC hSync hLargeN 3 15 1000 112 256 1 256 [], hDTop, hHighEnd
    have hBelowBandG : cAt 0 ≤ 80 * n := le_of_lt (not_le.mp hBandG)
    by_cases hBandF : 71 * n ≤ cAt 0
    · have hDHiCur : cAt 0 ≤ 80 * n := hBelowBandG
      by_cases hMidFA : 77 * n ≤ cAt 1
      swap
      · have hNextLe : cAt 1 ≤ 77 * n := le_of_lt (not_le.mp hMidFA)
        have hCurTop : cAt 0 ≤ 77 * n :=
          (Nat.mul_le_mul_left 1000 (A.maxCorankAtLength_mono (dyadicLengthSeq_mono _ _ 0))).trans hNextLe
        by_cases hSubFAb : 74 * n ≤ cAt 0
        · apply_strip_word hSC hSync hLargeN 0 1 80 74 77 77 225 1 225 [], 50000 51294 200, hDHiCur, hSubFAb, hCurTop, hNextLe
        have hUpFAb : cAt 0 ≤ 74 * n := le_of_lt (not_le.mp hSubFAb)
        apply_strip_word hSC hSync hLargeN 0 1 80 71 74 77 221 1 221 [], 50000 51951 400, hDHiCur, hBandF, hUpFAb, hNextLe
      by_cases hMidFB : 85 * n ≤ cAt 2
      swap
      · have hNextLe : cAt 2 ≤ 85 * n := le_of_lt (not_le.mp hMidFB)
        have hCurTop : cAt 1 ≤ 85 * n :=
          (Nat.mul_le_mul_left 1000 (A.maxCorankAtLength_mono (dyadicLengthSeq_mono _ _ 1))).trans hNextLe
        by_cases hSubFBb : 81 * n ≤ cAt 1
        · apply_strip_word hSC hSync hLargeN 1 3 80 81 85 85 229 1 229 [], 50000 51417 200, hDHiCur, hSubFBb, hCurTop, hNextLe
        have hUpFBb : cAt 1 ≤ 81 * n := le_of_lt (not_le.mp hSubFBb)
        apply_strip_word hSC hSync hLargeN 1 3 80 77 81 85 225 1 225 [], 50000 51347 400, hDHiCur, hMidFA, hUpFBb, hNextLe
      by_cases hMidFC : 95 * n ≤ cAt 3
      swap
      · have hNextLe : cAt 3 ≤ 95 * n := le_of_lt (not_le.mp hMidFC)
        have hCurTop : cAt 2 ≤ 95 * n :=
          (Nat.mul_le_mul_left 1000 (A.maxCorankAtLength_mono (dyadicLengthSeq_mono _ _ 2))).trans hNextLe
        by_cases hSubFCb : 90 * n ≤ cAt 2
        · apply_strip_word hSC hSync hLargeN 2 7 80 90 95 95 237 1 237 [], 50000 50899 100, hDHiCur, hSubFCb, hCurTop, hNextLe
        have hUpFCb : cAt 2 ≤ 90 * n := le_of_lt (not_le.mp hSubFCb)
        apply_strip_word hSC hSync hLargeN 2 7 80 85 90 95 233 1 233 [], 50000 51487 200, hDHiCur, hMidFB, hUpFCb, hNextLe
      by_cases hMidFD : 107 * n ≤ cAt 4
      swap
      · have hNextLe : cAt 4 ≤ 107 * n := le_of_lt (not_le.mp hMidFD)
        have hCurTop : cAt 3 ≤ 107 * n :=
          (Nat.mul_le_mul_left 1000 (A.maxCorankAtLength_mono (dyadicLengthSeq_mono _ _ 3))).trans hNextLe
        by_cases hSubFDb : 101 * n ≤ cAt 3
        · apply_strip_word hSC hSync hLargeN 3 15 80 101 107 107 245 1 245 [], 50000 50504 100, hDHiCur, hSubFDb, hCurTop, hNextLe
        have hUpFDb : cAt 3 ≤ 101 * n := le_of_lt (not_le.mp hSubFDb)
        apply_strip_word hSC hSync hLargeN 3 15 80 95 101 107 241 1 241 [], 50000 50949 200, hDHiCur, hMidFC, hUpFDb, hNextLe
      by_cases hMidFE : 115 * n ≤ cAt 5
      swap
      · have hNextLe : cAt 5 ≤ 115 * n := le_of_lt (not_le.mp hMidFE)
        have hCurTop : cAt 4 ≤ 115 * n :=
          (Nat.mul_le_mul_left 1000 (A.maxCorankAtLength_mono (dyadicLengthSeq_mono _ _ 4))).trans hNextLe
        by_cases hSubFEb : 111 * n ≤ cAt 4
        · apply_strip_word hSC hSync hLargeN 4 31 80 111 115 115 253 1 253 [], 50000 50554 50, hDHiCur, hSubFEb, hCurTop, hNextLe
        have hUpFEb : cAt 4 ≤ 111 * n := le_of_lt (not_le.mp hSubFEb)
        apply_strip_word hSC hSync hLargeN 4 31 80 107 111 115 253 1 253 [], 50000 50534 50, hDHiCur, hMidFD, hUpFEb, hNextLe
      have hHighEnd : 112 * n ≤ cAt 5 := (Nat.mul_le_mul_right n (by decide : 112 ≤ 115)).trans hMidFE
      apply_nostrip_word hSC hSync hLargeN 5 63 1000 112 256 1 256 [], hDTop, hHighEnd
    have hBelowBandF : cAt 0 ≤ 71 * n := le_of_lt (not_le.mp hBandF)
    by_cases hBandE : 68 * n ≤ cAt 0
    · have hDHiCur : cAt 0 ≤ 71 * n := hBelowBandF
      by_cases hMidEA : 74 * n ≤ cAt 1
      swap
      · have hNextLe : cAt 1 ≤ 74 * n := le_of_lt (not_le.mp hMidEA)
        have hCurTop : cAt 0 ≤ 74 * n :=
          (Nat.mul_le_mul_left 1000 (A.maxCorankAtLength_mono (dyadicLengthSeq_mono _ _ 0))).trans hNextLe
        by_cases hSubEAd : 72 * n ≤ cAt 0
        · apply_strip_word hSC hSync hLargeN 0 1 71 72 74 74 221 1 221 [], 50000 51979 200, hDHiCur, hSubEAd, hCurTop, hNextLe
        have hUpEAd : cAt 0 ≤ 72 * n := le_of_lt (not_le.mp hSubEAd)
        by_cases hSubEAc : 71 * n ≤ cAt 0
        · apply_strip_word hSC hSync hLargeN 0 1 71 71 72 74 221 1 221 [], 50000 51242 200, hDHiCur, hSubEAc, hUpEAd, hNextLe
        have hUpEAc : cAt 0 ≤ 71 * n := le_of_lt (not_le.mp hSubEAc)
        by_cases hSubEAb : 69 * n ≤ cAt 0
        · apply_strip_word hSC hSync hLargeN 0 1 71 69 71 74 221 1 221 [], 50000 51207 400, hDHiCur, hSubEAb, hUpEAc, hNextLe
        have hUpEAb : cAt 0 ≤ 69 * n := le_of_lt (not_le.mp hSubEAb)
        apply_strip_word hSC hSync hLargeN 0 1 71 68 69 74 217 110 310 [(217, 240), (240, 263), (263, 286), (286, 310)], 50000 51869 400, hDHiCur, hBandE, hUpEAb, hNextLe
      by_cases hMidEB : 82 * n ≤ cAt 2
      swap
      · have hNextLe : cAt 2 ≤ 82 * n := le_of_lt (not_le.mp hMidEB)
        have hCurTop : cAt 1 ≤ 82 * n :=
          (Nat.mul_le_mul_left 1000 (A.maxCorankAtLength_mono (dyadicLengthSeq_mono _ _ 1))).trans hNextLe
        by_cases hSubEBd : 80 * n ≤ cAt 1
        · apply_strip_word hSC hSync hLargeN 1 3 71 80 82 82 229 1 229 [], 50000 51399 200, hDHiCur, hSubEBd, hCurTop, hNextLe
        have hUpEBd : cAt 1 ≤ 80 * n := le_of_lt (not_le.mp hSubEBd)
        by_cases hSubEBc : 78 * n ≤ cAt 1
        · apply_strip_word hSC hSync hLargeN 1 3 71 78 80 82 229 1 229 [], 50000 51364 200, hDHiCur, hSubEBc, hUpEBd, hNextLe
        have hUpEBc : cAt 1 ≤ 78 * n := le_of_lt (not_le.mp hSubEBc)
        by_cases hSubEBb : 76 * n ≤ cAt 1
        · apply_strip_word hSC hSync hLargeN 1 3 71 76 78 82 225 1 225 [], 50000 51329 200, hDHiCur, hSubEBb, hUpEBc, hNextLe
        have hUpEBb : cAt 1 ≤ 76 * n := le_of_lt (not_le.mp hSubEBb)
        apply_strip_word hSC hSync hLargeN 1 3 71 74 76 82 225 1 225 [], 50000 51294 400, hDHiCur, hMidEA, hUpEBb, hNextLe
      by_cases hMidEC : 92 * n ≤ cAt 3
      swap
      · have hNextLe : cAt 3 ≤ 92 * n := le_of_lt (not_le.mp hMidEC)
        have hCurTop : cAt 2 ≤ 92 * n :=
          (Nat.mul_le_mul_left 1000 (A.maxCorankAtLength_mono (dyadicLengthSeq_mono _ _ 2))).trans hNextLe
        by_cases hSubECd : 89 * n ≤ cAt 2
        · apply_strip_word hSC hSync hLargeN 2 7 71 89 92 92 237 1 237 [], 50000 50889 100, hDHiCur, hSubECd, hCurTop, hNextLe
        have hUpECd : cAt 2 ≤ 89 * n := le_of_lt (not_le.mp hSubECd)
        by_cases hSubECc : 87 * n ≤ cAt 2
        · apply_strip_word hSC hSync hLargeN 2 7 71 87 89 92 233 75 310 [(233, 252), (252, 271), (271, 290), (290, 310)], 50000 50869 100, hDHiCur, hSubECc, hUpECd, hNextLe
        have hUpECc : cAt 2 ≤ 87 * n := le_of_lt (not_le.mp hSubECc)
        by_cases hSubECb : 84 * n ≤ cAt 2
        · apply_strip_word hSC hSync hLargeN 2 7 71 84 87 92 233 75 310 [(233, 252), (252, 271), (271, 290), (290, 310)], 50000 50839 200, hDHiCur, hSubECb, hUpECc, hNextLe
        have hUpECb : cAt 2 ≤ 84 * n := le_of_lt (not_le.mp hSubECb)
        apply_strip_word hSC hSync hLargeN 2 7 71 82 84 92 229 75 310 [(229, 249), (249, 269), (269, 289), (289, 310)], 50000 51434 200, hDHiCur, hMidEB, hUpECb, hNextLe
      by_cases hMidED : 105 * n ≤ cAt 4
      swap
      · have hNextLe : cAt 4 ≤ 105 * n := le_of_lt (not_le.mp hMidED)
        have hCurTop : cAt 3 ≤ 105 * n :=
          (Nat.mul_le_mul_left 1000 (A.maxCorankAtLength_mono (dyadicLengthSeq_mono _ _ 3))).trans hNextLe
        by_cases hSubEDd : 101 * n ≤ cAt 3
        · apply_strip_word hSC hSync hLargeN 3 15 71 101 105 105 245 110 310 [(245, 261), (261, 277), (277, 293), (293, 310)], 50000 50504 50, hDHiCur, hSubEDd, hCurTop, hNextLe
        have hUpEDd : cAt 3 ≤ 101 * n := le_of_lt (not_le.mp hSubEDd)
        by_cases hSubEDc : 98 * n ≤ cAt 3
        · apply_strip_word hSC hSync hLargeN 3 15 71 98 101 105 241 110 310 [(241, 258), (258, 275), (275, 292), (292, 310)], 50000 50489 100, hDHiCur, hSubEDc, hUpEDd, hNextLe
        have hUpEDc : cAt 3 ≤ 98 * n := le_of_lt (not_le.mp hSubEDc)
        by_cases hSubEDb : 95 * n ≤ cAt 3
        · apply_strip_word hSC hSync hLargeN 3 15 71 95 98 105 241 110 310 [(241, 258), (258, 275), (275, 292), (292, 310)], 50000 50474 100, hDHiCur, hSubEDb, hUpEDc, hNextLe
        have hUpEDb : cAt 3 ≤ 95 * n := le_of_lt (not_le.mp hSubEDb)
        apply_strip_word hSC hSync hLargeN 3 15 71 92 95 105 237 75 310 [(237, 255), (255, 273), (273, 291), (291, 310)], 50000 50919 200, hDHiCur, hMidEC, hUpEDb, hNextLe
      apply_nostrip_word hSC hSync hLargeN 4 31 71 105 249 130 340 [(249, 267), (267, 285), (285, 303), (303, 321), (321, 340)], hDHiCur, hMidED
    have hBelowBandE : cAt 0 ≤ 68 * n := le_of_lt (not_le.mp hBandE)
    exact A.resetThreshold_le_fortyOne_twoFifty_belowSixtyEight hSC hSync hLargeN hBelowBandE

/-- **Main Unconditional All-`n` Explicit Small-Remainder Cubic Reset-Threshold Theorem**:
for EVERY synchronizing deterministic finite automaton `A` on `n ≥ 1` states over an arbitrary
alphabet (with NO strong connectivity assumption),
`resetThreshold(A) ≤ (41 / 250) n^3 + 42 n^2` (`= 0.164 n^3 + 42 n^2`). -/
theorem Automaton.resetThreshold_le_fortyOne_twoFifty {Q α : Type*}
    [Fintype Q] [DecidableEq Q] [Nonempty Q]
    (A : Automaton Q α) (hSync : A.IsSynchronizing) :
    (A.resetThreshold : ℚ) ≤
      (41 / 250 : ℚ) * (Fintype.card Q : ℚ) ^ 3 + 42 * (Fintype.card Q : ℚ) ^ 2 := by
  have : Nonempty A.SinkState := by
    rcases A.sinkFinset_nonempty_of_isSynchronizing hSync with ⟨q, hq⟩
    exact ⟨⟨q, hq⟩⟩
  have hAbsorbNat := A.resetThreshold_le_sq_add_sinkAutomaton hSync
  have hSinkSC := A.sinkAutomaton_isStronglyConnected
  have hSinkSync := A.sinkAutomaton_isSynchronizing hSync
  have hSinkBound :=
    A.sinkAutomaton.stronglyConnected_resetThreshold_le_fortyOne_twoFifty hSinkSC hSinkSync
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
  have hCubicMono : (41 / 250 : ℚ) * (m : ℚ) ^ 3 ≤ (41 / 250 : ℚ) * (n : ℚ) ^ 3 :=
    mul_le_mul_of_nonneg_left hMCubeLe (by norm_num)
  have hQuadMono : 41 * (m : ℚ) ^ 2 ≤ 41 * (n : ℚ) ^ 2 :=
    mul_le_mul_of_nonneg_left hMSqLe (by norm_num)
  linarith

/-! ### Explicit quantitative dominance over prior art -/

/-- Strict dominance over Borisov's Result (2) (`(24646 / 149769) n^3 + 50 n^2`,
`hexagon:2611.00932v1`) for **every** positive state count `n ≥ 1`. -/
theorem explicit_bound_lt_borisov_for_all_pos {n : ℕ} (hn : 1 ≤ n) :
    (41 / 250 : ℚ) * (n : ℚ) ^ 3 + 42 * (n : ℚ) ^ 2 <
      (24646 / 149769 : ℚ) * (n : ℚ) ^ 3 + 50 * (n : ℚ) ^ 2 := by
  have hNPos : (1 : ℚ) ≤ (n : ℚ) := by exact_mod_cast hn
  have hCubePos : (0 : ℚ) < (n : ℚ) ^ 3 := by positivity
  have hSqPos : (0 : ℚ) < (n : ℚ) ^ 2 := by positivity
  nlinarith

/-- Strict improvement over Pin–Frankl `(n^3 - n) / 6` for all `n ≥ 15,751`. -/
theorem explicit_bound_lt_pin_frankl {n : ℕ} (hn : 15751 ≤ n) :
    (41 / 250 : ℚ) * (n : ℚ) ^ 3 + 42 * (n : ℚ) ^ 2 <
      ((n : ℚ) ^ 3 - (n : ℚ)) / 6 := by
  have hN : (15751 : ℚ) ≤ (n : ℚ) := by exact_mod_cast hn
  have hDiff :
      ((n : ℚ) ^ 3 - (n : ℚ)) / 6 - ((41 / 250 : ℚ) * (n : ℚ) ^ 3 + 42 * (n : ℚ) ^ 2) =
        ((n : ℚ) / 375) * ((n : ℚ) * ((n : ℚ) - 15750) - 125 / 2) := by ring
  have hInner : (0 : ℚ) < (n : ℚ) * ((n : ℚ) - 15750) - 125 / 2 := by nlinarith
  have hFactor : (0 : ℚ) < (n : ℚ) / 375 := by positivity
  have hProd := mul_pos hFactor hInner
  linarith

/-- Strict improvement over Shitov's leading cubic term `(8257 / 49923) n^3` (`arXiv:1901.06542`)
for all `n ≥ 30,114` (nearly halving Borisov's crossover `59,908`). -/
theorem explicit_bound_lt_shitov_leading {n : ℕ} (hn : 30114 ≤ n) :
    (41 / 250 : ℚ) * (n : ℚ) ^ 3 + 42 * (n : ℚ) ^ 2 <
      (8257 / 49923 : ℚ) * (n : ℚ) ^ 3 := by
  have hN : (30114 : ℚ) ≤ (n : ℚ) := by exact_mod_cast hn
  have hSqPos : (0 : ℚ) < (n : ℚ) ^ 2 := by positivity
  have hLinear : (0 : ℚ) < (8257 / 49923 - 41 / 250 : ℚ) * (n : ℚ) - 42 := by linarith
  have hProd := mul_pos hLinear hSqPos
  linarith [show ((8257 / 49923 - 41 / 250 : ℚ) * (n : ℚ) - 42) * (n : ℚ) ^ 2 =
    (8257 / 49923 : ℚ) * (n : ℚ) ^ 3 -
      ((41 / 250 : ℚ) * (n : ℚ) ^ 3 + 42 * (n : ℚ) ^ 2) by ring]

/-- Strict improvement over Hong's leading cubic term `(8242 / 49923) n^3` (`hexagon:2611.00172v1`)
for all `n ≥ 38,383` (`2.4×` below Borisov's crossover `93,606`). -/
theorem explicit_bound_lt_hong_leading {n : ℕ} (hn : 38383 ≤ n) :
    (41 / 250 : ℚ) * (n : ℚ) ^ 3 + 42 * (n : ℚ) ^ 2 <
      (8242 / 49923 : ℚ) * (n : ℚ) ^ 3 := by
  have hN : (38383 : ℚ) ≤ (n : ℚ) := by exact_mod_cast hn
  have hSqPos : (0 : ℚ) < (n : ℚ) ^ 2 := by positivity
  have hLinear : (0 : ℚ) < (8242 / 49923 - 41 / 250 : ℚ) * (n : ℚ) - 42 := by linarith
  have hProd := mul_pos hLinear hSqPos
  linarith [show ((8242 / 49923 - 41 / 250 : ℚ) * (n : ℚ) - 42) * (n : ℚ) ^ 2 =
    (8242 / 49923 : ℚ) * (n : ℚ) ^ 3 -
      ((41 / 250 : ℚ) * (n : ℚ) ^ 3 + 42 * (n : ℚ) ^ 2) by ring]

end CernyCubicResetBound
