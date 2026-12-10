module

public import Mathlib.Data.Rat.Cast.Order
public import CernyCubicResetBound.PinFranklAndAvoiding
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Merge Graphs, Degree Transport, Dyadic AP Plateau Prefix Bound, and Singularity-Free Block Cap

This module develops the merge-graph and block-transport machinery for strongly connected
synchronizing DFAs:
1. Pigeonhole calm-step selection for bounded nondecreasing sequences.
2. Length-`t` merge graphs `mergeNeighbors`, independent sets of size `n - r` below `corankGap r`,
   strict edge growth `2 * t ≤ ∑ x, mergeDeg t x`, and bipartite degree bounds.
3. Hong's degree transport `maxMergeDeg t ≤ D(n - 1) + minMergeDeg (t + n - 1)`
   (`hexagon:2611.00172v1`, `hexagon:2611.00506v1`), the unconditional telescoping AP plateau
   inequality, and Borisov's multi-bin dyadic prefix bound (`hexagon:2611.00932v1`) collapsing
   `λ(⌊n / 2⌋)` to `((3 * numBins) / (16 * Q) + 2^{-(numBins + 4)}) n^3 + O(n^2)` whenever
   `Q * D(n - 1) ≤ n`.
4. Borisov's complement degree bound `mergeDeg q z ≤ C + blockCoverDeg v q z`, whole-block
   cover/join transport, and singularity-free block compression cap (`hexagon:2611.00932v1`,
   `doi:10.5281/zenodo.24463928`) eliminating the `1 / (1 - 2 c)` blow-up at half-rank.
-/

@[expose] public section

namespace CernyCubicResetBound

open scoped BigOperators

/-! ### Bounded monotone calm-step pigeonhole lemma -/

lemma mono_le_of_step {seq : ℕ → ℕ} (hStep : ∀ k : ℕ, seq k ≤ seq (k + 1)) :
    ∀ {low high : ℕ}, low ≤ high → seq low ≤ seq high := by
  intro low high hLe
  induction high with
  | zero =>
      have hZ : low = 0 := Nat.eq_zero_of_le_zero hLe
      subst hZ
      exact le_rfl
  | succ prev ih =>
      rcases eq_or_lt_of_le hLe with rfl | hLt
      · exact le_rfl
      · exact (ih (Nat.le_of_lt_succ hLt)).trans (hStep prev)

/-- Pigeonhole calm-step lemma: any nondecreasing sequence `seq : ℕ → ℕ` bounded above by `cap`
admits a step among `steps ≥ 1` consecutive strides of size `stride` starting at `start` where
`seq` increases by at most `cap / steps`. -/
lemma exists_calm_step {seq : ℕ → ℕ} {cap steps : ℕ}
    (hMono : ∀ k : ℕ, seq k ≤ seq (k + 1))
    (hBound : ∀ k : ℕ, seq k ≤ cap)
    (hStepsPos : 1 ≤ steps) (start stride : ℕ) :
    ∃ idx < steps,
      seq (start + (idx + 1) * stride) - seq (start + idx * stride) ≤ cap / steps := by
  by_contra hNoCalm
  have hEachLarge : ∀ idx < steps,
      cap / steps + 1 ≤ seq (start + (idx + 1) * stride) - seq (start + idx * stride) := by
    intro idx hIdx
    have hNotLe : ¬ (seq (start + (idx + 1) * stride) - seq (start + idx * stride) ≤ cap / steps) :=
      fun hLe => hNoCalm ⟨idx, hIdx, hLe⟩
    omega
  have hTelescope : ∀ count ≤ steps,
      count * (cap / steps + 1) + seq start ≤ seq (start + count * stride) := by
    intro count
    induction count with
    | zero =>
        intro _
        simp
    | succ prev ih =>
        intro hSuccLe
        have hPrev := ih (by omega)
        have hStepLe := mono_le_of_step hMono
          (show start + prev * stride ≤ start + (prev + 1) * stride by
            have : prev * stride ≤ (prev + 1) * stride :=
              Nat.mul_le_mul_right stride (Nat.le_succ prev)
            omega)
        have hLarge := hEachLarge prev (by omega)
        rw [Nat.succ_mul]
        omega
  have hAtSteps := hTelescope steps le_rfl
  have hTopLe : seq (start + steps * stride) ≤ cap := hBound _
  have hGtCap : cap < steps * (cap / steps + 1) := by
    have hMod := Nat.mod_add_div cap steps
    have hModLt : cap % steps < steps := Nat.mod_lt cap (by omega)
    have hMul : steps * (cap / steps + 1) = steps * (cap / steps) + steps := by ring
    omega
  omega

/-! ### Length-bounded merge graphs and strict edge growth -/

section MergeGraphs

variable {Q α : Type*}

/-- Distinct states `leftState ≠ rightState` merged by a word of length at most `time`. -/
def Automaton.AreMergedWithin (A : Automaton Q α) (time : ℕ) (leftState rightState : Q) : Prop :=
  leftState ≠ rightState ∧
    ∃ w : List α, w.length ≤ time ∧ A.eval leftState w = A.eval rightState w

lemma Automaton.areMergedWithin_symm (A : Automaton Q α) {time : ℕ} {leftState rightState : Q}
    (hMerged : A.AreMergedWithin time leftState rightState) :
    A.AreMergedWithin time rightState leftState :=
  ⟨hMerged.1.symm, let ⟨w, hwLen, hwEq⟩ := hMerged.2; ⟨w, hwLen, hwEq.symm⟩⟩

lemma Automaton.not_areMergedWithin_self (A : Automaton Q α) (time : ℕ) (q : Q) :
    ¬ A.AreMergedWithin time q q :=
  fun h => h.1 rfl

lemma Automaton.areMergedWithin_mono (A : Automaton Q α) {lowTime highTime : ℕ}
    (hLe : lowTime ≤ highTime) {leftState rightState : Q}
    (hMerged : A.AreMergedWithin lowTime leftState rightState) :
    A.AreMergedWithin highTime leftState rightState :=
  ⟨hMerged.1, let ⟨w, hwLen, hwEq⟩ := hMerged.2; ⟨w, hwLen.trans hLe, hwEq⟩⟩

variable [Fintype Q]

/-- Neighborhood of `center` in the length-`time` merge graph `E_time`. -/
noncomputable def Automaton.mergeNeighbors (A : Automaton Q α) (time : ℕ) (center : Q) :
    Finset Q :=
  open Classical in
  Finset.univ.filter (fun other => A.AreMergedWithin time center other)

@[simp]
lemma Automaton.mem_mergeNeighbors (A : Automaton Q α) {time : ℕ} {center other : Q} :
    other ∈ A.mergeNeighbors time center ↔ A.AreMergedWithin time center other := by
  classical
  simp [Automaton.mergeNeighbors]

lemma Automaton.mem_mergeNeighbors_symm (A : Automaton Q α) {time : ℕ} {leftState rightState : Q} :
    rightState ∈ A.mergeNeighbors time leftState ↔
      leftState ∈ A.mergeNeighbors time rightState := by
  simp only [Automaton.mem_mergeNeighbors]
  exact ⟨A.areMergedWithin_symm, A.areMergedWithin_symm⟩

lemma Automaton.not_mem_mergeNeighbors_self (A : Automaton Q α) (time : ℕ) (q : Q) :
    q ∉ A.mergeNeighbors time q := by
  rw [Automaton.mem_mergeNeighbors]
  exact A.not_areMergedWithin_self time q

lemma Automaton.mergeNeighbors_mono (A : Automaton Q α) {lowTime highTime : ℕ}
    (hLe : lowTime ≤ highTime) (center : Q) :
    A.mergeNeighbors lowTime center ⊆ A.mergeNeighbors highTime center := by
  intro other hMem
  rw [Automaton.mem_mergeNeighbors] at hMem ⊢
  exact A.areMergedWithin_mono hLe hMem

/-- Degree of `center` in the length-`time` merge graph. -/
noncomputable def Automaton.mergeDeg (A : Automaton Q α) (time : ℕ) (center : Q) : ℕ :=
  (A.mergeNeighbors time center).card

lemma Automaton.mergeDeg_mono (A : Automaton Q α) {lowTime highTime : ℕ}
    (hLe : lowTime ≤ highTime) (center : Q) :
    A.mergeDeg lowTime center ≤ A.mergeDeg highTime center :=
  Finset.card_le_card (A.mergeNeighbors_mono hLe center)

lemma Automaton.mergeDeg_le_card (A : Automaton Q α) (time : ℕ) (center : Q) :
    A.mergeDeg time center ≤ Fintype.card Q := by
  simpa [Automaton.mergeDeg] using Finset.card_le_univ (A.mergeNeighbors time center)

/-- Minimum degree `m_time` of the length-`time` merge graph. -/
noncomputable def Automaton.minMergeDeg [Nonempty Q] (A : Automaton Q α) (time : ℕ) : ℕ :=
  (Finset.univ.image (A.mergeDeg time)).min' (Finset.univ_nonempty.image _)

/-- Maximum degree `Δ_time` of the length-`time` merge graph. -/
noncomputable def Automaton.maxMergeDeg [Nonempty Q] (A : Automaton Q α) (time : ℕ) : ℕ :=
  (Finset.univ.image (A.mergeDeg time)).max' (Finset.univ_nonempty.image _)

lemma Automaton.minMergeDeg_le_mergeDeg [Nonempty Q] (A : Automaton Q α) (time : ℕ) (q : Q) :
    A.minMergeDeg time ≤ A.mergeDeg time q :=
  Finset.min'_le _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ q))

lemma Automaton.mergeDeg_le_maxMergeDeg [Nonempty Q] (A : Automaton Q α) (time : ℕ) (q : Q) :
    A.mergeDeg time q ≤ A.maxMergeDeg time :=
  Finset.le_max' _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ q))

lemma Automaton.exists_state_minMergeDeg [Nonempty Q] (A : Automaton Q α) (time : ℕ) :
    ∃ q : Q, A.mergeDeg time q = A.minMergeDeg time := by
  have hMem := Finset.min'_mem (Finset.univ.image (A.mergeDeg time))
    (Finset.univ_nonempty.image _)
  rcases Finset.mem_image.mp hMem with ⟨q, -, hEq⟩
  exact ⟨q, hEq⟩

lemma Automaton.exists_state_maxMergeDeg [Nonempty Q] (A : Automaton Q α) (time : ℕ) :
    ∃ q : Q, A.mergeDeg time q = A.maxMergeDeg time := by
  have hMem := Finset.max'_mem (Finset.univ.image (A.mergeDeg time))
    (Finset.univ_nonempty.image _)
  rcases Finset.mem_image.mp hMem with ⟨q, -, hEq⟩
  exact ⟨q, hEq⟩

lemma Automaton.maxMergeDeg_le_card [Nonempty Q] (A : Automaton Q α) (time : ℕ) :
    A.maxMergeDeg time ≤ Fintype.card Q := by
  rcases A.exists_state_maxMergeDeg time with ⟨q, hEq⟩
  rw [← hEq]
  exact A.mergeDeg_le_card time q

lemma Automaton.minMergeDeg_mono [Nonempty Q] (A : Automaton Q α) {lowTime highTime : ℕ}
    (hLe : lowTime ≤ highTime) :
    A.minMergeDeg lowTime ≤ A.minMergeDeg highTime := by
  rcases A.exists_state_minMergeDeg highTime with ⟨q, hEq⟩
  rw [← hEq]
  exact (A.minMergeDeg_le_mergeDeg lowTime q).trans (A.mergeDeg_mono hLe q)

lemma Automaton.maxMergeDeg_mono [Nonempty Q] (A : Automaton Q α) {lowTime highTime : ℕ}
    (hLe : lowTime ≤ highTime) :
    A.maxMergeDeg lowTime ≤ A.maxMergeDeg highTime := by
  rcases A.exists_state_maxMergeDeg lowTime with ⟨q, hEq⟩
  rw [← hEq]
  exact (A.mergeDeg_mono hLe q).trans (A.mergeDeg_le_maxMergeDeg highTime q)

/-- A subset `S ⊆ Q` is independent in the length-`time` merge graph if no two states of `S`
are adjacent in `E_time`. -/
def Automaton.IsMergeIndependent (A : Automaton Q α) (time : ℕ) (S : Finset Q) : Prop :=
  ∀ u ∈ S, ∀ v ∈ S, v ∉ A.mergeNeighbors time u

lemma Automaton.isMergeIndependent_mono (A : Automaton Q α) {lowTime highTime : ℕ}
    (hLe : lowTime ≤ highTime) {S : Finset Q} (hIndep : A.IsMergeIndependent highTime S) :
    A.IsMergeIndependent lowTime S :=
  fun u hu v hv hLow => hIndep u hu v hv (A.mergeNeighbors_mono hLe u hLow)

variable [DecidableEq Q]

/-- For `time < corankGap r` (`r + 1 < card Q`), `E_time` contains an independent set of exact
size `card Q - r`. -/
lemma Automaton.exists_mergeIndependent_of_lt_corankGap [Nonempty Q]
    (A : Automaton Q α) (hSync : A.IsSynchronizing)
    {r time : ℕ} (hr : r + 1 < Fintype.card Q) (hTime : time < A.corankGap r) :
    ∃ indepSet : Finset Q,
      indepSet.card = Fintype.card Q - r ∧ A.IsMergeIndependent time indepSet := by
  rcases A.exists_word_minCorankLength hSync (Nat.lt_of_succ_lt hr) with
    ⟨baseWord, hBaseLen, hBaseCard⟩
  set indepSet := A.image Finset.univ baseWord
  have hAddEq := A.minCorankLength_succ_eq_add_corankGap hSync hr
  have hExactCard : indepSet.card = Fintype.card Q - r := by
    by_contra hNe
    have hStrict : indepSet.card + (r + 1) ≤ Fintype.card Q := by omega
    have hNextLe := A.minCorankLength_le_of_card_add_le hStrict
    omega
  refine ⟨indepSet, hExactCard, ?_⟩
  intro u hu v hv hAdj
  rw [A.mem_mergeNeighbors] at hAdj
  rcases hAdj with ⟨hNe, w, hwLen, hwEq⟩
  have hSubErase : A.image indepSet w ⊆ A.image (indepSet.erase v) w := by
    intro dst hDst
    rcases A.mem_image.mp hDst with ⟨src, hSrcIn, rfl⟩
    by_cases hSrcEqV : src = v
    · subst hSrcEqV
      rw [← hwEq]
      exact A.mem_image.mpr ⟨u, Finset.mem_erase.mpr ⟨hNe, hu⟩, rfl⟩
    · exact A.mem_image.mpr ⟨src, Finset.mem_erase.mpr ⟨hSrcEqV, hSrcIn⟩, rfl⟩
  have hShrink : (A.image indepSet w).card ≤ Fintype.card Q - (r + 1) := by
    have hLeErase := (Finset.card_le_card hSubErase).trans (A.card_image_le _ _)
    rw [Finset.card_erase_of_mem hv, hExactCard] at hLeErase
    omega
  have hComb : (A.image Finset.univ (baseWord ++ w)).card + (r + 1) ≤ Fintype.card Q := by
    rw [A.image_append]
    change (A.image indepSet w).card + (r + 1) ≤ Fintype.card Q
    omega
  have hNextLe := A.minCorankLength_le_of_card_add_le hComb
  rw [List.length_append, hBaseLen] at hNextLe
  omega

/-- Bipartite edge double-counting across an independent set `S` in `E_time` and a subset
`targetSub ⊆ Q \ S` containing all `E_time`-neighbors of `S`:
`∑ u ∈ S, mergeDeg time u ≤ ∑ v ∈ targetSub, (mergeNeighbors time v ∩ S).card`. -/
lemma Automaton.sum_mergeDeg_indep_le_sum_inter (A : Automaton Q α) (time : ℕ)
    {S targetSub : Finset Q}
    (hNeighborsSub : ∀ u ∈ S, A.mergeNeighbors time u ⊆ targetSub) :
    ∑ u ∈ S, A.mergeDeg time u =
      ∑ v ∈ targetSub, (A.mergeNeighbors time v ∩ S).card := by
  have hLeftEq :
      ∑ u ∈ S, A.mergeDeg time u =
        ∑ u ∈ S, (A.mergeNeighbors time u ∩ targetSub).card := by
    refine Finset.sum_congr rfl ?_
    intro u hu
    rw [Finset.inter_eq_left.mpr (hNeighborsSub u hu)]
    rfl
  rw [hLeftEq]
  classical
  simp only [Finset.card_eq_sum_ones]
  have hRewriteL :
      ∀ u ∈ S,
        ∑ v ∈ A.mergeNeighbors time u ∩ targetSub, (1 : ℕ) =
          ∑ v ∈ targetSub, if v ∈ A.mergeNeighbors time u then 1 else 0 := by
    intro u _
    rw [Finset.inter_comm, ← Finset.filter_mem_eq_inter, Finset.sum_filter]
  have hRewriteR :
      ∀ v ∈ targetSub,
        ∑ u ∈ A.mergeNeighbors time v ∩ S, (1 : ℕ) =
          ∑ u ∈ S, if u ∈ A.mergeNeighbors time v then 1 else 0 := by
    intro v _
    rw [Finset.inter_comm, ← Finset.filter_mem_eq_inter, Finset.sum_filter]
  rw [Finset.sum_congr rfl hRewriteL, Finset.sum_comm, (Finset.sum_congr rfl hRewriteR)]
  refine Finset.sum_congr rfl ?_
  intro v _
  refine Finset.sum_congr rfl ?_
  intro u _
  by_cases hAdj : v ∈ A.mergeNeighbors time u
  · have hSymm : u ∈ A.mergeNeighbors time v := (A.mem_mergeNeighbors_symm).mp hAdj
    simp [hAdj, hSymm]
  · have hSymm : u ∉ A.mergeNeighbors time v :=
      fun hRev => hAdj ((A.mem_mergeNeighbors_symm).mpr hRev)
    simp [hAdj, hSymm]

lemma Automaton.indep_mergeNeighbors_subset_compl (A : Automaton Q α) {time : ℕ} {S : Finset Q}
    (hIndep : A.IsMergeIndependent time S) :
    ∀ u ∈ S, A.mergeNeighbors time u ⊆ Finset.univ \ S := by
  intro u hu v hv
  exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, fun hvS => hIndep u hu v hvS hv⟩

/-- Strict edge growth below `corankGap r`: `2 * time ≤ ∑ x, mergeDeg time x`. -/
lemma Automaton.two_mul_time_le_sum_mergeDeg [Nonempty Q]
    (A : Automaton Q α) (hSync : A.IsSynchronizing)
    {r time : ℕ} (hr : r + 1 < Fintype.card Q) (hTime : time < A.corankGap r) :
    2 * time ≤ ∑ x : Q, A.mergeDeg time x := by
  induction time with
  | zero => simp
  | succ prev ih =>
      have hPrevLt : prev < A.corankGap r := Nat.lt_of_succ_lt hTime
      have hPrevBound := ih hPrevLt
      -- Show `E_{prev + 1}` strictly adds at least one undirected edge over `E_prev`.
      have hNewEdge :
          ∃ u v : Q, v ∈ A.mergeNeighbors (prev + 1) u ∧ v ∉ A.mergeNeighbors prev u := by
        by_contra hSameGraph
        have hCollapseStep :
            ∀ u v : Q, A.AreMergedWithin (prev + 1) u v → A.AreMergedWithin prev u v := by
          intro u v hSuccAdj
          by_contra hNotPrev
          exact hSameGraph ⟨u, v, (A.mem_mergeNeighbors).mpr hSuccAdj,
            fun hIn => hNotPrev ((A.mem_mergeNeighbors).mp hIn)⟩
        have hAllWords :
            ∀ (w : List α) (u v : Q), u ≠ v → A.eval u w = A.eval v w →
              A.AreMergedWithin prev u v := by
          intro w
          induction w with
          | nil =>
              intro u v hNe hEq
              exact absurd hEq hNe
          | cons sym rest ihWord =>
              intro u v hNe hEq
              by_cases hStepEq : A.step u sym = A.step v sym
              · exact hCollapseStep u v ⟨hNe, [sym], by simp, hStepEq⟩
              · rcases (ihWord (A.step u sym) (A.step v sym) hStepEq hEq).2 with
                  ⟨shortRest, hShortLen, hShortEq⟩
                exact hCollapseStep u v
                  ⟨hNe, sym :: shortRest, by simp [hShortLen], hShortEq⟩
        rcases A.exists_mergeIndependent_of_lt_corankGap hSync hr hPrevLt with
          ⟨indepSet, hIndepCard, hIndep⟩
        have hTwoLe : 2 ≤ indepSet.card := by omega
        rcases Finset.one_lt_card.mp (by omega : 1 < indepSet.card) with
          ⟨firstSt, hFirstIn, secondSt, hSecondIn, hPairNe⟩
        rcases hSync with ⟨resetW, target, hTarget⟩
        have hMerged := hAllWords resetW firstSt secondSt hPairNe
          ((hTarget firstSt).trans (hTarget secondSt).symm)
        exact hIndep firstSt hFirstIn secondSt hSecondIn ((A.mem_mergeNeighbors).mpr hMerged)
      rcases hNewEdge with ⟨uNew, vNew, hInSucc, hNotInPrev⟩
      have hUVNe : uNew ≠ vNew := ((A.mem_mergeNeighbors).mp hInSucc).1
      have hRevInSucc : uNew ∈ A.mergeNeighbors (prev + 1) vNew :=
        (A.mem_mergeNeighbors_symm).mp hInSucc
      have hRevNotPrev : uNew ∉ A.mergeNeighbors prev vNew :=
        fun hRev => hNotInPrev ((A.mem_mergeNeighbors_symm).mpr hRev)
      have hDegU : A.mergeDeg prev uNew + 1 ≤ A.mergeDeg (prev + 1) uNew := by
        have hInsSub :
            insert vNew (A.mergeNeighbors prev uNew) ⊆ A.mergeNeighbors (prev + 1) uNew :=
          Finset.insert_subset_iff.mpr ⟨hInSucc, A.mergeNeighbors_mono (Nat.le_succ prev) uNew⟩
        have hCardIns := Finset.card_le_card hInsSub
        rw [Finset.card_insert_of_notMem hNotInPrev] at hCardIns
        exact hCardIns
      have hDegV : A.mergeDeg prev vNew + 1 ≤ A.mergeDeg (prev + 1) vNew := by
        have hInsSub :
            insert uNew (A.mergeNeighbors prev vNew) ⊆ A.mergeNeighbors (prev + 1) vNew :=
          Finset.insert_subset_iff.mpr ⟨hRevInSucc, A.mergeNeighbors_mono (Nat.le_succ prev) vNew⟩
        have hCardIns := Finset.card_le_card hInsSub
        rw [Finset.card_insert_of_notMem hRevNotPrev] at hCardIns
        exact hCardIns
      have hRestSet := (Finset.univ.erase uNew).erase vNew
      have hSplitSum : ∀ t : ℕ,
          ∑ x : Q, A.mergeDeg t x =
            A.mergeDeg t uNew + A.mergeDeg t vNew +
              ∑ x ∈ (Finset.univ.erase uNew).erase vNew, A.mergeDeg t x := by
        intro t
        have hVInErase : vNew ∈ (Finset.univ : Finset Q).erase uNew :=
          Finset.mem_erase.mpr ⟨hUVNe.symm, Finset.mem_univ vNew⟩
        rw [← Finset.add_sum_erase Finset.univ (A.mergeDeg t) (Finset.mem_univ uNew)]
        rw [← Finset.add_sum_erase (Finset.univ.erase uNew) (A.mergeDeg t) hVInErase]
        ring
      have hRestMono :
          ∑ x ∈ (Finset.univ.erase uNew).erase vNew, A.mergeDeg prev x ≤
            ∑ x ∈ (Finset.univ.erase uNew).erase vNew, A.mergeDeg (prev + 1) x :=
        Finset.sum_le_sum (fun x _ => A.mergeDeg_mono (Nat.le_succ prev) x)
      rw [hSplitSum (prev + 1)]
      rw [hSplitSum prev] at hPrevBound
      omega

/-- Bipartite degree comparison and time-degree inequality for `time < corankGap r`:
`(card Q - r) * minMergeDeg time ≤ r * maxMergeDeg time` and `time ≤ r * maxMergeDeg time`. -/
lemma Automaton.minMergeDeg_and_time_le_maxMergeDeg [Nonempty Q]
    (A : Automaton Q α) (hSync : A.IsSynchronizing)
    {r time : ℕ} (hr : r + 1 < Fintype.card Q) (hTime : time < A.corankGap r) :
    (Fintype.card Q - r) * A.minMergeDeg time ≤ r * A.maxMergeDeg time ∧
      time ≤ r * A.maxMergeDeg time := by
  rcases A.exists_mergeIndependent_of_lt_corankGap hSync hr hTime with
    ⟨indepSet, hIndepCard, hIndep⟩
  set complSet := Finset.univ \ indepSet
  have hComplCard : complSet.card = r := by
    dsimp [complSet]
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, hIndepCard]
    omega
  have hBipartite := A.sum_mergeDeg_indep_le_sum_inter time
    (A.indep_mergeNeighbors_subset_compl hIndep)
  have hComplLe :
      ∑ v ∈ complSet, (A.mergeNeighbors time v ∩ indepSet).card ≤
        ∑ v ∈ complSet, A.mergeDeg time v :=
    Finset.sum_le_sum (fun v _ => Finset.card_le_card Finset.inter_subset_left)
  have hSumComplMax : ∑ v ∈ complSet, A.mergeDeg time v ≤ r * A.maxMergeDeg time := by
    have hLe := Finset.sum_le_card_nsmul complSet (A.mergeDeg time) (A.maxMergeDeg time)
      (fun v _ => A.mergeDeg_le_maxMergeDeg time v)
    simpa [hComplCard, smul_eq_mul] using hLe
  have hSumIndepMin : (Fintype.card Q - r) * A.minMergeDeg time ≤
      ∑ u ∈ indepSet, A.mergeDeg time u := by
    have hGe := Finset.card_nsmul_le_sum indepSet (A.mergeDeg time) (A.minMergeDeg time)
      (fun u _ => A.minMergeDeg_le_mergeDeg time u)
    simpa [hIndepCard, smul_eq_mul] using hGe
  have hFirst : (Fintype.card Q - r) * A.minMergeDeg time ≤ r * A.maxMergeDeg time :=
    hSumIndepMin.trans ((le_of_eq hBipartite).trans (hComplLe.trans hSumComplMax))
  refine ⟨hFirst, ?_⟩
  have hTwoTime := A.two_mul_time_le_sum_mergeDeg hSync hr hTime
  have hPartitionUniv :
      ∑ x : Q, A.mergeDeg time x =
        ∑ u ∈ indepSet, A.mergeDeg time u + ∑ v ∈ complSet, A.mergeDeg time v := by
    dsimp [complSet]
    rw [← Finset.sum_sdiff (Finset.subset_univ indepSet), add_comm]
  have hIndepLeMax : ∑ u ∈ indepSet, A.mergeDeg time u ≤ r * A.maxMergeDeg time :=
    (le_of_eq hBipartite).trans (hComplLe.trans hSumComplMax)
  omega

/-- **Hong's degree transport inequality** (Hong, November 2026, `hexagon:2611.00172v1`,
`hexagon:2611.00506v1`): in a strongly connected DFA on `n` states,
`Δ_time ≤ D(n - 1) + m_{time + (n - 1)}`. -/
theorem Automaton.maxMergeDeg_le_shortCorank_add_minMergeDeg [Nonempty Q]
    (A : Automaton Q α) (hSC : A.IsStronglyConnected) (time : ℕ) :
    A.maxMergeDeg time ≤
      A.maxCorankAtLength (Fintype.card Q - 1) +
        A.minMergeDeg (time + (Fintype.card Q - 1)) := by
  set shortLen := Fintype.card Q - 1
  rcases A.exists_state_maxMergeDeg time with ⟨highState, hHighEq⟩
  rcases A.exists_state_minMergeDeg (time + shortLen) with ⟨lowState, hLowEq⟩
  rcases A.exists_word_le_pred_card hSC lowState highState with ⟨bridge, hBridgeLen, hBridgeEval⟩
  have hPreSub :
      A.preimage (A.mergeNeighbors time highState) bridge ⊆
        A.mergeNeighbors (time + shortLen) lowState := by
    intro p hp
    have hEvalIn : A.eval p bridge ∈ A.mergeNeighbors time highState :=
      (A.mem_preimage).mp hp
    rw [A.mem_mergeNeighbors] at hEvalIn ⊢
    rcases hEvalIn with ⟨hEvalNe, uWord, hULen, hUEq⟩
    have hpNeLow : lowState ≠ p := fun hEq => hEvalNe (hEq ▸ hBridgeEval).symm
    refine ⟨hpNeLow, bridge ++ uWord, ?_, ?_⟩
    · rw [List.length_append]
      omega
    · rw [A.eval_append, A.eval_append, hBridgeEval, hUEq]
  set nbrs := A.mergeNeighbors time highState
  set img := A.image Finset.univ bridge
  have hSplitNbrs : nbrs.card = (nbrs ∩ img).card + (nbrs \ img).card :=
    (Finset.card_inter_add_card_sdiff nbrs img).symm
  have hInterLe : (nbrs ∩ img).card ≤ A.minMergeDeg (time + shortLen) := by
    calc (nbrs ∩ img).card
        ≤ (A.preimage nbrs bridge).card := A.card_inter_image_univ_le_card_preimage nbrs bridge
      _ ≤ (A.mergeNeighbors (time + shortLen) lowState).card := Finset.card_le_card hPreSub
      _ = A.minMergeDeg (time + shortLen) := hLowEq
  have hSdiffLe : (nbrs \ img).card ≤ A.maxCorankAtLength shortLen := by
    have hSubCompl : nbrs \ img ⊆ Finset.univ \ img :=
      Finset.sdiff_subset_sdiff (Finset.subset_univ nbrs) ( Finset.Subset.refl img )
    have hComplEq : (Finset.univ \ img).card = Fintype.card Q - img.card := by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ]
    exact (Finset.card_le_card hSubCompl).trans
      ((le_of_eq hComplEq).trans (A.corank_le_maxCorankAtLength hBridgeLen))
  rw [← hHighEq]
  change nbrs.card ≤ _
  omega

/-- **Unconditional telescoping AP plateau inequality** (division-free `ℕ` form):
for `1 ≤ r`, `2 * r < card Q`, and `1 ≤ steps`,
`steps * (n - 2 * r) * δ(r) ≤ steps * r * (n - r) * D(n - 1) + r^2 * n + steps^2 * (n - 2 * r) * n`. -/
theorem Automaton.corankGap_ap_plateau_nat [Nonempty Q]
    (A : Automaton Q α) (hSC : A.IsStronglyConnected) (hSync : A.IsSynchronizing)
    {r steps : ℕ} (hrPos : 1 ≤ r) (hrHalf : 2 * r < Fintype.card Q) (hStepsPos : 1 ≤ steps) :
    steps * (Fintype.card Q - 2 * r) * A.corankGap r ≤
      steps * r * (Fintype.card Q - r) * A.maxCorankAtLength (Fintype.card Q - 1) +
        r ^ 2 * Fintype.card Q +
        steps ^ 2 * (Fintype.card Q - 2 * r) * Fintype.card Q := by
  set n := Fintype.card Q
  set shortLen := n - 1
  set shortCorank := A.maxCorankAtLength shortLen
  have hrLt : r + 1 < n := by omega
  by_cases hSmallGap : A.corankGap r ≤ steps * shortLen + 1
  · have hGapLeStepsN : A.corankGap r ≤ steps * n := by
      have hMul : steps * shortLen + steps = steps * n := by
        dsimp [shortLen]
        rcases Nat.exists_eq_add_of_le' (by omega : 1 ≤ n) with ⟨predN, hN⟩
        have hSub : n - 1 = predN := by omega
        rw [hSub, hN]
        ring
      omega
    have hProdLe :
        steps * (n - 2 * r) * A.corankGap r ≤ steps ^ 2 * (n - 2 * r) * n := by
      calc steps * (n - 2 * r) * A.corankGap r
          ≤ steps * (n - 2 * r) * (steps * n) :=
            Nat.mul_le_mul_left _ hGapLeStepsN
        _ = steps ^ 2 * (n - 2 * r) * n := by ring
    omega
  · have hLargeGap : steps * shortLen + 1 < A.corankGap r := not_le.mp hSmallGap
    set start := A.corankGap r - 1 - steps * shortLen
    let timeAt : ℕ → ℕ := fun idx => start + idx * shortLen
    have hTimeLt : ∀ idx ≤ steps, timeAt idx < A.corankGap r := by
      intro idx hIdx
      have hMulLe : idx * shortLen ≤ steps * shortLen := Nat.mul_le_mul_right shortLen hIdx
      dsimp [timeAt]
      omega
    have hStepIneq : ∀ idx < steps,
        (n - 2 * r) * A.maxMergeDeg (timeAt idx) + r * A.maxMergeDeg (timeAt idx) ≤
          (n - r) * shortCorank + r * A.maxMergeDeg (timeAt (idx + 1)) := by
      intro idx hIdx
      have hNextEq : timeAt (idx + 1) = timeAt idx + shortLen := by
        dsimp [timeAt]
        ring
      have hTrans := A.maxMergeDeg_le_shortCorank_add_minMergeDeg hSC (timeAt idx)
      rw [← hNextEq] at hTrans
      have hBip := (A.minMergeDeg_and_time_le_maxMergeDeg hSync hrLt
        (hTimeLt (idx + 1) (by omega))).1
      have hSplitNR : (n - 2 * r) * A.maxMergeDeg (timeAt idx) + r * A.maxMergeDeg (timeAt idx) =
          (n - r) * A.maxMergeDeg (timeAt idx) := by
        have hAdd : (n - 2 * r) + r = n - r := by omega
        rw [← Nat.add_mul, hAdd]
      rw [hSplitNR]
      calc (n - r) * A.maxMergeDeg (timeAt idx)
          ≤ (n - r) * (shortCorank + A.minMergeDeg (timeAt (idx + 1))) :=
            Nat.mul_le_mul_left _ hTrans
        _ = (n - r) * shortCorank + (n - r) * A.minMergeDeg (timeAt (idx + 1)) := by ring
        _ ≤ (n - r) * shortCorank + r * A.maxMergeDeg (timeAt (idx + 1)) :=
            Nat.add_le_add_left hBip _
    have hTelescoped :
        ∀ count ≤ steps,
          count * (n - 2 * r) * A.maxMergeDeg (timeAt 0) + r * A.maxMergeDeg (timeAt 0) ≤
            count * (n - r) * shortCorank + r * A.maxMergeDeg (timeAt count) := by
      intro count
      induction count with
      | zero => intro _; simp
      | succ prev ih =>
          intro hSuccLe
          have hPrev := ih (by omega)
          have hCur := hStepIneq prev (by omega)
          have hMonoStart : A.maxMergeDeg (timeAt 0) ≤ A.maxMergeDeg (timeAt prev) :=
            A.maxMergeDeg_mono (by dsimp [timeAt]; omega)
          have hMonoMul :
              (n - 2 * r) * A.maxMergeDeg (timeAt 0) ≤ (n - 2 * r) * A.maxMergeDeg (timeAt prev) :=
            Nat.mul_le_mul_left _ hMonoStart
          have hExpandL :
              (prev + 1) * (n - 2 * r) * A.maxMergeDeg (timeAt 0) =
                prev * (n - 2 * r) * A.maxMergeDeg (timeAt 0) +
                  (n - 2 * r) * A.maxMergeDeg (timeAt 0) := by ring
          have hExpandR :
              (prev + 1) * (n - r) * shortCorank =
                prev * (n - r) * shortCorank + (n - r) * shortCorank := by ring
          rw [hExpandL, hExpandR]
          omega
    have hAtSteps := hTelescoped steps le_rfl
    have hTopMax : r * A.maxMergeDeg (timeAt steps) ≤ r * n :=
      Nat.mul_le_mul_left r (A.maxMergeDeg_le_card (timeAt steps))
    have hStartDeg : steps * (n - 2 * r) * A.maxMergeDeg start ≤
        steps * (n - r) * shortCorank + r * n := by
      have hZeroEq : timeAt 0 = start := by simp [timeAt]
      rw [hZeroEq] at hAtSteps
      omega
    have hStartTimeLe : start ≤ r * A.maxMergeDeg start :=
      (A.minMergeDeg_and_time_le_maxMergeDeg hSync hrLt
        (by have := hTimeLt 0 (Nat.zero_le _); simpa [timeAt] using this)).2
    have hGapDecomp : A.corankGap r ≤ start + steps * n := by
      have hMulLe : steps * shortLen + 1 ≤ steps * n := by
        dsimp [shortLen]
        rcases Nat.exists_eq_add_of_le' (by omega : 1 ≤ n) with ⟨predN, hN⟩
        have hSub : n - 1 = predN := by omega
        rw [hSub, hN]
        have : steps * predN + steps = steps * (predN + 1) := by ring
        omega
      omega
    calc steps * (n - 2 * r) * A.corankGap r
        ≤ steps * (n - 2 * r) * (start + steps * n) :=
          Nat.mul_le_mul_left _ hGapDecomp
      _ = steps * (n - 2 * r) * start + steps ^ 2 * (n - 2 * r) * n := by ring
      _ ≤ steps * (n - 2 * r) * (r * A.maxMergeDeg start) + steps ^ 2 * (n - 2 * r) * n := by
          gcongr
      _ = r * (steps * (n - 2 * r) * A.maxMergeDeg start) + steps ^ 2 * (n - 2 * r) * n := by
          ring
      _ ≤ r * (steps * (n - r) * shortCorank + r * n) + steps ^ 2 * (n - 2 * r) * n := by
          gcongr
      _ = steps * r * (n - r) * shortCorank + r ^ 2 * n + steps ^ 2 * (n - 2 * r) * n := by
          ring

end MergeGraphs

/-! ### Multi-bin dyadic AP plateau prefix bound up to half-rank -/

section DyadicPrefix

/-- Integer division cast upper and lower bounds in `ℚ`. -/
lemma nat_div_cast_le_rat (num den : ℕ) :
    ((num / den : ℕ) : ℚ) ≤ (num : ℚ) / (den : ℚ) := by
  by_cases hZero : den = 0
  · subst hZero
    simp
  · have hDenPos : (0 : ℚ) < (den : ℚ) := by positivity
    rw [le_div_iff₀ hDenPos]
    have hNat : (num / den) * den ≤ num := Nat.div_mul_le_self num den
    exact_mod_cast hNat

lemma sub_one_le_nat_div_cast_rat (num den : ℕ) (hDen : 1 ≤ den) :
    (num : ℚ) / (den : ℚ) - 1 ≤ ((num / den : ℕ) : ℚ) := by
  have hDenPos : (0 : ℚ) < (den : ℚ) := by positivity
  rw [sub_le_iff_le_add, div_le_iff₀ hDenPos]
  have hMod := Nat.div_add_mod num den
  have hRemLt : num % den < den := Nat.mod_lt num (by omega)
  have hNat : num ≤ (num / den + 1) * den := by
    have hExpand : (num / den + 1) * den = den * (num / den) + den := by ring
    omega
  have hCast : (num : ℚ) ≤ (((num / den + 1) * den : ℕ) : ℚ) := by exact_mod_cast hNat
  push_cast at hCast
  linarith

/-- Dyadic partition endpoints `a_k = ⌊n (2^k - 1) / 2^{k + 1}⌋` approaching `⌊n / 2⌋`. -/
def dyadicCut (n k : ℕ) : ℕ :=
  (n * (2 ^ k - 1)) / 2 ^ (k + 1)

@[simp]
lemma dyadicCut_zero (n : ℕ) : dyadicCut n 0 = 0 := by
  simp [dyadicCut]

lemma dyadicCut_mono (n k : ℕ) : dyadicCut n k ≤ dyadicCut n (k + 1) := by
  dsimp [dyadicCut]
  have hPowPos : 0 < 2 := by decide
  have hExpand :
      (n * (2 ^ k - 1)) / 2 ^ (k + 1) =
        (2 * (n * (2 ^ k - 1))) / (2 * 2 ^ (k + 1)) :=
    (Nat.mul_div_mul_left _ _ hPowPos).symm
  rw [hExpand]
  have hDenEq : 2 * 2 ^ (k + 1) = 2 ^ (k + 1 + 1) := by ring
  rw [hDenEq]
  apply Nat.div_le_div_right
  have hOneLe : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  have hNumLe : 2 * (2 ^ k - 1) ≤ 2 ^ (k + 1) - 1 := by
    have hPowSucc : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
    omega
  calc 2 * (n * (2 ^ k - 1))
      = n * (2 * (2 ^ k - 1)) := by ring
    _ ≤ n * (2 ^ (k + 1) - 1) := Nat.mul_le_mul_left n hNumLe

lemma dyadicCut_le_half (n k : ℕ) : dyadicCut n k ≤ n / 2 := by
  dsimp [dyadicCut]
  have hPowPos : 0 < 2 ^ k := Nat.two_pow_pos k
  have hHalfEq : n / 2 = (n * 2 ^ k) / (2 * 2 ^ k) :=
    (Nat.mul_div_mul_right n 2 hPowPos).symm
  rw [hHalfEq]
  have hDenEq : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
  rw [hDenEq]
  apply Nat.div_le_div_right
  exact Nat.mul_le_mul_left n (Nat.sub_le (2 ^ k) 1)

lemma dyadicCut_bin_width_rat (n k : ℕ) :
    ((dyadicCut n (k + 1) - dyadicCut n k : ℕ) : ℚ) ≤
      (n : ℚ) / (2 : ℚ) ^ (k + 2) + 1 := by
  have hMono := dyadicCut_mono n k
  rw [Nat.cast_sub hMono]
  have hUpper := nat_div_cast_le_rat (n * (2 ^ (k + 1) - 1)) (2 ^ (k + 2))
  have hLower := sub_one_le_nat_div_cast_rat (n * (2 ^ k - 1)) (2 ^ (k + 1)) Nat.one_le_two_pow
  have hOneLeK : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  have hOneLeSucc : 1 ≤ 2 ^ (k + 1) := Nat.one_le_two_pow
  dsimp [dyadicCut]
  have hUpper' :
      (((n * (2 ^ (k + 1) - 1)) / 2 ^ (k + 1 + 1) : ℕ) : ℚ) ≤
        (n : ℚ) * ((2 : ℚ) ^ (k + 1) - 1) / (2 : ℚ) ^ (k + 2) := by
    simpa [Nat.cast_sub hOneLeSucc] using hUpper
  have hLower' :
      (n : ℚ) * ((2 : ℚ) ^ k - 1) / (2 : ℚ) ^ (k + 1) - 1 ≤
        (((n * (2 ^ k - 1)) / 2 ^ (k + 1) : ℕ) : ℚ) := by
    simpa [Nat.cast_sub hOneLeK] using hLower
  have hDiffId :
      (n : ℚ) * ((2 : ℚ) ^ (k + 1) - 1) / (2 : ℚ) ^ (k + 2) -
        ((n : ℚ) * ((2 : ℚ) ^ k - 1) / (2 : ℚ) ^ (k + 1) - 1) =
      (n : ℚ) / (2 : ℚ) ^ (k + 2) + 1 := by
    have hPowTwo : (2 : ℚ) ^ (k + 2) = 2 * (2 : ℚ) ^ (k + 1) := by ring
    have hPowOne : (2 : ℚ) ^ (k + 1) = 2 * (2 : ℚ) ^ k := by ring
    have hNe : (2 : ℚ) ^ k ≠ 0 := by positivity
    rw [hPowTwo, hPowOne]
    field_simp [hNe]
    ring
  linarith

lemma dyadicCut_tail_width_rat (n numBins : ℕ) :
    ((n / 2 - dyadicCut n numBins : ℕ) : ℚ) ≤
      (n : ℚ) / (2 : ℚ) ^ (numBins + 1) + 1 := by
  have hLe := dyadicCut_le_half n numBins
  rw [Nat.cast_sub hLe]
  have hUpper := nat_div_cast_le_rat n 2
  have hLower := sub_one_le_nat_div_cast_rat (n * (2 ^ numBins - 1)) (2 ^ (numBins + 1))
    Nat.one_le_two_pow
  have hOneLe : 1 ≤ 2 ^ numBins := Nat.one_le_two_pow
  dsimp [dyadicCut]
  have hLower' :
      (n : ℚ) * ((2 : ℚ) ^ numBins - 1) / (2 : ℚ) ^ (numBins + 1) - 1 ≤
        (((n * (2 ^ numBins - 1)) / 2 ^ (numBins + 1) : ℕ) : ℚ) := by
    simpa [Nat.cast_sub hOneLe] using hLower
  have hDiffId :
      (n : ℚ) / 2 - ((n : ℚ) * ((2 : ℚ) ^ numBins - 1) / (2 : ℚ) ^ (numBins + 1) - 1) =
        (n : ℚ) / (2 : ℚ) ^ (numBins + 1) + 1 := by
    have hPow : (2 : ℚ) ^ (numBins + 1) = 2 * (2 : ℚ) ^ numBins := by ring
    have hNe : (2 : ℚ) ^ numBins ≠ 0 := by positivity
    rw [hPow]
    field_simp [hNe]
    ring
  linarith

lemma dyadicCut_margin_lt {n k r : ℕ} (hr : r < dyadicCut n (k + 1)) :
    2 * r + 2 ≤ n ∧ n ≤ 2 ^ (k + 1) * (n - 2 * r) := by
  dsimp [dyadicCut] at hr
  have hSuccLe : r + 1 ≤ (n * (2 ^ (k + 1) - 1)) / 2 ^ (k + 2) := hr
  have hMulLe : 2 ^ (k + 2) * (r + 1) ≤ n * (2 ^ (k + 1) - 1) := by
    calc 2 ^ (k + 2) * (r + 1)
        ≤ 2 ^ (k + 2) * ((n * (2 ^ (k + 1) - 1)) / 2 ^ (k + 2)) :=
          Nat.mul_le_mul_left _ hSuccLe
      _ ≤ n * (2 ^ (k + 1) - 1) := Nat.mul_div_le _ _
  have hPowPos : 1 ≤ 2 ^ (k + 1) := Nat.one_le_two_pow
  have hPowSplit : 2 ^ (k + 2) * (r + 1) = 2 ^ (k + 1) * (2 * r + 2) := by ring
  rw [hPowSplit, Nat.mul_sub_left_distrib, mul_one] at hMulLe
  have hTwoRLe : 2 * r + 2 ≤ n := by
    by_contra hGt
    have hGt' : n < 2 * r + 2 := not_le.mp hGt
    have hProdLt : n * 2 ^ (k + 1) < 2 ^ (k + 1) * (2 * r + 2) := by
      rw [mul_comm n]
      exact Nat.mul_lt_mul_of_pos_left hGt' (by omega)
    omega
  refine ⟨hTwoRLe, ?_⟩
  have hSubMul : 2 ^ (k + 1) * (n - 2 * r) = n * 2 ^ (k + 1) - 2 ^ (k + 1) * (2 * r) := by
    rw [Nat.mul_sub_left_distrib, mul_comm (2 ^ (k + 1)) n]
  have hSplitAdd : 2 ^ (k + 1) * (2 * r + 2) = 2 ^ (k + 1) * (2 * r) + 2 * 2 ^ (k + 1) := by ring
  omega

/-- Pointwise corank-gap bound on dyadic bin `k` when `qScale * D(n - 1) ≤ n`. -/
lemma Automaton.corankGap_le_on_dyadic_bin {Q α : Type*} [Fintype Q] [DecidableEq Q] [Nonempty Q]
    (A : Automaton Q α) (hSC : A.IsStronglyConnected) (hSync : A.IsSynchronizing)
    {qScale k r : ℕ} (hqPos : 1 ≤ qScale)
    (hSmallShort : qScale * A.maxCorankAtLength (Fintype.card Q - 1) ≤ Fintype.card Q)
    (hrLtCut : r < dyadicCut (Fintype.card Q) (k + 1)) :
    (A.corankGap r : ℚ) ≤
      (3 * (2 : ℚ) ^ (k + 1)) / (8 * (qScale : ℚ)) * (Fintype.card Q : ℚ) ^ 2 +
        2 * (qScale : ℚ) * (Fintype.card Q : ℚ) := by
  set n := Fintype.card Q
  rcases dyadicCut_margin_lt hrLtCut with ⟨hTwoRAddTwo, hMarginNat⟩
  have hFirstTermNonneg :
      (0 : ℚ) ≤ (3 * (2 : ℚ) ^ (k + 1)) / (8 * (qScale : ℚ)) * (n : ℚ) ^ 2 := by positivity
  by_cases hrZero : r = 0
  · subst hrZero
    have hGapZero : A.corankGap 0 ≤ 1 := by
      simpa using A.corankGap_le_choose_add_two hSync (by omega : 0 + 1 < n)
    have hGapRat : (A.corankGap 0 : ℚ) ≤ 1 := by exact_mod_cast hGapZero
    have hOneLeTwoQN : (1 : ℚ) ≤ 2 * (qScale : ℚ) * (n : ℚ) := by
      have hQ : (1 : ℚ) ≤ (qScale : ℚ) := by exact_mod_cast hqPos
      have hN : (2 : ℚ) ≤ (n : ℚ) := by exact_mod_cast hTwoRAddTwo
      nlinarith
    linarith
  · have hrPos : 1 ≤ r := Nat.pos_of_ne_zero hrZero
    have hrHalf : 2 * r < n := by omega
    have hAP := A.corankGap_ap_plateau_nat hSC hSync hrPos hrHalf
      (by omega : 1 ≤ 2 * qScale)
    -- Bound `2 * qScale * r * (n - r) * D ≤ 2 * r * (n - r) * n`.
    have hShortTerm :
        (2 * qScale) * r * (n - r) * A.maxCorankAtLength (n - 1) ≤ 2 * r * (n - r) * n := by
      calc (2 * qScale) * r * (n - r) * A.maxCorankAtLength (n - 1)
          = 2 * r * (n - r) * (qScale * A.maxCorankAtLength (n - 1)) := by ring
        _ ≤ 2 * r * (n - r) * n := Nat.mul_le_mul_left _ hSmallShort
    -- Bound `4 * (2 * r * (n - r) + r^2) ≤ 3 * n^2`.
    have hQuadThree : 4 * (2 * r * (n - r) + r ^ 2) ≤ 3 * n ^ 2 := by
      have hRLe : r ≤ n := by omega
      have hCast : (4 : ℚ) * (2 * (r : ℚ) * ((n : ℚ) - (r : ℚ)) + (r : ℚ) ^ 2) ≤
          3 * (n : ℚ) ^ 2 := by
        have hTwoR : 2 * (r : ℚ) ≤ (n : ℚ) := by exact_mod_cast (le_of_lt hrHalf)
        nlinarith [sq_nonneg ((n : ℚ) - 2 * (r : ℚ))]
      have hNatSub : ((n - r : ℕ) : ℚ) = (n : ℚ) - (r : ℚ) := Nat.cast_sub hRLe
      rw [← hNatSub] at hCast
      exact_mod_cast hCast
    have hCombNat :
        4 * (2 * qScale * (n - 2 * r) * A.corankGap r) ≤
          3 * n ^ 3 + 4 * ((2 * qScale) ^ 2 * (n - 2 * r) * n) := by
      have hFirstStep :
          2 * qScale * (n - 2 * r) * A.corankGap r ≤
            (2 * r * (n - r) + r ^ 2) * n + (2 * qScale) ^ 2 * (n - 2 * r) * n := by
        have hRewrite :
            2 * r * (n - r) * n + r ^ 2 * n = (2 * r * (n - r) + r ^ 2) * n := by ring
        linarith
      calc 4 * (2 * qScale * (n - 2 * r) * A.corankGap r)
          ≤ 4 * ((2 * r * (n - r) + r ^ 2) * n + (2 * qScale) ^ 2 * (n - 2 * r) * n) :=
            Nat.mul_le_mul_left 4 hFirstStep
        _ = (4 * (2 * r * (n - r) + r ^ 2)) * n + 4 * ((2 * qScale) ^ 2 * (n - 2 * r) * n) := by
            ring
        _ ≤ (3 * n ^ 2) * n + 4 * ((2 * qScale) ^ 2 * (n - 2 * r) * n) := by gcongr
        _ = 3 * n ^ 3 + 4 * ((2 * qScale) ^ 2 * (n - 2 * r) * n) := by ring
    -- Multiply by `2^(k + 1)` and substitute `n ≤ 2^(k + 1) * (n - 2 * r)`.
    have hWithPow :
        8 * qScale * (n - 2 * r) * A.corankGap r ≤
          3 * 2 ^ (k + 1) * n ^ 2 * (n - 2 * r) + 16 * qScale ^ 2 * (n - 2 * r) * n := by
      calc 8 * qScale * (n - 2 * r) * A.corankGap r
          = 4 * (2 * qScale * (n - 2 * r) * A.corankGap r) := by ring
        _ ≤ 3 * n ^ 3 + 4 * ((2 * qScale) ^ 2 * (n - 2 * r) * n) := hCombNat
        _ = 3 * n ^ 2 * n + 16 * qScale ^ 2 * (n - 2 * r) * n := by ring
        _ ≤ 3 * n ^ 2 * (2 ^ (k + 1) * (n - 2 * r)) + 16 * qScale ^ 2 * (n - 2 * r) * n := by
            gcongr
        _ = 3 * 2 ^ (k + 1) * n ^ 2 * (n - 2 * r) + 16 * qScale ^ 2 * (n - 2 * r) * n := by
            ring
    have hSubPos : 0 < n - 2 * r := by omega
    have hDivSub :
        8 * qScale * A.corankGap r ≤ 3 * 2 ^ (k + 1) * n ^ 2 + 16 * qScale ^ 2 * n := by
      have hFactorR :
          3 * 2 ^ (k + 1) * n ^ 2 * (n - 2 * r) + 16 * qScale ^ 2 * (n - 2 * r) * n =
            (3 * 2 ^ (k + 1) * n ^ 2 + 16 * qScale ^ 2 * n) * (n - 2 * r) := by ring
      have hFactorL :
          8 * qScale * (n - 2 * r) * A.corankGap r =
            (8 * qScale * A.corankGap r) * (n - 2 * r) := by ring
      rw [hFactorL, hFactorR] at hWithPow
      exact Nat.le_of_mul_le_mul_right hWithPow hSubPos
    have hRatCast :
        (8 : ℚ) * (qScale : ℚ) * (A.corankGap r : ℚ) ≤
          3 * (2 : ℚ) ^ (k + 1) * (n : ℚ) ^ 2 + 16 * (qScale : ℚ) ^ 2 * (n : ℚ) := by
      exact_mod_cast hDivSub
    have hEightQPos : (0 : ℚ) < 8 * (qScale : ℚ) := by positivity
    rw [show (3 * (2 : ℚ) ^ (k + 1)) / (8 * (qScale : ℚ)) * (n : ℚ) ^ 2 +
        2 * (qScale : ℚ) * (n : ℚ) =
      (3 * (2 : ℚ) ^ (k + 1) * (n : ℚ) ^ 2 + 16 * (qScale : ℚ) ^ 2 * (n : ℚ)) /
        (8 * (qScale : ℚ)) by
      field_simp [ne_of_gt hEightQPos]; ring]
    rw [le_div_iff₀ hEightQPos]
    linarith

/-- **Multi-bin dyadic AP plateau prefix bound** (Borisov, November 2026,
`hexagon:2611.00932v1`): when `qScale * D(n - 1) ≤ n`, telescoping the
AP plateau bound across `numBins` dyadic bins together with Pin–Frankl on the residual strip of
width `n / 2^{numBins + 1}` yields
`λ(⌊n / 2⌋) ≤ ((3 * numBins) / (16 * qScale) + 1 / (4 * 2^{numBins + 1})) n^3 + O(n^2)`. -/
theorem Automaton.minCorankLength_half_le_dyadic_prefix {Q α : Type*}
    [Fintype Q] [DecidableEq Q] [Nonempty Q]
    (A : Automaton Q α) (hSC : A.IsStronglyConnected) (hSync : A.IsSynchronizing)
    {qScale numBins : ℕ} (hqPos : 1 ≤ qScale) (hnGeFour : 4 ≤ Fintype.card Q)
    (hSmallShort : qScale * A.maxCorankAtLength (Fintype.card Q - 1) ≤ Fintype.card Q) :
    (A.minCorankLength (Fintype.card Q / 2) : ℚ) ≤
      ((3 * (numBins : ℚ)) / (16 * (qScale : ℚ)) +
        1 / (8 * (2 : ℚ) ^ (numBins + 1))) * (Fintype.card Q : ℚ) ^ 3 +
      ((2 * (qScale : ℚ) + (2 : ℚ) ^ (numBins + 1) + 4) * (Fintype.card Q : ℚ) ^ 2) := by
  set n := Fintype.card Q
  -- First prove by induction on `bins` the dyadic prefix sum up to `dyadicCut n bins`.
  have hPrefixBins : ∀ bins : ℕ,
      (A.minCorankLength (dyadicCut n bins) : ℚ) ≤
        (3 * (bins : ℚ)) / (16 * (qScale : ℚ)) * (n : ℚ) ^ 3 +
          ((3 * ((2 : ℚ) ^ (bins + 1) - 2)) / (8 * (qScale : ℚ)) * (n : ℚ) ^ 2 +
            2 * (qScale : ℚ) * (n : ℚ) * (dyadicCut n bins : ℚ)) := by
    intro bins
    induction bins with
    | zero =>
        simp
    | succ prev ih =>
        have hCutLe : dyadicCut n prev ≤ dyadicCut n (prev + 1) := dyadicCut_mono n prev
        have hCutLtN : dyadicCut n (prev + 1) < n :=
          lt_of_le_of_lt (dyadicCut_le_half n (prev + 1)) (by omega)
        rw [A.minCorankLength_eq_add_sum_corankGap hSync hCutLe hCutLtN]
        push_cast
        have hBinSum :
            (∑ r ∈ Finset.Ico (dyadicCut n prev) (dyadicCut n (prev + 1)), (A.corankGap r : ℚ)) ≤
              ((dyadicCut n (prev + 1) - dyadicCut n prev : ℕ) : ℚ) *
                ((3 * (2 : ℚ) ^ (prev + 1)) / (8 * (qScale : ℚ)) * (n : ℚ) ^ 2) +
              ((dyadicCut n (prev + 1) - dyadicCut n prev : ℕ) : ℚ) *
                (2 * (qScale : ℚ) * (n : ℚ)) := by
          calc (∑ r ∈ Finset.Ico (dyadicCut n prev) (dyadicCut n (prev + 1)), (A.corankGap r : ℚ))
              ≤ ∑ _r ∈ Finset.Ico (dyadicCut n prev) (dyadicCut n (prev + 1)),
                  ((3 * (2 : ℚ) ^ (prev + 1)) / (8 * (qScale : ℚ)) * (n : ℚ) ^ 2 +
                    2 * (qScale : ℚ) * (n : ℚ)) := by
                  refine Finset.sum_le_sum ?_
                  intro r hr
                  exact A.corankGap_le_on_dyadic_bin hSC hSync hqPos hSmallShort
                    (Finset.mem_Ico.mp hr).2
            _ = _ := by simp [Nat.card_Ico]
        have hWidth := dyadicCut_bin_width_rat n prev
        have hFirstNonneg :
            (0 : ℚ) ≤ (3 * (2 : ℚ) ^ (prev + 1)) / (8 * (qScale : ℚ)) * (n : ℚ) ^ 2 := by
          positivity
        have hMulFirst :
            ((dyadicCut n (prev + 1) - dyadicCut n prev : ℕ) : ℚ) *
              ((3 * (2 : ℚ) ^ (prev + 1)) / (8 * (qScale : ℚ)) * (n : ℚ) ^ 2) ≤
            ((n : ℚ) / (2 : ℚ) ^ (prev + 2) + 1) *
              ((3 * (2 : ℚ) ^ (prev + 1)) / (8 * (qScale : ℚ)) * (n : ℚ) ^ 2) :=
          mul_le_mul_of_nonneg_right hWidth hFirstNonneg
        have hCancelPow :
            ((n : ℚ) / (2 : ℚ) ^ (prev + 2) + 1) *
              ((3 * (2 : ℚ) ^ (prev + 1)) / (8 * (qScale : ℚ)) * (n : ℚ) ^ 2) =
            3 / (16 * (qScale : ℚ)) * (n : ℚ) ^ 3 +
              (3 * (2 : ℚ) ^ (prev + 1)) / (8 * (qScale : ℚ)) * (n : ℚ) ^ 2 := by
          have hPow : (2 : ℚ) ^ (prev + 2) = 2 * (2 : ℚ) ^ (prev + 1) := by ring
          have hPNe : (2 : ℚ) ^ (prev + 1) ≠ 0 := by positivity
          have hQNe : (qScale : ℚ) ≠ 0 := by positivity
          rw [hPow]
          field_simp [hPNe, hQNe]
          ring
        have hSubCast :
            ((dyadicCut n (prev + 1) - dyadicCut n prev : ℕ) : ℚ) =
              (dyadicCut n (prev + 1) : ℚ) - (dyadicCut n prev : ℚ) :=
          Nat.cast_sub hCutLe
        have hLinDiff :
            ((dyadicCut n (prev + 1) - dyadicCut n prev : ℕ) : ℚ) *
              (2 * (qScale : ℚ) * (n : ℚ)) =
            2 * (qScale : ℚ) * (n : ℚ) * (dyadicCut n (prev + 1) : ℚ) -
              2 * (qScale : ℚ) * (n : ℚ) * (dyadicCut n prev : ℚ) := by
          rw [hSubCast]
          ring
        have hGeomStep :
            (3 * ((2 : ℚ) ^ (prev + 1) - 2)) / (8 * (qScale : ℚ)) * (n : ℚ) ^ 2 +
              (3 * (2 : ℚ) ^ (prev + 1)) / (8 * (qScale : ℚ)) * (n : ℚ) ^ 2 =
            (3 * ((2 : ℚ) ^ (prev + 1 + 1) - 2)) / (8 * (qScale : ℚ)) * (n : ℚ) ^ 2 := by
          have hPow : (2 : ℚ) ^ (prev + 1 + 1) = 2 * (2 : ℚ) ^ (prev + 1) := by ring
          have hQNe : (qScale : ℚ) ≠ 0 := by positivity
          rw [hPow]
          field_simp [hQNe]
          ring
        have hStepMain :
            (3 * (prev : ℚ)) / (16 * (qScale : ℚ)) * (n : ℚ) ^ 3 +
              3 / (16 * (qScale : ℚ)) * (n : ℚ) ^ 3 =
            (3 * ((prev : ℚ) + 1)) / (16 * (qScale : ℚ)) * (n : ℚ) ^ 3 := by ring
        linarith
  -- Combine `hPrefixBins numBins` with Pin–Frankl on `[dyadicCut n numBins, n / 2)`.
  have hAtBins := hPrefixBins numBins
  have hCutLeHalf : dyadicCut n numBins ≤ n / 2 := dyadicCut_le_half n numBins
  have hHalfLtN : n / 2 < n := by omega
  rw [A.minCorankLength_eq_add_sum_corankGap hSync hCutLeHalf hHalfLtN]
  push_cast
  -- On `r < n / 2` (`n ≥ 4`), `(r + 2).choose 2 ≤ n^2 / 8 + 2 * n`.
  have hTailGap : ∀ r ∈ Finset.Ico (dyadicCut n numBins) (n / 2),
      (A.corankGap r : ℚ) ≤ (n : ℚ) ^ 2 / 8 + 2 * (n : ℚ) := by
    intro r hr
    have hrLtHalf : r < n / 2 := (Finset.mem_Ico.mp hr).2
    have hPFNat := A.corankGap_le_choose_add_two hSync (by omega : r + 1 < n)
    have hTwoChoose := two_mul_choose_two (r + 2)
    have hSub : r + 2 - 1 = r + 1 := by omega
    rw [hSub] at hTwoChoose
    have hTwoGapNat : 2 * A.corankGap r ≤ (r + 2) * (r + 1) := by omega
    have hTwoGapRat : 2 * (A.corankGap r : ℚ) ≤ ((r : ℚ) + 2) * ((r : ℚ) + 1) := by
      exact_mod_cast hTwoGapNat
    have hTwoRLe : 2 * (r : ℚ) + 2 ≤ (n : ℚ) := by
      have : 2 * r + 2 ≤ n := by omega
      exact_mod_cast this
    have hNGeFourRat : (4 : ℚ) ≤ (n : ℚ) := by exact_mod_cast hnGeFour
    nlinarith
  have hTailSum :
      (∑ r ∈ Finset.Ico (dyadicCut n numBins) (n / 2), (A.corankGap r : ℚ)) ≤
        ((n / 2 - dyadicCut n numBins : ℕ) : ℚ) * ((n : ℚ) ^ 2 / 8 + 2 * (n : ℚ)) := by
    calc (∑ r ∈ Finset.Ico (dyadicCut n numBins) (n / 2), (A.corankGap r : ℚ))
        ≤ ∑ _r ∈ Finset.Ico (dyadicCut n numBins) (n / 2),
            ((n : ℚ) ^ 2 / 8 + 2 * (n : ℚ)) :=
          Finset.sum_le_sum hTailGap
      _ = _ := by simp [Nat.card_Ico]; ring
  have hTailWidth := dyadicCut_tail_width_rat n numBins
  have hTailFactorNonneg : (0 : ℚ) ≤ (n : ℚ) ^ 2 / 8 + 2 * (n : ℚ) := by positivity
  have hTailProd :
      ((n / 2 - dyadicCut n numBins : ℕ) : ℚ) * ((n : ℚ) ^ 2 / 8 + 2 * (n : ℚ)) ≤
        ((n : ℚ) / (2 : ℚ) ^ (numBins + 1) + 1) * ((n : ℚ) ^ 2 / 8 + 2 * (n : ℚ)) :=
    mul_le_mul_of_nonneg_right hTailWidth hTailFactorNonneg
  have hCutRatLeN : (dyadicCut n numBins : ℚ) ≤ (n : ℚ) := by
    have : dyadicCut n numBins ≤ n := hCutLeHalf.trans (Nat.div_le_self n 2)
    exact_mod_cast this
  have hQGeOne : (1 : ℚ) ≤ (qScale : ℚ) := by exact_mod_cast hqPos
  have hGeomQuadLe :
      (3 * ((2 : ℚ) ^ (numBins + 1) - 2)) / (8 * (qScale : ℚ)) ≤ (2 : ℚ) ^ (numBins + 1) := by
    have hEightQGe : (8 : ℚ) ≤ 8 * (qScale : ℚ) := by linarith
    rw [div_le_iff₀ (by positivity)]
    have hPowNonneg : (0 : ℚ) ≤ (2 : ℚ) ^ (numBins + 1) := by positivity
    nlinarith
  have hQuadGeomTerm :
      (3 * ((2 : ℚ) ^ (numBins + 1) - 2)) / (8 * (qScale : ℚ)) * (n : ℚ) ^ 2 ≤
        (2 : ℚ) ^ (numBins + 1) * (n : ℚ) ^ 2 :=
    mul_le_mul_of_nonneg_right hGeomQuadLe (sq_nonneg _)
  have hQuadLinearTerm :
      2 * (qScale : ℚ) * (n : ℚ) * (dyadicCut n numBins : ℚ) ≤
        2 * (qScale : ℚ) * (n : ℚ) ^ 2 := by
    have hNonneg : (0 : ℚ) ≤ 2 * (qScale : ℚ) * (n : ℚ) := by positivity
    nlinarith
  have hTailExpand :
      ((n : ℚ) / (2 : ℚ) ^ (numBins + 1) + 1) * ((n : ℚ) ^ 2 / 8 + 2 * (n : ℚ)) ≤
        (1 / (8 * (2 : ℚ) ^ (numBins + 1))) * (n : ℚ) ^ 3 + 4 * (n : ℚ) ^ 2 := by
    have hPowGeOne : (1 : ℚ) ≤ (2 : ℚ) ^ (numBins + 1) := by
      have : 1 ≤ 2 ^ (numBins + 1) := Nat.one_le_two_pow
      exact_mod_cast this
    have hDivLeN : (n : ℚ) / (2 : ℚ) ^ (numBins + 1) ≤ (n : ℚ) := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith [ (by positivity : (0 : ℚ) ≤ (n : ℚ)) ]
    have hNGeFourRat : (4 : ℚ) ≤ (n : ℚ) := by exact_mod_cast hnGeFour
    have hSplitEq :
        ((n : ℚ) / (2 : ℚ) ^ (numBins + 1) + 1) * ((n : ℚ) ^ 2 / 8 + 2 * (n : ℚ)) =
          (1 / (8 * (2 : ℚ) ^ (numBins + 1))) * (n : ℚ) ^ 3 +
            (n : ℚ) ^ 2 / 8 + 2 * (n : ℚ) * ((n : ℚ) / (2 : ℚ) ^ (numBins + 1)) +
            2 * (n : ℚ) := by
      have hPNe : (2 : ℚ) ^ (numBins + 1) ≠ 0 := by positivity
      field_simp [hPNe]
      ring
    rw [hSplitEq]
    nlinarith
  linarith

end DyadicPrefix

/-! ### Complement degree bound, whole-block transport, and singularity-free block cap -/

section BlockCap

variable {Q α : Type*} [Fintype Q] [DecidableEq Q]

/-- Block-cover set `Cov_{v, time}(center)`: image elements `rep ∈ Q · v` whose entire preimage
fiber `rep v⁻¹` is contained in `mergeNeighbors time center`. -/
noncomputable def Automaton.blockCovers (A : Automaton Q α) (v : List α) (time : ℕ)
    (center : Q) : Finset Q :=
  open Classical in
  (A.image Finset.univ v).filter
    (fun rep => A.preimage ({rep} : Finset Q) v ⊆ A.mergeNeighbors time center)

@[simp]
lemma Automaton.mem_blockCovers (A : Automaton Q α) {v : List α} {time : ℕ} {center rep : Q} :
    rep ∈ A.blockCovers v time center ↔
      rep ∈ A.image Finset.univ v ∧
        A.preimage ({rep} : Finset Q) v ⊆ A.mergeNeighbors time center := by
  classical
  simp [Automaton.blockCovers]

/-- Block-cover degree `K_time(center) = |Cov_{v, time}(center)|`. -/
noncomputable def Automaton.blockCoverDeg (A : Automaton Q α) (v : List α) (time : ℕ)
    (center : Q) : ℕ :=
  (A.blockCovers v time center).card

lemma Automaton.blockCovers_mono (A : Automaton Q α) (v : List α) {lowTime highTime : ℕ}
    (hLe : lowTime ≤ highTime) (center : Q) :
    A.blockCovers v lowTime center ⊆ A.blockCovers v highTime center := by
  intro rep hMem
  rw [A.mem_blockCovers] at hMem ⊢
  exact ⟨hMem.1, hMem.2.trans (A.mergeNeighbors_mono hLe center)⟩

lemma Automaton.blockCoverDeg_mono (A : Automaton Q α) (v : List α) {lowTime highTime : ℕ}
    (hLe : lowTime ≤ highTime) (center : Q) :
    A.blockCoverDeg v lowTime center ≤ A.blockCoverDeg v highTime center :=
  Finset.card_le_card (A.blockCovers_mono v hLe center)

lemma Automaton.blockCoverDeg_le_card (A : Automaton Q α) (v : List α) (time : ℕ) (center : Q) :
    A.blockCoverDeg v time center ≤ Fintype.card Q := by
  simpa [Automaton.blockCoverDeg] using Finset.card_le_univ (A.blockCovers v time center)

/-- Maximum block-cover degree `K_time = max_{x ∈ Q} K_time(x)`. -/
noncomputable def Automaton.maxBlockCoverDeg [Nonempty Q] (A : Automaton Q α) (v : List α)
    (time : ℕ) : ℕ :=
  (Finset.univ.image (A.blockCoverDeg v time)).max' (Finset.univ_nonempty.image _)

lemma Automaton.blockCoverDeg_le_maxBlockCoverDeg [Nonempty Q] (A : Automaton Q α)
    (v : List α) (time : ℕ) (q : Q) :
    A.blockCoverDeg v time q ≤ A.maxBlockCoverDeg v time :=
  Finset.le_max' _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ q))

lemma Automaton.exists_state_maxBlockCoverDeg [Nonempty Q] (A : Automaton Q α)
    (v : List α) (time : ℕ) :
    ∃ q : Q, A.blockCoverDeg v time q = A.maxBlockCoverDeg v time := by
  have hMem := Finset.max'_mem (Finset.univ.image (A.blockCoverDeg v time))
    (Finset.univ_nonempty.image _)
  rcases Finset.mem_image.mp hMem with ⟨q, -, hEq⟩
  exact ⟨q, hEq⟩

lemma Automaton.maxBlockCoverDeg_mono [Nonempty Q] (A : Automaton Q α) (v : List α)
    {lowTime highTime : ℕ} (hLe : lowTime ≤ highTime) :
    A.maxBlockCoverDeg v lowTime ≤ A.maxBlockCoverDeg v highTime := by
  rcases A.exists_state_maxBlockCoverDeg v lowTime with ⟨q, hEq⟩
  rw [← hEq]
  exact (A.blockCoverDeg_mono v hLe q).trans (A.blockCoverDeg_le_maxBlockCoverDeg v highTime q)

lemma Automaton.maxBlockCoverDeg_le_card [Nonempty Q] (A : Automaton Q α) (v : List α)
    (time : ℕ) :
    A.maxBlockCoverDeg v time ≤ Fintype.card Q := by
  rcases A.exists_state_maxBlockCoverDeg v time with ⟨q, hEq⟩
  rw [← hEq]
  exact A.blockCoverDeg_le_card v time q

/-- **Complement degree bound** (Borisov, November 2026, `hexagon:2611.00932v1`):
for every DFA `A`, every word `v` of corank `C = card Q - card (Q · v)`, every `time`, and
every state `center`, `mergeDeg time center ≤ C + blockCoverDeg v time center`. -/
theorem Automaton.mergeDeg_le_corank_add_blockCoverDeg (A : Automaton Q α)
    (v : List α) (time : ℕ) (center : Q) :
    A.mergeDeg time center ≤
      (Fintype.card Q - (A.image Finset.univ v).card) + A.blockCoverDeg v time center := by
  set img := A.image Finset.univ v
  have hUncoveredSub :
      img \ A.blockCovers v time center ⊆
        A.image (Finset.univ \ A.mergeNeighbors time center) v := by
    intro rep hRep
    rcases Finset.mem_sdiff.mp hRep with ⟨hRepInImg, hRepNotCov⟩
    rw [A.mem_blockCovers] at hRepNotCov
    have hNotSub : ¬ A.preimage ({rep} : Finset Q) v ⊆ A.mergeNeighbors time center :=
      fun hSub => hRepNotCov ⟨hRepInImg, hSub⟩
    have hExistsOutside :
        ∃ src ∈ A.preimage ({rep} : Finset Q) v, src ∉ A.mergeNeighbors time center := by
      by_contra hAllIn
      apply hNotSub
      intro src hSrc
      by_contra hNotNbr
      exact hAllIn ⟨src, hSrc, hNotNbr⟩
    rcases hExistsOutside with ⟨src, hSrcPre, hSrcNotNbr⟩
    have hSrcEval : A.eval src v = rep := by
      simpa using (A.mem_preimage).mp hSrcPre
    exact A.mem_image.mpr
      ⟨src, Finset.mem_sdiff.mpr ⟨Finset.mem_univ src, hSrcNotNbr⟩, hSrcEval⟩
  have hCovSubImg : A.blockCovers v time center ⊆ img := by
    intro rep hRep
    exact ((A.mem_blockCovers).mp hRep).1
  have hCardUncov :
      img.card - A.blockCoverDeg v time center ≤ Fintype.card Q - A.mergeDeg time center := by
    have hLeftEq : (img \ A.blockCovers v time center).card =
        img.card - A.blockCoverDeg v time center := by
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hCovSubImg]
      rfl
    have hRightEq : (Finset.univ \ A.mergeNeighbors time center).card =
        Fintype.card Q - A.mergeDeg time center := by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ]
      rfl
    rw [← hLeftEq, ← hRightEq]
    exact (Finset.card_le_card hUncoveredSub).trans (A.card_image_le _ _)
  have hCovLeImg : A.blockCoverDeg v time center ≤ img.card :=
    Finset.card_le_card hCovSubImg
  have hImgLeN : img.card ≤ Fintype.card Q := by
    simpa using Finset.card_le_univ img
  have hDegLeN : A.mergeDeg time center ≤ Fintype.card Q := A.mergeDeg_le_card time center
  omega

/-- Neighborhood of `rep ∈ Q · v` in the block-join graph `Γ_time`: distinct `other ∈ Q · v`
such that every pair in `rep v⁻¹ × other v⁻¹` is adjacent in `E_time`. -/
noncomputable def Automaton.blockJoinNeighbors (A : Automaton Q α) (v : List α) (time : ℕ)
    (rep : Q) : Finset Q :=
  open Classical in
  ((A.image Finset.univ v).erase rep).filter
    (fun other =>
      ∀ a ∈ A.preimage ({rep} : Finset Q) v,
        ∀ b ∈ A.preimage ({other} : Finset Q) v,
          b ∈ A.mergeNeighbors time a)

lemma Automaton.mem_blockJoinNeighbors (A : Automaton Q α) {v : List α} {time : ℕ}
    {rep other : Q} :
    other ∈ A.blockJoinNeighbors v time rep ↔
      other ≠ rep ∧ other ∈ A.image Finset.univ v ∧
        ∀ a ∈ A.preimage ({rep} : Finset Q) v,
          ∀ b ∈ A.preimage ({other} : Finset Q) v,
            b ∈ A.mergeNeighbors time a := by
  classical
  simp [Automaton.blockJoinNeighbors, Finset.mem_erase, and_assoc]

lemma Automaton.mem_blockJoinNeighbors_symm (A : Automaton Q α) {v : List α} {time : ℕ}
    {rep other : Q} (hRepIn : rep ∈ A.image Finset.univ v)
    (hMem : other ∈ A.blockJoinNeighbors v time rep) :
    rep ∈ A.blockJoinNeighbors v time other := by
  rw [A.mem_blockJoinNeighbors] at hMem ⊢
  rcases hMem with ⟨hNe, _, hPairs⟩
  refine ⟨hNe.symm, hRepIn, ?_⟩
  intro b hb a ha
  exact (A.mem_mergeNeighbors_symm).mp (hPairs a ha b hb)

lemma Automaton.blockJoinDeg_le_maxBlockCoverDeg [Nonempty Q] (A : Automaton Q α)
    (v : List α) (time : ℕ) {rep : Q} (hRep : rep ∈ A.image Finset.univ v) :
    (A.blockJoinNeighbors v time rep).card ≤ A.maxBlockCoverDeg v time := by
  rcases A.mem_image.mp hRep with ⟨src, -, hSrcEval⟩
  have hSub : A.blockJoinNeighbors v time rep ⊆ A.blockCovers v time src := by
    intro other hOther
    rw [A.mem_blockJoinNeighbors] at hOther
    rw [A.mem_blockCovers]
    refine ⟨hOther.2.1, ?_⟩
    intro b hb
    have hSrcPre : src ∈ A.preimage ({rep} : Finset Q) v := by
      simpa using hSrcEval
    exact hOther.2.2 src hSrcPre b hb
  exact (Finset.card_le_card hSub).trans (A.blockCoverDeg_le_maxBlockCoverDeg v time src)

/-- **Whole-block transport** (Borisov, November 2026, `hexagon:2611.00932v1`):
for any strongly connected DFA `A`, word `v`, time `time`, and `baseRep ∈ Q · v`,
`maxBlockCoverDeg v time ≤ (blockJoinNeighbors v (time + |v| + n - 1) baseRep).card + a₀`,
where `a₀ = D(2 |v| + n - 1) - corank(v)`. -/
lemma Automaton.maxBlockCoverDeg_le_blockJoinDeg_add [Nonempty Q]
    (A : Automaton Q α) (hSC : A.IsStronglyConnected) (v : List α) (time : ℕ)
    {baseRep : Q} (_hBaseRep : baseRep ∈ A.image Finset.univ v) :
    A.maxBlockCoverDeg v time ≤
      (A.blockJoinNeighbors v (time + (v.length + (Fintype.card Q - 1))) baseRep).card +
        (A.maxCorankAtLength (2 * v.length + (Fintype.card Q - 1)) -
          (Fintype.card Q - (A.image Finset.univ v).card)) := by
  set n := Fintype.card Q
  set img := A.image Finset.univ v
  set blockStep := v.length + (n - 1)
  rcases A.exists_state_maxBlockCoverDeg v time with ⟨peakState, hPeakEq⟩
  rcases A.exists_word_le_pred_card hSC baseRep peakState with
    ⟨bridge, hBridgeLen, hBridgeEval⟩
  let tripleWord := v ++ bridge ++ v
  let tripleImg := A.image Finset.univ tripleWord
  have hTripleSubImg : tripleImg ⊆ img := by
    dsimp [tripleImg, tripleWord, img]
    exact A.image_univ_append_subset (v ++ bridge) v
  have hTripleLen : tripleWord.length ≤ 2 * v.length + (n - 1) := by
    dsimp [tripleWord]
    rw [List.length_append, List.length_append]
    omega
  have hTripleDiffLe :
      (img \ tripleImg).card ≤
        A.maxCorankAtLength (2 * v.length + (n - 1)) - (n - img.card) := by
    have hDiffEq : (img \ tripleImg).card = img.card - tripleImg.card := by
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hTripleSubImg]
    have hTripleCorank : n - tripleImg.card ≤ A.maxCorankAtLength (2 * v.length + (n - 1)) :=
      A.corank_le_maxCorankAtLength hTripleLen
    have hTripleLeImg : tripleImg.card ≤ img.card := Finset.card_le_card hTripleSubImg
    have hImgLeN : img.card ≤ n := by simpa using Finset.card_le_univ img
    omega
  have hInterSub :
      A.blockCovers v time peakState ∩ tripleImg ⊆
        A.image (A.blockJoinNeighbors v (time + blockStep) baseRep) (bridge ++ v) := by
    intro targetRep hTarget
    rcases Finset.mem_inter.mp hTarget with ⟨hTargetCov, hTargetTriple⟩
    rcases A.mem_image.mp hTargetTriple with ⟨origin, -, hOriginEval⟩
    let midRep := A.eval origin v
    have hMidInImg : midRep ∈ img := A.mem_image.mpr ⟨origin, Finset.mem_univ _, rfl⟩
    have hMidMapsToTarget : A.eval midRep (bridge ++ v) = targetRep := by
      dsimp [midRep]
      rw [← A.eval_append, ← List.append_assoc]
      exact hOriginEval
    refine A.mem_image.mpr ⟨midRep, ?_, hMidMapsToTarget⟩
    rw [A.mem_blockCovers] at hTargetCov
    have hMidBridgePre : A.eval midRep bridge ∈ A.preimage ({targetRep} : Finset Q) v := by
      rw [A.mem_preimage, Finset.mem_singleton, ← A.eval_append]
      exact hMidMapsToTarget
    have hMidBridgeNbr : A.eval midRep bridge ∈ A.mergeNeighbors time peakState :=
      hTargetCov.2 hMidBridgePre
    rw [A.mem_mergeNeighbors] at hMidBridgeNbr
    rcases hMidBridgeNbr with ⟨hBridgeNePeak, mergeRest, hMergeRestLen, hMergeRestEq⟩
    have hMidNeBase : midRep ≠ baseRep :=
      fun hEq => hBridgeNePeak (hEq ▸ hBridgeEval).symm
    rw [A.mem_blockJoinNeighbors]
    refine ⟨hMidNeBase, hMidInImg, ?_⟩
    intro a haPre b hbPre
    have haEval : A.eval a v = baseRep := by simpa using (A.mem_preimage).mp haPre
    have hbEval : A.eval b v = midRep := by simpa using (A.mem_preimage).mp hbPre
    have haNeB : a ≠ b := fun hEq => hMidNeBase (hbEval.symm.trans (hEq ▸ haEval))
    rw [A.mem_mergeNeighbors]
    refine ⟨haNeB, v ++ bridge ++ mergeRest, ?_, ?_⟩
    · rw [List.length_append, List.length_append]
      dsimp [blockStep]
      omega
    · simp only [A.eval_append]
      rw [haEval, hbEval, hBridgeEval, hMergeRestEq]
  set covSet := A.blockCovers v time peakState
  have hSplitCov : covSet.card = (covSet ∩ tripleImg).card + (covSet \ tripleImg).card :=
    (Finset.card_inter_add_card_sdiff covSet tripleImg).symm
  have hInterCardLe :
      (covSet ∩ tripleImg).card ≤
        (A.blockJoinNeighbors v (time + blockStep) baseRep).card :=
    (Finset.card_le_card hInterSub).trans (A.card_image_le _ _)
  have hCovSubImg : covSet ⊆ img := fun r hr => ((A.mem_blockCovers).mp hr).1
  have hSdiffCardLe : (covSet \ tripleImg).card ≤ (img \ tripleImg).card :=
    Finset.card_le_card (Finset.sdiff_subset_sdiff hCovSubImg (Finset.Subset.refl _))
  rw [← hPeakEq]
  change covSet.card ≤ _
  omega

/-- Calm-time consequence of whole-block transport. -/
lemma Automaton.exists_calm_block_time [Nonempty Q]
    (A : Automaton Q α) (hSC : A.IsStronglyConnected) (v : List α)
    {steps topTime : ℕ} (hStepsPos : 1 ≤ steps)
    (hTopGe : (steps + 1) * (v.length + (Fintype.card Q - 1)) ≤ topTime) :
    ∃ calmTime ≤ topTime,
      topTime ≤ calmTime + steps * (v.length + (Fintype.card Q - 1)) ∧
      v.length + (Fintype.card Q - 1) ≤ calmTime ∧
      ∀ baseRep ∈ A.image Finset.univ v,
        A.maxBlockCoverDeg v calmTime ≤
          (A.blockJoinNeighbors v calmTime baseRep).card +
            ((A.maxCorankAtLength (2 * v.length + (Fintype.card Q - 1)) -
              (Fintype.card Q - (A.image Finset.univ v).card)) +
              Fintype.card Q / steps) := by
  set n := Fintype.card Q
  set blockStep := v.length + (n - 1)
  have hStepsMulAdd : steps * blockStep + blockStep = (steps + 1) * blockStep := by ring
  set start := topTime - steps * blockStep
  have hStartGe : blockStep ≤ start := by omega
  rcases exists_calm_step
    (seq := A.maxBlockCoverDeg v)
    (cap := n)
    (fun k => A.maxBlockCoverDeg_mono v (Nat.le_succ k))
    (fun k => A.maxBlockCoverDeg_le_card v k)
    hStepsPos start blockStep with ⟨idx, hIdxLt, hCalmDiff⟩
  let calmTime := start + (idx + 1) * blockStep
  have hPrevEq : calmTime = (start + idx * blockStep) + blockStep := by
    dsimp [calmTime]
    ring
  have hIdxSuccLe : (idx + 1) * blockStep ≤ steps * blockStep :=
    Nat.mul_le_mul_right blockStep (by omega)
  have hBlockLeIdxSucc : blockStep ≤ (idx + 1) * blockStep := by
    simpa using Nat.mul_le_mul_right blockStep (by omega : 1 ≤ idx + 1)
  refine ⟨calmTime, by dsimp [calmTime]; omega, by dsimp [calmTime]; omega,
    by dsimp [calmTime]; omega, ?_⟩
  intro baseRep hBaseRep
  have hTrans := A.maxBlockCoverDeg_le_blockJoinDeg_add hSC v (start + idx * blockStep) hBaseRep
  rw [← hPrevEq] at hTrans
  change A.maxBlockCoverDeg v (start + idx * blockStep) ≤
    (A.blockJoinNeighbors v calmTime baseRep).card +
      (A.maxCorankAtLength (2 * v.length + (n - 1)) - (n - (A.image Finset.univ v).card))
    at hTrans
  change A.maxBlockCoverDeg v calmTime - A.maxBlockCoverDeg v (start + idx * blockStep) ≤
    n / steps at hCalmDiff
  have hMono := A.maxBlockCoverDeg_mono v
    (show start + idx * blockStep ≤ calmTime by rw [hPrevEq]; omega)
  omega

/-- **Singularity-free block compression cap** (Borisov, November 2026, `hexagon:2611.00932v1`,
`doi:10.5281/zenodo.24463928`): for any strongly connected synchronizing DFA `A`
on `n` states, any word `v` of corank `C = n - |Q · v|`, and any `r, steps` with `r + 1 < n`,
`1 ≤ steps`, and `n - C < 2 (n - r)`,
`δ(r) ≤ min(C^2, n C / 2) + (n / 2 + min(C, n / 2)) * ((n - r) * η₀) / (2 (n - r) - (n - C)) + Ω`,
where `Ω = (steps + 1) (|v| + n - 1) + 1` and `η₀ = (D(2 |v| + n - 1) - C) + ⌊n / steps⌋`. -/
theorem Automaton.corankGap_le_singularityFree_cap_rat [Nonempty Q]
    (A : Automaton Q α) (hSC : A.IsStronglyConnected) (hSync : A.IsSynchronizing)
    (v : List α) {r steps : ℕ}
    (hrLt : r + 1 < Fintype.card Q) (hStepsPos : 1 ≤ steps)
    (hDenPosNat : Fintype.card Q - (Fintype.card Q - (A.image Finset.univ v).card) <
      2 * (Fintype.card Q - r)) :
    let n := Fintype.card Q
    let corank := n - (A.image Finset.univ v).card
    let remRank := n - r
    let blockStep := v.length + (n - 1)
    let omegaCost := (steps + 1) * blockStep + 1
    let eta := (A.maxCorankAtLength (2 * v.length + (n - 1)) - corank) + n / steps
    (A.corankGap r : ℚ) ≤
      min ((corank : ℚ) ^ 2) (((n : ℚ) * (corank : ℚ)) / 2) +
        ((n : ℚ) / 2 + min (corank : ℚ) ((n : ℚ) / 2)) *
          (((remRank : ℚ) * (eta : ℚ)) /
            ((2 * remRank - (n - corank) : ℕ) : ℚ)) +
        (omegaCost : ℚ) := by
  dsimp only
  set n := Fintype.card Q
  set corank := n - (A.image Finset.univ v).card
  set remRank := n - r
  set blockStep := v.length + (n - 1)
  set omegaCost := (steps + 1) * blockStep + 1
  set eta := (A.maxCorankAtLength (2 * v.length + (n - 1)) - corank) + n / steps
  have hMainTermsNonneg :
      (0 : ℚ) ≤
        min ((corank : ℚ) ^ 2) (((n : ℚ) * (corank : ℚ)) / 2) +
          ((n : ℚ) / 2 + min (corank : ℚ) ((n : ℚ) / 2)) *
            (((remRank : ℚ) * (eta : ℚ)) /
              ((2 * remRank - (n - corank) : ℕ) : ℚ)) := by
    have hMinOne : (0 : ℚ) ≤ min ((corank : ℚ) ^ 2) (((n : ℚ) * (corank : ℚ)) / 2) :=
      le_min (sq_nonneg _) (by positivity)
    have hMinTwo : (0 : ℚ) ≤ min (corank : ℚ) ((n : ℚ) / 2) :=
      le_min (by positivity) (by positivity)
    positivity
  by_cases hTriv : A.corankGap r ≤ omegaCost
  · have hCast : (A.corankGap r : ℚ) ≤ (omegaCost : ℚ) := by exact_mod_cast hTriv
    linarith
  have hLargeGap : omegaCost < A.corankGap r := not_le.mp hTriv
  set topTime := A.corankGap r - 1
  have hTopGe : (steps + 1) * blockStep ≤ topTime := by omega
  rcases A.exists_calm_block_time hSC v hStepsPos hTopGe with
    ⟨calmTime, hCalmLeTop, hTopLeCalmAdd, hBlockStepLeCalm, hCalmBlockIneq⟩
  have hCalmLtGap : calmTime < A.corankGap r := by omega
  have hVLenLeCalm : v.length ≤ calmTime := by omega
  rcases A.exists_mergeIndependent_of_lt_corankGap hSync hrLt hCalmLtGap with
    ⟨indepSet, hIndepCard, hIndep⟩
  have hTwoCalmLeSum : 2 * calmTime ≤ ∑ x : Q, A.mergeDeg calmTime x :=
    A.two_mul_time_le_sum_mergeDeg hSync hrLt hCalmLtGap
  -- Step A: `v` acts injectively on `indepSet`, giving an independent set `indepImg` of size
  -- `remRank` in `Γ_calmTime`, which bounds `K_calmTime ≤ remRank * eta / (2 * remRank - (n - C))`.
  set img := A.image Finset.univ v
  have hImgLeN : img.card ≤ n := by simpa using Finset.card_le_univ img
  have hNSubCorank : n - corank = img.card := Nat.sub_sub_self hImgLeN
  have hInjOnIndep : Set.InjOn (fun x => A.eval x v) (indepSet : Set Q) := by
    intro x hx y hy hEq
    by_contra hNe
    have hAdj : y ∈ A.mergeNeighbors calmTime x :=
      (A.mem_mergeNeighbors).mpr ⟨hNe, v, hVLenLeCalm, hEq⟩
    exact hIndep x hx y hy hAdj
  let indepImg := A.image indepSet v
  have hIndepImgCard : indepImg.card = remRank := by
    dsimp [indepImg]
    rw [Automaton.image, Finset.card_image_of_injOn hInjOnIndep, hIndepCard]
  have hIndepImgSub : indepImg ⊆ img :=
    A.image_subset_image (Finset.subset_univ indepSet) v
  have hIndepImgGamma :
      ∀ p ∈ indepImg, A.blockJoinNeighbors v calmTime p ⊆ img \ indepImg := by
    intro p hp q hq
    have hqInImg : q ∈ img := ((A.mem_blockJoinNeighbors).mp hq).2.1
    refine Finset.mem_sdiff.mpr ⟨hqInImg, ?_⟩
    intro hqInIndepImg
    rcases A.mem_image.mp hp with ⟨x, hxIn, rfl⟩
    rcases A.mem_image.mp hqInIndepImg with ⟨y, hyIn, rfl⟩
    have hxPre : x ∈ A.preimage ({A.eval x v} : Finset Q) v := by simp
    have hyPre : y ∈ A.preimage ({A.eval y v} : Finset Q) v := by simp
    have hXYAdj := ((A.mem_blockJoinNeighbors).mp hq).2.2 x hxPre y hyPre
    exact hIndep x hxIn y hyIn hXYAdj
  -- Double-count `Γ_calmTime`-edges between `indepImg` and `img \ indepImg`.
  have hGammaDoubleCount :
      ∑ p ∈ indepImg, (A.blockJoinNeighbors v calmTime p).card ≤
        ∑ q ∈ img \ indepImg, (A.blockJoinNeighbors v calmTime q).card := by
    classical
    have hSubInter : ∀ p ∈ indepImg,
        (A.blockJoinNeighbors v calmTime p).card =
          ∑ q ∈ img \ indepImg, if q ∈ A.blockJoinNeighbors v calmTime p then 1 else 0 := by
      intro p hp
      rw [← Finset.sum_filter]
      have hFilterEq :
          (img \ indepImg).filter (fun q => q ∈ A.blockJoinNeighbors v calmTime p) =
            A.blockJoinNeighbors v calmTime p := by
        rw [Finset.filter_mem_eq_inter, Finset.inter_comm,
          Finset.inter_eq_left.mpr (hIndepImgGamma p hp)]
      rw [hFilterEq, Finset.card_eq_sum_ones]
    rw [Finset.sum_congr rfl hSubInter, Finset.sum_comm]
    refine Finset.sum_le_sum ?_
    intro q hq
    have hSymmLe :
        (∑ p ∈ indepImg, if q ∈ A.blockJoinNeighbors v calmTime p then (1 : ℕ) else 0) ≤
          (∑ p ∈ indepImg, if p ∈ A.blockJoinNeighbors v calmTime q then (1 : ℕ) else 0) := by
      refine Finset.sum_le_sum ?_
      intro p hp
      by_cases hIn : q ∈ A.blockJoinNeighbors v calmTime p
      · have hRev := A.mem_blockJoinNeighbors_symm (hIndepImgSub hp) hIn
        simp [hIn, hRev]
      · simp [hIn]
    refine hSymmLe.trans ?_
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, ← Finset.card_eq_sum_ones]
    exact Finset.card_le_card Finset.inter_subset_right
  set kVal := A.maxBlockCoverDeg v calmTime
  have hGammaLower :
      remRank * kVal ≤
        ∑ p ∈ indepImg, (A.blockJoinNeighbors v calmTime p).card + remRank * eta := by
    have hPoint : ∀ p ∈ indepImg,
        kVal ≤ (A.blockJoinNeighbors v calmTime p).card + eta :=
      fun p hp => hCalmBlockIneq p (hIndepImgSub hp)
    calc remRank * kVal
        = ∑ _p ∈ indepImg, kVal := by simp [hIndepImgCard]
      _ ≤ ∑ p ∈ indepImg, ((A.blockJoinNeighbors v calmTime p).card + eta) :=
          Finset.sum_le_sum hPoint
      _ = ∑ p ∈ indepImg, (A.blockJoinNeighbors v calmTime p).card + remRank * eta := by
          rw [Finset.sum_add_distrib]
          simp [hIndepImgCard]
  have hGammaUpper :
      ∑ q ∈ img \ indepImg, (A.blockJoinNeighbors v calmTime q).card ≤
        (img.card - remRank) * kVal := by
    have hSdiffCard : (img \ indepImg).card = img.card - remRank := by
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hIndepImgSub, hIndepImgCard]
    calc ∑ q ∈ img \ indepImg, (A.blockJoinNeighbors v calmTime q).card
        ≤ ∑ _q ∈ img \ indepImg, kVal :=
          Finset.sum_le_sum (fun q hq =>
            A.blockJoinDeg_le_maxBlockCoverDeg v calmTime (Finset.mem_sdiff.mp hq).1)
      _ = (img.card - remRank) * kVal := by simp [hSdiffCard]
  have hRemLeImg : remRank ≤ img.card := by
    rw [← hIndepImgCard]
    exact Finset.card_le_card hIndepImgSub
  have hKBoundNat : (2 * remRank - (n - corank)) * kVal ≤ remRank * eta := by
    have hComb : remRank * kVal ≤ (img.card - remRank) * kVal + remRank * eta := by
      linarith
    have hRearr : (2 * remRank - img.card) * kVal + (img.card - remRank) * kVal =
        remRank * kVal := by
      rw [← Nat.add_mul]
      have hSubAdd : (2 * remRank - img.card) + (img.card - remRank) = remRank := by omega
      rw [hSubAdd]
    rw [hNSubCorank]
    linarith
  have hKBoundRat :
      (kVal : ℚ) ≤ ((remRank : ℚ) * (eta : ℚ)) / ((2 * remRank - (n - corank) : ℕ) : ℚ) := by
    have hDenPosRat : (0 : ℚ) < ((2 * remRank - (n - corank) : ℕ) : ℚ) := by
      have : 0 < 2 * remRank - (n - corank) := by omega
      exact_mod_cast this
    rw [le_div_iff₀ hDenPosRat]
    have hCast : (((2 * remRank - (n - corank)) * kVal : ℕ) : ℚ) ≤ ((remRank * eta : ℕ) : ℚ) := by
      exact_mod_cast hKBoundNat
    push_cast at hCast
    linarith
  -- Step B: Partition `Q` into `singletonFibers v` and `univ \ singletonFibers v`.
  let singSet := A.singletonFibers v
  let nonSingSet := Finset.univ \ singSet
  have hNonSingLeMin : nonSingSet.card ≤ min (2 * corank) n := by
    refine le_min ?_ ?_
    · exact A.card_compl_singletonFibers_le_two_mul v
    · simpa using Finset.card_le_univ nonSingSet
  -- On `singSet`, swapping summation injects `singSet ∩ mergeNeighbors calmTime y` into
  -- `blockCovers v calmTime y`.
  have hSingSumLe : ∑ x ∈ singSet, A.mergeDeg calmTime x ≤ n * kVal := by
    classical
    have hSwap :
        ∑ x ∈ singSet, A.mergeDeg calmTime x =
          ∑ y : Q, (singSet ∩ A.mergeNeighbors calmTime y).card := by
      simp only [Automaton.mergeDeg, Finset.card_eq_sum_ones]
      have hLeft : ∀ x ∈ singSet,
          ∑ y ∈ A.mergeNeighbors calmTime x, (1 : ℕ) =
            ∑ y : Q, if y ∈ A.mergeNeighbors calmTime x then 1 else 0 := by
        intro x _
        rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
      have hRight : ∀ y ∈ (Finset.univ : Finset Q),
          ∑ x ∈ singSet ∩ A.mergeNeighbors calmTime y, (1 : ℕ) =
            ∑ x ∈ singSet, if x ∈ A.mergeNeighbors calmTime y then 1 else 0 := by
        intro y _
        rw [← Finset.filter_mem_eq_inter, Finset.sum_filter]
      rw [Finset.sum_congr rfl hLeft, Finset.sum_comm, Finset.sum_congr rfl hRight]
      refine Finset.sum_congr rfl (fun y _ => Finset.sum_congr rfl (fun x _ => ?_))
      by_cases hAdj : y ∈ A.mergeNeighbors calmTime x
      · have hRev := (A.mem_mergeNeighbors_symm).mp hAdj
        simp [hAdj, hRev]
      · have hRev : x ∉ A.mergeNeighbors calmTime y :=
          fun hR => hAdj ((A.mem_mergeNeighbors_symm).mpr hR)
        simp [hAdj, hRev]
    rw [hSwap]
    have hEachY : ∀ y : Q, (singSet ∩ A.mergeNeighbors calmTime y).card ≤ kVal := by
      intro y
      have hInjV :
          Set.InjOn (fun x => A.eval x v)
            ((singSet ∩ A.mergeNeighbors calmTime y : Finset Q) : Set Q) := by
        intro x hx z hz hEqEval
        have hxSing : x ∈ singSet := (Finset.mem_inter.mp (Finset.mem_coe.mp hx)).1
        have hFibOne :
            (Finset.univ.filter (fun p => A.eval p v = A.eval x v)).card = 1 :=
          (Finset.mem_filter.mp hxSing).2
        rcases Finset.card_eq_one.mp hFibOne with ⟨u, huEq⟩
        have hxInFib : x ∈ Finset.univ.filter (fun p => A.eval p v = A.eval x v) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ x, rfl⟩
        have hzInFib : z ∈ Finset.univ.filter (fun p => A.eval p v = A.eval x v) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ z, hEqEval.symm⟩
        rw [huEq] at hxInFib hzInFib
        exact (Finset.mem_singleton.mp hxInFib).trans (Finset.mem_singleton.mp hzInFib).symm
      have hImgSubCov :
          A.image (singSet ∩ A.mergeNeighbors calmTime y) v ⊆ A.blockCovers v calmTime y := by
        intro rep hRep
        rcases A.mem_image.mp hRep with ⟨x, hxInter, rfl⟩
        rcases Finset.mem_inter.mp hxInter with ⟨hxSing, hxNbr⟩
        rw [A.mem_blockCovers]
        refine ⟨A.mem_image.mpr ⟨x, Finset.mem_univ x, rfl⟩, ?_⟩
        intro p hpPre
        have hpEval : A.eval p v = A.eval x v := by simpa using (A.mem_preimage).mp hpPre
        have hFibOne :
            (Finset.univ.filter (fun q => A.eval q v = A.eval x v)).card = 1 :=
          (Finset.mem_filter.mp hxSing).2
        rcases Finset.card_eq_one.mp hFibOne with ⟨u, huEq⟩
        have hxInFib : x ∈ Finset.univ.filter (fun q => A.eval q v = A.eval x v) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ x, rfl⟩
        have hpInFib : p ∈ Finset.univ.filter (fun q => A.eval q v = A.eval x v) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ p, hpEval⟩
        rw [huEq] at hxInFib hpInFib
        have hpEqX : p = x :=
          (Finset.mem_singleton.mp hpInFib).trans (Finset.mem_singleton.mp hxInFib).symm
        exact hpEqX ▸ hxNbr
      have hEqImgCard :
          (A.image (singSet ∩ A.mergeNeighbors calmTime y) v).card =
            (singSet ∩ A.mergeNeighbors calmTime y).card :=
        Finset.card_image_of_injOn hInjV
      rw [← hEqImgCard]
      exact (Finset.card_le_card hImgSubCov).trans
        (A.blockCoverDeg_le_maxBlockCoverDeg v calmTime y)
    calc ∑ y : Q, (singSet ∩ A.mergeNeighbors calmTime y).card
        ≤ ∑ _y : Q, kVal := Finset.sum_le_sum (fun y _ => hEachY y)
      _ = n * kVal := by simp [n]
  -- On `nonSingSet`, apply the complement degree bound pointwise.
  have hNonSingSumLe :
      ∑ z ∈ nonSingSet, A.mergeDeg calmTime z ≤ min (2 * corank) n * (corank + kVal) := by
    calc ∑ z ∈ nonSingSet, A.mergeDeg calmTime z
        ≤ ∑ _z ∈ nonSingSet, (corank + kVal) :=
          Finset.sum_le_sum (fun z _ =>
            (A.mergeDeg_le_corank_add_blockCoverDeg v calmTime z).trans
              (Nat.add_le_add_left (A.blockCoverDeg_le_maxBlockCoverDeg v calmTime z) corank))
      _ = nonSingSet.card * (corank + kVal) := by simp
      _ ≤ min (2 * corank) n * (corank + kVal) :=
          Nat.mul_le_mul_right (corank + kVal) hNonSingLeMin
  have hTotalDegNat :
      2 * calmTime ≤ n * kVal + min (2 * corank) n * (corank + kVal) := by
    have hSplitUniv :
        ∑ x : Q, A.mergeDeg calmTime x =
          ∑ x ∈ singSet, A.mergeDeg calmTime x + ∑ z ∈ nonSingSet, A.mergeDeg calmTime z := by
      dsimp [nonSingSet]
      rw [← Finset.sum_sdiff (Finset.subset_univ singSet), add_comm]
    omega
  -- Cast to `ℚ` and simplify `min(2 C, n) / 2 = min(C, n / 2)`.
  have hTotalDegRat :
      2 * (calmTime : ℚ) ≤
        (n : ℚ) * (kVal : ℚ) +
          min (2 * (corank : ℚ)) (n : ℚ) * ((corank : ℚ) + (kVal : ℚ)) := by
    have hCast : ((2 * calmTime : ℕ) : ℚ) ≤
        ((n * kVal + min (2 * corank) n * (corank + kVal) : ℕ) : ℚ) := by
      exact_mod_cast hTotalDegNat
    push_cast [Nat.cast_min] at hCast
    linarith
  have hMinHalf :
      min (2 * (corank : ℚ)) (n : ℚ) / 2 = min (corank : ℚ) ((n : ℚ) / 2) := by
    rcases le_total (2 * (corank : ℚ)) (n : ℚ) with hLe | hGe
    · have hHalfLe : (corank : ℚ) ≤ (n : ℚ) / 2 := by linarith
      rw [min_eq_left hLe, min_eq_left hHalfLe]
      ring
    · have hHalfGe : (n : ℚ) / 2 ≤ (corank : ℚ) := by linarith
      rw [min_eq_right hGe, min_eq_right hHalfGe]
  have hMinMulCorank :
      (min (corank : ℚ) ((n : ℚ) / 2)) * (corank : ℚ) =
        min ((corank : ℚ) ^ 2) (((n : ℚ) * (corank : ℚ)) / 2) := by
    rcases le_total (corank : ℚ) ((n : ℚ) / 2) with hLe | hGe
    · have hMulLe : (corank : ℚ) ^ 2 ≤ ((n : ℚ) * (corank : ℚ)) / 2 := by
        have hCNonneg : (0 : ℚ) ≤ (corank : ℚ) := by positivity
        nlinarith
      rw [min_eq_left hLe, min_eq_left hMulLe]
      ring
    · have hMulGe : ((n : ℚ) * (corank : ℚ)) / 2 ≤ (corank : ℚ) ^ 2 := by
        have hCNonneg : (0 : ℚ) ≤ (corank : ℚ) := by positivity
        nlinarith
      rw [min_eq_right hGe, min_eq_right hMulGe]
      ring
  have hCalmCapRat :
      (calmTime : ℚ) ≤
        min ((corank : ℚ) ^ 2) (((n : ℚ) * (corank : ℚ)) / 2) +
          ((n : ℚ) / 2 + min (corank : ℚ) ((n : ℚ) / 2)) * (kVal : ℚ) := by
    have hDivTwo :
        (calmTime : ℚ) ≤
          (min (2 * (corank : ℚ)) (n : ℚ) / 2) * (corank : ℚ) +
            ((n : ℚ) / 2 + min (2 * (corank : ℚ)) (n : ℚ) / 2) * (kVal : ℚ) := by
      linarith
    rw [hMinHalf] at hDivTwo
    rw [hMinMulCorank] at hDivTwo
    exact hDivTwo
  have hFactorNonneg : (0 : ℚ) ≤ (n : ℚ) / 2 + min (corank : ℚ) ((n : ℚ) / 2) := by
    have : (0 : ℚ) ≤ min (corank : ℚ) ((n : ℚ) / 2) := le_min (by positivity) (by positivity)
    linarith
  have hSubK := mul_le_mul_of_nonneg_left hKBoundRat hFactorNonneg
  have hGapLeCalmOmega : A.corankGap r ≤ calmTime + omegaCost := by
    change topTime ≤ calmTime + steps * blockStep at hTopLeCalmAdd
    have : steps * blockStep ≤ (steps + 1) * blockStep :=
      Nat.mul_le_mul_right blockStep (Nat.le_succ steps)
    omega
  have hGapRat : (A.corankGap r : ℚ) ≤ (calmTime : ℚ) + (omegaCost : ℚ) := by
    exact_mod_cast hGapLeCalmOmega
  linarith

end BlockCap

end CernyCubicResetBound
