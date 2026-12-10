module

public import CernyCubicResetBound.ChallengeDefs
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Image
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Pigeonhole
public import Mathlib.Order.Lattice.Nat
import Mathlib.Tactic.Linarith

/-!
# Complete Deterministic Finite Automata, Sink Components, and Corank Sequences

Foundational definitions and structural lemmas for synchronizing deterministic finite
automata: word evaluation, subset image and preimage, reset words and reset threshold,
shortest paths under strong connectivity, reduction to the unique sink strongly connected
component, and the corank-length / corank-gap / generalized-corank hierarchy.
-/

@[expose] public section

namespace CernyCubicResetBound

open scoped BigOperators

namespace Automaton

section Basic

variable {Q α : Type*} (A : Automaton Q α)

@[simp]
lemma eval_nil (q : Q) : A.eval q [] = q := rfl

@[simp]
lemma eval_cons (q : Q) (sym : α) (rest : List α) :
    A.eval q (sym :: rest) = A.eval (A.step q sym) rest := rfl

@[simp]
lemma eval_append (q : Q) (firstWord secondWord : List α) :
    A.eval q (firstWord ++ secondWord) = A.eval (A.eval q firstWord) secondWord := by
  simp [eval, List.foldl_append]

@[simp]
lemma eval_singleton (q : Q) (sym : α) : A.eval q [sym] = A.step q sym := rfl

@[simp]
lemma mem_image [DecidableEq Q] {S : Finset Q} {w : List α} {dst : Q} :
    dst ∈ A.image S w ↔ ∃ src ∈ S, A.eval src w = dst :=
  Finset.mem_image

@[simp]
lemma image_nil [DecidableEq Q] (S : Finset Q) : A.image S [] = S := by
  ext q
  simp [image]

lemma image_append [DecidableEq Q] (S : Finset Q) (firstWord secondWord : List α) :
    A.image S (firstWord ++ secondWord) = A.image (A.image S firstWord) secondWord := by
  ext dst
  simp only [mem_image, eval_append]
  constructor
  · rintro ⟨src, hSrc, rfl⟩
    exact ⟨A.eval src firstWord, ⟨src, hSrc, rfl⟩, rfl⟩
  · rintro ⟨mid, ⟨src, hSrc, rfl⟩, rfl⟩
    exact ⟨src, hSrc, rfl⟩

lemma image_subset_image [DecidableEq Q] {S T : Finset Q} (hSub : S ⊆ T) (w : List α) :
    A.image S w ⊆ A.image T w :=
  Finset.image_subset_image hSub

lemma card_image_le [DecidableEq Q] (S : Finset Q) (w : List α) :
    (A.image S w).card ≤ S.card :=
  Finset.card_image_le

lemma image_univ_append_subset [Fintype Q] [DecidableEq Q] (firstWord secondWord : List α) :
    A.image Finset.univ (firstWord ++ secondWord) ⊆ A.image Finset.univ secondWord := by
  rw [image_append]
  exact A.image_subset_image (Finset.subset_univ _) secondWord

/-- Preimage of a finite state set `S` under `w`. -/
def preimage [Fintype Q] [DecidableEq Q] (S : Finset Q) (w : List α) : Finset Q :=
  Finset.univ.filter (fun q => A.eval q w ∈ S)

@[simp]
lemma mem_preimage [Fintype Q] [DecidableEq Q] {S : Finset Q} {w : List α} {q : Q} :
    q ∈ A.preimage S w ↔ A.eval q w ∈ S := by
  simp [preimage]

lemma inter_image_univ_subset_image_preimage [Fintype Q] [DecidableEq Q]
    (S : Finset Q) (w : List α) :
    S ∩ A.image Finset.univ w ⊆ A.image (A.preimage S w) w := by
  intro dst hDst
  rcases Finset.mem_inter.mp hDst with ⟨hInS, hInImg⟩
  rcases A.mem_image.mp hInImg with ⟨src, -, rfl⟩
  exact A.mem_image.mpr ⟨src, A.mem_preimage.mpr hInS, rfl⟩

lemma card_inter_image_univ_le_card_preimage [Fintype Q] [DecidableEq Q]
    (S : Finset Q) (w : List α) :
    (S ∩ A.image Finset.univ w).card ≤ (A.preimage S w).card :=
  (Finset.card_le_card (A.inter_image_univ_subset_image_preimage S w)).trans
    (A.card_image_le _ _)

end Basic

section FiniteState

variable {Q α : Type*} [Fintype Q] [DecidableEq Q] (A : Automaton Q α)

omit [Fintype Q] in
lemma image_nonempty {S : Finset Q} (hNonempty : S.Nonempty) (w : List α) :
    (A.image S w).Nonempty :=
  hNonempty.image _

lemma isResetWord_iff_card_image_univ_le_one [Nonempty Q] (w : List α) :
    A.IsResetWord w ↔ (A.image Finset.univ w).card ≤ 1 := by
  constructor
  · rintro ⟨target, hTarget⟩
    have hSub : A.image Finset.univ w ⊆ {target} := by
      intro dst hDst
      rcases A.mem_image.mp hDst with ⟨src, -, rfl⟩
      simp [hTarget src]
    exact (Finset.card_le_card hSub).trans (by simp)
  · intro hCard
    have hNonempty : (A.image Finset.univ w).Nonempty :=
      A.image_nonempty Finset.univ_nonempty w
    have hEqOne : (A.image Finset.univ w).card = 1 :=
      Nat.le_antisymm hCard (Finset.Nonempty.card_pos hNonempty)
    rcases Finset.card_eq_one.mp hEqOne with ⟨target, hSingleton⟩
    refine ⟨target, fun q => ?_⟩
    have hMem : A.eval q w ∈ A.image Finset.univ w :=
      A.mem_image.mpr ⟨q, Finset.mem_univ q, rfl⟩
    rw [hSingleton] at hMem
    exact Finset.mem_singleton.mp hMem

lemma exists_resetWord_of_isSynchronizing [Nonempty Q] (hSync : A.IsSynchronizing) :
    ∃ w : List α, w.length = A.resetThreshold ∧ A.IsResetWord w := by
  rcases hSync with ⟨witness, hWitness⟩
  have hSetNonempty :
      ({len : ℕ | ∃ w : List α, w.length = len ∧ (A.image Finset.univ w).card ≤ 1}).Nonempty :=
    ⟨witness.length, witness, rfl, (A.isResetWord_iff_card_image_univ_le_one witness).mp hWitness⟩
  rcases Nat.sInf_mem hSetNonempty with ⟨bestWord, hLen, hCard⟩
  exact ⟨bestWord, hLen, (A.isResetWord_iff_card_image_univ_le_one bestWord).mpr hCard⟩

lemma resetThreshold_le_of_card_image_le_one {w : List α}
    (hCard : (A.image Finset.univ w).card ≤ 1) :
    A.resetThreshold ≤ w.length :=
  Nat.sInf_le ⟨w, rfl, hCard⟩

lemma resetThreshold_le_of_isResetWord [Nonempty Q] {w : List α} (hReset : A.IsResetWord w) :
    A.resetThreshold ≤ w.length :=
  A.resetThreshold_le_of_card_image_le_one
    ((A.isResetWord_iff_card_image_univ_le_one w).mp hReset)

omit [DecidableEq Q] in
/-- Shortest-path bound in any strongly connected finite automaton. -/
lemma exists_word_le_pred_card (hSC : A.IsStronglyConnected) (src dst : Q) :
    ∃ w : List α, w.length ≤ Fintype.card Q - 1 ∧ A.eval src w = dst := by
  let lengths : Set ℕ := {len : ℕ | ∃ w : List α, w.length = len ∧ A.eval src w = dst}
  rcases hSC src dst with ⟨witness, hWitness⟩
  have hNonempty : lengths.Nonempty := ⟨witness.length, witness, rfl, hWitness⟩
  rcases Nat.sInf_mem hNonempty with ⟨bestWord, hBestLen, hBestEval⟩
  refine ⟨bestWord, ?_, hBestEval⟩
  by_contra hTooLong
  have hTooLong' : Fintype.card Q - 1 < bestWord.length := not_le.mp hTooLong
  have hCardPos : 1 ≤ Fintype.card Q := Fintype.card_pos_iff.mpr ⟨src⟩
  have hGeCard : Fintype.card Q ≤ bestWord.length := by omega
  have hCardLt : Fintype.card Q < Fintype.card (Fin (bestWord.length + 1)) := by
    simp only [Fintype.card_fin]
    omega
  obtain ⟨firstIdx, secondIdx, hNe, hSameState⟩ :=
    Fintype.exists_ne_map_eq_of_card_lt
      (fun idx : Fin (bestWord.length + 1) => A.eval src (bestWord.take idx.val)) hCardLt
  have splice_contradiction :
      ∀ lowIdx highIdx : Fin (bestWord.length + 1),
        lowIdx.val < highIdx.val →
        A.eval src (bestWord.take lowIdx.val) = A.eval src (bestWord.take highIdx.val) → False := by
    intro lowIdx highIdx hLt hEq
    let shorter : List α := bestWord.take lowIdx.val ++ bestWord.drop highIdx.val
    have hHighLe : highIdx.val ≤ bestWord.length := Nat.le_of_lt_succ highIdx.isLt
    have hLowLe : lowIdx.val ≤ bestWord.length := Nat.le_of_lt (lt_of_lt_of_le hLt hHighLe)
    have hEvalShorter : A.eval src shorter = dst := by
      simp only [shorter, eval_append, hEq]
      rw [← eval_append, List.take_append_drop]
      exact hBestEval
    have hShorterLen : shorter.length < bestWord.length := by
      simp only [shorter, List.length_append, List.length_take_of_le hLowLe, List.length_drop]
      omega
    have hGeMin : sInf lengths ≤ shorter.length := Nat.sInf_le ⟨shorter, rfl, hEvalShorter⟩
    omega
  rcases lt_trichotomy firstIdx.val secondIdx.val with hLt | hEqVal | hGt
  · exact splice_contradiction firstIdx secondIdx hLt hSameState
  · exact hNe (Fin.ext hEqVal)
  · exact splice_contradiction secondIdx firstIdx hGt hSameState.symm

/-- The sink strongly connected component: states reachable from every state of `Q`. -/
noncomputable def sinkFinset : Finset Q :=
  open Classical in
  Finset.univ.filter (fun dst => ∀ src : Q, ∃ w : List α, A.eval src w = dst)

omit [DecidableEq Q] in
lemma mem_sinkFinset {dst : Q} :
    dst ∈ A.sinkFinset ↔ ∀ src : Q, ∃ w : List α, A.eval src w = dst := by
  classical
  simp [sinkFinset]

omit [DecidableEq Q] in
lemma sinkFinset_nonempty_of_isSynchronizing (hSync : A.IsSynchronizing) :
    A.sinkFinset.Nonempty := by
  rcases hSync with ⟨w, target, hTarget⟩
  exact ⟨target, A.mem_sinkFinset.mpr (fun src => ⟨w, hTarget src⟩)⟩

omit [DecidableEq Q] in
lemma step_mem_sinkFinset {q : Q} (hq : q ∈ A.sinkFinset) (sym : α) :
    A.step q sym ∈ A.sinkFinset := by
  rw [mem_sinkFinset] at hq ⊢
  intro src
  rcases hq src with ⟨w, rfl⟩
  exact ⟨w ++ [sym], by simp⟩

omit [DecidableEq Q] in
lemma eval_mem_sinkFinset {q : Q} (hq : q ∈ A.sinkFinset) (w : List α) :
    A.eval q w ∈ A.sinkFinset := by
  induction w generalizing q with
  | nil => simpa using hq
  | cons sym rest ih => exact ih (A.step_mem_sinkFinset hq sym)

/-- Every state reaches `A.sinkFinset` by a word of length at most `card Q - card sinkFinset`. -/
lemma exists_word_to_sinkFinset (hSync : A.IsSynchronizing) (src : Q) :
    ∃ w : List α,
      w.length ≤ Fintype.card Q - A.sinkFinset.card ∧ A.eval src w ∈ A.sinkFinset := by
  rcases A.sinkFinset_nonempty_of_isSynchronizing hSync with ⟨sinkTarget, hSinkTarget⟩
  rcases (A.mem_sinkFinset.mp hSinkTarget) src with ⟨witness, hWitness⟩
  let lengths : Set ℕ :=
    {len : ℕ | ∃ w : List α, w.length = len ∧ A.eval src w ∈ A.sinkFinset}
  have hNonempty : lengths.Nonempty :=
    ⟨witness.length, witness, rfl, hWitness ▸ hSinkTarget⟩
  rcases Nat.sInf_mem hNonempty with ⟨bestWord, hBestLen, hBestMem⟩
  refine ⟨bestWord, ?_, hBestMem⟩
  let prefixMap : Fin bestWord.length → Q :=
    fun idx => A.eval src (bestWord.take idx.val)
  have hNotInSink : ∀ idx : Fin bestWord.length, prefixMap idx ∉ A.sinkFinset := by
    intro idx hInSink
    have hTakeLen : (bestWord.take idx.val).length < bestWord.length := by
      rw [List.length_take_of_le (Nat.le_of_lt idx.isLt)]
      exact idx.isLt
    have hGeMin : sInf lengths ≤ (bestWord.take idx.val).length :=
      Nat.sInf_le ⟨bestWord.take idx.val, rfl, hInSink⟩
    omega
  have hInj : Function.Injective prefixMap := by
    intro firstIdx secondIdx hSame
    by_contra hNe
    have splice_short :
        ∀ lowIdx highIdx : Fin bestWord.length,
          lowIdx.val < highIdx.val → prefixMap lowIdx = prefixMap highIdx → False := by
      intro lowIdx highIdx hLt hEq
      let shorter : List α := bestWord.take lowIdx.val ++ bestWord.drop highIdx.val
      have hHighLe : highIdx.val ≤ bestWord.length := Nat.le_of_lt highIdx.isLt
      have hLowLe : lowIdx.val ≤ bestWord.length := Nat.le_of_lt (lt_of_lt_of_le hLt hHighLe)
      have hEvalEq : A.eval src shorter = A.eval src bestWord := by
        simp only [shorter, eval_append]
        change A.eval (prefixMap lowIdx) (bestWord.drop highIdx.val) = A.eval src bestWord
        rw [hEq]
        change A.eval (A.eval src (bestWord.take highIdx.val)) (bestWord.drop highIdx.val) =
          A.eval src bestWord
        rw [← eval_append, List.take_append_drop]
      have hShorterMem : A.eval src shorter ∈ A.sinkFinset := hEvalEq ▸ hBestMem
      have hShorterLen : shorter.length < bestWord.length := by
        simp only [shorter, List.length_append, List.length_take_of_le hLowLe, List.length_drop]
        omega
      have hGeMin : sInf lengths ≤ shorter.length :=
        Nat.sInf_le ⟨shorter, rfl, hShorterMem⟩
      omega
    rcases lt_trichotomy firstIdx.val secondIdx.val with hLt | hEqVal | hGt
    · exact splice_short firstIdx secondIdx hLt hSame
    · exact hNe (Fin.ext hEqVal)
    · exact splice_short secondIdx firstIdx hGt hSame.symm
  have hImgSub : Finset.univ.image prefixMap ⊆ Finset.univ \ A.sinkFinset := by
    intro q hq
    rcases Finset.mem_image.mp hq with ⟨idx, -, rfl⟩
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hNotInSink idx⟩
  have hCardBound : bestWord.length ≤ (Finset.univ \ A.sinkFinset).card := by
    have hImgCard : (Finset.univ.image prefixMap).card = bestWord.length := by
      rw [Finset.card_image_of_injective _ hInj, Finset.card_univ, Fintype.card_fin]
    rw [← hImgCard]
    exact Finset.card_le_card hImgSub
  have hDiffEq : (Finset.univ \ A.sinkFinset).card = Fintype.card Q - A.sinkFinset.card := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ]
  omega

/-- Absorbing an arbitrary state set into `A.sinkFinset`. -/
lemma exists_word_absorb_into_sinkFinset (hSync : A.IsSynchronizing) (S : Finset Q) :
    ∃ w : List α,
      w.length ≤ (S \ A.sinkFinset).card * (Fintype.card Q - A.sinkFinset.card) ∧
      A.image S w ⊆ A.sinkFinset := by
  have aux :
      ∀ (remBound : ℕ) (curSet : Finset Q),
        (curSet \ A.sinkFinset).card ≤ remBound →
        ∃ w : List α,
          w.length ≤ remBound * (Fintype.card Q - A.sinkFinset.card) ∧
          A.image curSet w ⊆ A.sinkFinset := by
    intro remBound
    induction remBound with
    | zero =>
        intro curSet hLeZero
        refine ⟨[], by simp, ?_⟩
        have hEmpty : curSet \ A.sinkFinset = ∅ :=
          Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hLeZero)
        simpa [Finset.sdiff_eq_empty_iff_subset] using hEmpty
    | succ remPrev ih =>
        intro curSet hLeSucc
        by_cases hZero : (curSet \ A.sinkFinset).card = 0
        · refine ⟨[], by simp, ?_⟩
          have hEmpty : curSet \ A.sinkFinset = ∅ := Finset.card_eq_zero.mp hZero
          simpa [Finset.sdiff_eq_empty_iff_subset] using hEmpty
        · have hNonempty : (curSet \ A.sinkFinset).Nonempty :=
            Finset.card_pos.mp (Nat.pos_of_ne_zero hZero)
          rcases hNonempty with ⟨outsideState, hOutsideMem⟩
          rcases Finset.mem_sdiff.mp hOutsideMem with ⟨_, _⟩
          rcases A.exists_word_to_sinkFinset hSync outsideState with
            ⟨firstWord, hFirstLen, hFirstSink⟩
          let nextSet : Finset Q := A.image curSet firstWord
          have hNextSub : nextSet \ A.sinkFinset ⊆
              A.image ((curSet \ A.sinkFinset).erase outsideState) firstWord := by
            intro dst hDst
            rcases Finset.mem_sdiff.mp hDst with ⟨hInNext, hDstNotSink⟩
            rcases A.mem_image.mp hInNext with ⟨src, hSrcInCur, rfl⟩
            have hSrcNotSink : src ∉ A.sinkFinset :=
              fun hSrcSink => hDstNotSink (A.eval_mem_sinkFinset hSrcSink firstWord)
            have hSrcNe : src ≠ outsideState :=
              fun hEq => hDstNotSink (hEq ▸ hFirstSink)
            exact A.mem_image.mpr
              ⟨src, Finset.mem_erase.mpr ⟨hSrcNe, Finset.mem_sdiff.mpr ⟨hSrcInCur, hSrcNotSink⟩⟩,
                rfl⟩
          have hNextCardLe : (nextSet \ A.sinkFinset).card ≤ remPrev := by
            have hEraseLe : ((curSet \ A.sinkFinset).erase outsideState).card ≤ remPrev := by
              rw [Finset.card_erase_of_mem hOutsideMem]
              omega
            exact (Finset.card_le_card hNextSub).trans ((A.card_image_le _ _).trans hEraseLe)
          rcases ih nextSet hNextCardLe with ⟨restWord, hRestLen, hRestSub⟩
          refine ⟨firstWord ++ restWord, ?_, ?_⟩
          · rw [List.length_append, Nat.succ_mul]
            omega
          · simpa [nextSet, image_append] using hRestSub
  exact aux (S \ A.sinkFinset).card S le_rfl

/-- State subtype of the sink strongly connected component. -/
abbrev SinkState := {q : Q // q ∈ A.sinkFinset}

/-- Restriction of `A` to `A.sinkFinset`. -/
noncomputable def sinkAutomaton : Automaton A.SinkState α where
  step q sym := ⟨A.step q.val sym, A.step_mem_sinkFinset q.property sym⟩

omit [DecidableEq Q] in
@[simp]
lemma sinkAutomaton_eval_val (q : A.SinkState) (w : List α) :
    (A.sinkAutomaton.eval q w).val = A.eval q.val w := by
  induction w generalizing q with
  | nil => rfl
  | cons sym rest ih => exact ih ⟨A.step q.val sym, A.step_mem_sinkFinset q.property sym⟩

omit [DecidableEq Q] in
lemma sinkAutomaton_isStronglyConnected : A.sinkAutomaton.IsStronglyConnected := by
  intro src dst
  rcases (A.mem_sinkFinset.mp dst.property) src.val with ⟨w, hw⟩
  refine ⟨w, Subtype.ext ?_⟩
  simpa using hw

omit [DecidableEq Q] in
lemma sinkAutomaton_isSynchronizing (hSync : A.IsSynchronizing) :
    A.sinkAutomaton.IsSynchronizing := by
  rcases hSync with ⟨w, target, hTarget⟩
  have hTargetMem : target ∈ A.sinkFinset :=
    A.mem_sinkFinset.mpr (fun src => ⟨w, hTarget src⟩)
  refine ⟨w, ⟨target, hTargetMem⟩, fun q => Subtype.ext ?_⟩
  simpa using hTarget q.val

/-- Sink-component reduction for reset thresholds: absorbing `Q \ sinkFinset` adds at most
`(card Q - card sinkFinset)^2` letters to the reset threshold of `A.sinkAutomaton`. -/
theorem resetThreshold_le_sq_add_sinkAutomaton [Nonempty Q] (hSync : A.IsSynchronizing) :
    A.resetThreshold ≤
      (Fintype.card Q - A.sinkFinset.card) ^ 2 + A.sinkAutomaton.resetThreshold := by
  have : Nonempty A.SinkState := by
    rcases A.sinkFinset_nonempty_of_isSynchronizing hSync with ⟨q, hq⟩
    exact ⟨⟨q, hq⟩⟩
  rcases A.exists_word_absorb_into_sinkFinset hSync Finset.univ with
    ⟨absorbWord, hAbsorbLen, hAbsorbSub⟩
  rcases A.sinkAutomaton.exists_resetWord_of_isSynchronizing
    (A.sinkAutomaton_isSynchronizing hSync) with
    ⟨sinkWord, hSinkWordLen, sinkTarget, hSinkTarget⟩
  have hCombined : A.IsResetWord (absorbWord ++ sinkWord) := by
    refine ⟨sinkTarget.val, fun q => ?_⟩
    rw [eval_append]
    have hInSink : A.eval q absorbWord ∈ A.sinkFinset :=
      hAbsorbSub (A.mem_image.mpr ⟨q, Finset.mem_univ q, rfl⟩)
    have hSubEq := hSinkTarget ⟨A.eval q absorbWord, hInSink⟩
    simpa using congrArg Subtype.val hSubEq
  have hThreshLe := A.resetThreshold_le_of_isResetWord hCombined
  have hDiffCard : (Finset.univ \ A.sinkFinset).card = Fintype.card Q - A.sinkFinset.card := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ]
  rw [List.length_append, hSinkWordLen] at hThreshLe
  rw [hDiffCard, ← sq] at hAbsorbLen
  omega

/-! ### Corank-length sequence, corank gaps, and generalized corank -/

lemma minCorankLength_set_nonempty [Nonempty Q] (hSync : A.IsSynchronizing)
    {r : ℕ} (hr : r < Fintype.card Q) :
    ({len : ℕ | ∃ w : List α,
      w.length = len ∧ (A.image Finset.univ w).card + r ≤ Fintype.card Q}).Nonempty := by
  rcases hSync with ⟨w, hReset⟩
  have hCardLe : (A.image Finset.univ w).card ≤ 1 :=
    (A.isResetWord_iff_card_image_univ_le_one w).mp hReset
  exact ⟨w.length, w, rfl, by omega⟩

lemma exists_word_minCorankLength [Nonempty Q] (hSync : A.IsSynchronizing)
    {r : ℕ} (hr : r < Fintype.card Q) :
    ∃ w : List α,
      w.length = A.minCorankLength r ∧ (A.image Finset.univ w).card + r ≤ Fintype.card Q :=
  Nat.sInf_mem (A.minCorankLength_set_nonempty hSync hr)

lemma minCorankLength_le_of_card_add_le {r : ℕ} {w : List α}
    (hCard : (A.image Finset.univ w).card + r ≤ Fintype.card Q) :
    A.minCorankLength r ≤ w.length :=
  Nat.sInf_le ⟨w, rfl, hCard⟩

@[simp]
lemma minCorankLength_zero : A.minCorankLength 0 = 0 := by
  apply Nat.eq_zero_of_le_zero
  have hNil : (A.image Finset.univ ([] : List α)).card + 0 ≤ Fintype.card Q := by
    simp
  simpa using A.minCorankLength_le_of_card_add_le hNil

lemma minCorankLength_pred_card_eq_resetThreshold [Nonempty Q] :
    A.minCorankLength (Fintype.card Q - 1) = A.resetThreshold := by
  have hCardPos : 1 ≤ Fintype.card Q := Fintype.card_pos
  unfold minCorankLength resetThreshold
  congr 1
  ext len
  constructor
  · rintro ⟨w, hLen, hCard⟩
    exact ⟨w, hLen, by omega⟩
  · rintro ⟨w, hLen, hCard⟩
    exact ⟨w, hLen, by omega⟩

lemma minCorankLength_mono [Nonempty Q] (hSync : A.IsSynchronizing)
    {low high : ℕ} (hLe : low ≤ high) (hHigh : high < Fintype.card Q) :
    A.minCorankLength low ≤ A.minCorankLength high := by
  rcases A.exists_word_minCorankLength hSync hHigh with ⟨w, hLen, hCard⟩
  rw [← hLen]
  exact A.minCorankLength_le_of_card_add_le (by omega)

lemma minCorankLength_succ_eq_add_corankGap [Nonempty Q] (hSync : A.IsSynchronizing)
    {r : ℕ} (hr : r + 1 < Fintype.card Q) :
    A.minCorankLength (r + 1) = A.minCorankLength r + A.corankGap r := by
  have hMono := A.minCorankLength_mono hSync (by omega : r ≤ r + 1) hr
  unfold corankGap
  omega

lemma minCorankLength_eq_add_sum_corankGap [Nonempty Q] (hSync : A.IsSynchronizing)
    {low high : ℕ} (hLe : low ≤ high) (hHigh : high < Fintype.card Q) :
    A.minCorankLength high =
      A.minCorankLength low + ∑ r ∈ Finset.Ico low high, A.corankGap r := by
  induction high with
  | zero =>
      have hLowZero : low = 0 := Nat.eq_zero_of_le_zero hLe
      subst hLowZero
      simp
  | succ prev ih =>
      rcases eq_or_lt_of_le hLe with rfl | hLt
      · simp
      · have hLowLePrev : low ≤ prev := Nat.le_of_lt_succ hLt
        have hPrevLt : prev < Fintype.card Q := Nat.lt_of_succ_lt hHigh
        rw [Finset.sum_Ico_succ_top hLowLePrev, ← add_assoc, ← ih hLowLePrev hPrevLt]
        exact A.minCorankLength_succ_eq_add_corankGap hSync hHigh

/-- Generalized corank `D(bound)`: largest corank `< card Q` attainable within length `≤ bound`. -/
noncomputable def maxCorankAtLength (bound : ℕ) : ℕ :=
  open Classical in
  ((Finset.range (Fintype.card Q)).filter (fun r => A.minCorankLength r ≤ bound)).sup id

lemma maxCorankAtLength_mem_filter [Nonempty Q] (bound : ℕ) :
    A.maxCorankAtLength bound ∈
      (open Classical in
        (Finset.range (Fintype.card Q)).filter (fun r => A.minCorankLength r ≤ bound)) := by
  classical
  let validCoranks :=
    (Finset.range (Fintype.card Q)).filter (fun r => A.minCorankLength r ≤ bound)
  have hZeroMem : 0 ∈ validCoranks := by
    simp [validCoranks, Fintype.card_pos]
  rcases Finset.exists_mem_eq_sup validCoranks ⟨0, hZeroMem⟩ id with ⟨elem, hElemMem, hSupEq⟩
  change validCoranks.sup id ∈ validCoranks
  rw [hSupEq]
  exact hElemMem

lemma maxCorankAtLength_lt_card [Nonempty Q] (bound : ℕ) :
    A.maxCorankAtLength bound < Fintype.card Q := by
  classical
  have hMem := A.maxCorankAtLength_mem_filter bound
  exact Finset.mem_range.mp (Finset.mem_filter.mp hMem).1

lemma minCorankLength_maxCorankAtLength_le [Nonempty Q] (bound : ℕ) :
    A.minCorankLength (A.maxCorankAtLength bound) ≤ bound := by
  classical
  have hMem := A.maxCorankAtLength_mem_filter bound
  exact (Finset.mem_filter.mp hMem).2

lemma le_maxCorankAtLength_of_minCorankLength_le {r bound : ℕ}
    (hr : r < Fintype.card Q) (hLen : A.minCorankLength r ≤ bound) :
    r ≤ A.maxCorankAtLength bound := by
  classical
  have hMem : r ∈ (Finset.range (Fintype.card Q)).filter (fun k => A.minCorankLength k ≤ bound) :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hr, hLen⟩
  exact Finset.le_sup (f := id) hMem

lemma maxCorankAtLength_mono [Nonempty Q] {lowBound highBound : ℕ} (hLe : lowBound ≤ highBound) :
    A.maxCorankAtLength lowBound ≤ A.maxCorankAtLength highBound :=
  A.le_maxCorankAtLength_of_minCorankLength_le
    (A.maxCorankAtLength_lt_card lowBound)
    ((A.minCorankLength_maxCorankAtLength_le lowBound).trans hLe)

lemma corank_le_maxCorankAtLength [Nonempty Q] {bound : ℕ} {w : List α} (hw : w.length ≤ bound) :
    Fintype.card Q - (A.image Finset.univ w).card ≤ A.maxCorankAtLength bound := by
  have hImgPos : 1 ≤ (A.image Finset.univ w).card :=
    Finset.Nonempty.card_pos (A.image_nonempty Finset.univ_nonempty w)
  have hImgLe : (A.image Finset.univ w).card ≤ Fintype.card Q := by
    simpa using A.card_image_le Finset.univ w
  set corank := Fintype.card Q - (A.image Finset.univ w).card
  have hCorankLt : corank < Fintype.card Q := by omega
  have hCardAdd : (A.image Finset.univ w).card + corank ≤ Fintype.card Q := by omega
  exact A.le_maxCorankAtLength_of_minCorankLength_le hCorankLt
    ((A.minCorankLength_le_of_card_add_le hCardAdd).trans hw)

lemma exists_word_maxCorankAtLength [Nonempty Q] (hSync : A.IsSynchronizing) (bound : ℕ) :
    ∃ w : List α,
      w.length ≤ bound ∧
      Fintype.card Q - (A.image Finset.univ w).card = A.maxCorankAtLength bound ∧
      (A.image Finset.univ w).card + A.maxCorankAtLength bound = Fintype.card Q := by
  rcases A.exists_word_minCorankLength hSync (A.maxCorankAtLength_lt_card bound) with
    ⟨w, hLen, hCardAdd⟩
  have hLenLe : w.length ≤ bound := hLen ▸ A.minCorankLength_maxCorankAtLength_le bound
  have hLeMax := A.corank_le_maxCorankAtLength hLenLe
  refine ⟨w, hLenLe, by omega, by omega⟩

end FiniteState

end Automaton

end CernyCubicResetBound
