import DimerProduct

namespace DimerEnumeration
open DimerCore DimerBridge DimerMasks DimerSystem DimerEquiv DimerRows
open DimerGlue DimerPartition DimerLocal DimerProduct

theorem disjoint_symm {H W : Int} {A B : Block H W} (h : disjointBlocks A B) :
    disjointBlocks B A := by
  intro d hb ha
  exact h d ha hb

theorem all_distinct_disjoint {H W : Int} {B : List (Block H W)}
    (h : B.Pairwise disjointBlocks) (A C : Block H W) (ha : A∈B) (hc : C∈B)
    (hne : A≠C) : disjointBlocks A C := by
  induction h with
  | nil => simp at ha
  | @cons b bs h₁ h₂ ih =>
    rcases List.mem_cons.mp ha with ha | ha
    · rcases List.mem_cons.mp hc with hc | hc
      · exact False.elim (hne (ha.trans hc.symm))
      · exact ha ▸ (h₁ C hc)
    · rcases List.mem_cons.mp hc with hc | hc
      · exact hc ▸ disjoint_symm (h₁ A ha)
      · exact ih ha hc

theorem block_restrict_separated {H W : Int} {B : List (Block H W)}
    (hs : B.Pairwise disjointBlocks) (R : Int → Option (Int × Int))
    (supported : ∀ d, R d ≠ none ↔ covers B d)
    (b : Block H W) (hb : b ∈ B) :
    separated (restrict R b.cut) (restrict R (fun d => !b.cut d)) := by
  apply restriction_separated
  intro d i j hi hj ha hc _ hSecond
  obtain ⟨other,hm,ht⟩ := (supported j).1 hSecond
  have hDiff : b ≠ other := by
    intro he
    subst other
    rw [ht] at hc
    cases hc
  have he₁ : activeTouch b d := by
    rcases hi with h | h
    · exact Or.inl (h ▸ ha)
    · exact Or.inr (h ▸ ha)
  have he₂ : activeTouch other d := by
    rcases hj with h | h
    · exact Or.inl (h ▸ ht)
    · exact Or.inr (h ▸ ht)
  exact all_distinct_disjoint hs b other hb hm hDiff d he₁ he₂

theorem restriction_is_option {H W : Int} {B : List (Block H W)}
    (hs : B.Pairwise disjointBlocks) (R : RowAssignment H W)
    (g : ∀ d, good (low d) (high H W d) (marksOf R.rows d))
    (hProf : ∀ d, R.rows d ≠ none ↔ covers B d) (b : Block H W) (hb : b∈B) :
    ∃ P ∈ b.options, P.data.rows = restrict R.rows b.cut := by
  let P := restrictGoodAsPatch R g b.cut (block_restrict_separated hs R.rows hProf b hb)
  refine ⟨P, b.complete P ?_,rfl⟩
  intro d
  change restrict R.rows b.cut d ≠ none ↔ b.cut d = true
  cases hc : b.cut d with
  | false => simp [restrict,hc]
  | true =>
    have hp : covers B d := ⟨b,hb,hc⟩
    simp [restrict,hc,(hProf d).2 hp]

theorem has_selection_for_rows {H W : Int} (B : List (Block H W))
    (R : Int → Option (Int × Int))
    (hLocal : ∀ b ∈ B, ∃ P ∈ b.options, P.data.rows = restrict R b.cut) :
    ∃ L ∈ selected B,
      L.map (fun P => P.data.rows) = (B.map (fun b => restrict R b.cut)) := by
  induction B with
  | nil => exact ⟨[],by simp [selected,multiplyChoices],rfl⟩
  | cons b B ih =>
    obtain ⟨P,hP,hR⟩ := hLocal b List.mem_cons_self
    obtain ⟨L,hL,hT⟩ := ih (fun c hc => hLocal c (List.mem_cons_of_mem b hc))
    refine ⟨P::L, (multiplyChoices_mem _ _).2 ⟨hP,(multiplyChoices_mem _ _).1 hL⟩,?_⟩
    simp only [List.map_cons,hR,hT]

theorem select_all_rows {H W : Int} (B : List (Block H W))
    (hs : B.Pairwise disjointBlocks) (R : RowAssignment H W)
    (g : ∀ d, good (low d) (high H W d) (marksOf R.rows d))
    (hProf : ∀ d, R.rows d ≠ none ↔ covers B d) :
    ∃ L ∈ selected B, overlayList (L.map (fun P => P.data.rows)) = R.rows := by
  obtain ⟨L,hL,hLR⟩ :=
    has_selection_for_rows B R.rows (restriction_is_option hs R g hProf)
  refine ⟨L,hL,?_⟩
  rw [hLR]
  have he : B.map (fun b => restrict R.rows b.cut) = (B.map Block.cut).map (restrict R.rows) := by
    simp [List.map_map,Function.comp_def]
  rw [he]
  apply overlayList_restrict_partition
  intro d hd
  obtain ⟨b,hb,hc⟩ := (hProf d).1 hd
  exact ⟨b.cut,List.mem_map.mpr ⟨b,hb,rfl⟩,hc⟩

structure Model (H W : Int) where
  blocks : List (Block H W)
  sep : blocks.Pairwise disjointBlocks
  quietEven : ∀ d, ¬ covers blocks (d-1) → ¬ covers blocks d →
    (high H W d-low d).toNat % 2 = 0

def modelPatch {H W : Int} (M : Model H W)
    (z : {L // L ∈ selected M.blocks}) : Patch H W :=
  (merge z.val (selected_pairwise M.blocks M.sep z.val z.property)).val

theorem modelPatch_rows {H W : Int} (M : Model H W)
    (z : {L // L ∈ selected M.blocks}) :
    (modelPatch M z).data.rows = overlayList (z.val.map (fun p => p.data.rows)) :=
  (merge z.val (selected_pairwise M.blocks M.sep z.val z.property)).property

theorem modelPatch_only_quiet {H W : Int} (M : Model H W)
    (z : {L // L ∈ selected M.blocks}) (d : Int)
    (hn : ¬ touches (modelPatch M z).data.rows d) : (high H W d-low d).toNat % 2 = 0 := by
  apply M.quietEven d
  · intro h
    apply hn
    left
    rw [modelPatch_rows]
    exact (selected_cut_support _ _ z.property _).2 h
  · intro h
    apply hn
    right
    rw [modelPatch_rows]
    exact (selected_cut_support _ _ z.property _).2 h

noncomputable def assemble {H W : Int} (M : Model H W)
    (z : {L // L ∈ selected M.blocks}) : BoardMatching H W :=
  build (modelPatch M z).data
    (patch_complete (modelPatch M z) (modelPatch_only_quiet M z))

theorem assembly_profile {H W : Int} (M : Model H W)
    (z : {L // L ∈ selected M.blocks}) :
    Sparse (assemble M z) ∧ (∀ d, rowsOf (extract (assemble M z)) d ≠ none ↔ covers M.blocks d) := by
  constructor
  · apply build_sparse
  · intro d
    unfold assemble
    rw [extract_build_rows,modelPatch_rows]
    exact selected_cut_support _ _ z.property d

theorem assembly_injective {H W : Int} (M : Model H W)
    (z w : {L // L ∈ selected M.blocks}) (h : assemble M z = assemble M w) : z=w := by
  have hR := congrArg (fun F => rowsOf (extract F)) h
  unfold assemble at hR
  simp only [extract_build_rows,modelPatch_rows] at hR
  apply Subtype.ext
  exact selected_rows_injective _ M.sep _ _ z.property w.property hR

theorem assembly_surjective {H W : Int} (M : Model H W)
    (F : BoardMatching H W) (s : Sparse F)
    (prof : ∀ d, rowsOf (extract F) d ≠ none ↔ covers M.blocks d) :
    ∃ z : {L // L ∈ selected M.blocks}, assemble M z = F := by
  let R := fromCut (extract F)
  have g : ∀ d, good (low d) (high H W d) (marksOf R.rows d) := by
    intro d
    change good (low d) (high H W d) (marksOf (rowsOf (extract F)) d)
    rw [marks_rowsOf]
    exact extract_good F s d
  obtain ⟨L,hL,hR⟩ := select_all_rows M.blocks M.sep R g prof
  let z : {L // L ∈ selected M.blocks} := ⟨L,hL⟩
  refine ⟨z,?_⟩
  have hE : (extract (assemble M z)).edge = (extract F).edge := by
    apply cuts_determined_by_rows
    change rowsOf (extract (assemble M z)) = R.rows
    unfold assemble
    rw [extract_build_rows,modelPatch_rows]
    exact hR
  have hExtract : extract (assemble M z) = extract F := by
    generalize extract (assemble M z) = A at *
    generalize extract F = B at *
    cases A
    cases B
    cases hE
    rfl
  apply skeleton_injective
  rw [← extract_same_skeleton (assemble M z) (assembly_profile M z).1,
    ← extract_same_skeleton F s,hExtract]

theorem count_selected {H W : Int} (M : Model H W) :
    (selected M.blocks).Nodup ∧
    (selected M.blocks).length =
      natProduct (M.blocks.map (fun b => b.options.length)) := by
  constructor
  · apply multiplyChoices_nodup
    intro opts ho
    obtain ⟨b,_,rfl⟩ := List.mem_map.mp ho
    exact b.noDup
  · simp [selected,multiplyChoices_length,List.map_map,Function.comp_def]

#print axioms select_all_rows
#print axioms assembly_profile
#print axioms assembly_injective
#print axioms assembly_surjective
#print axioms count_selected
end DimerEnumeration
