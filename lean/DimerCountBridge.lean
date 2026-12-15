import DimerCost
import DimerEnumeration

namespace DimerCountBridge
open DimerCore DimerBridge DimerProfile DimerEquiv DimerRows
open DimerGeometry DimerSaturation DimerCost DimerProduct DimerEnumeration

theorem rows_extract_support {H W : Int} (F : BoardMatching H W) (d : Int) :
    rowsOf (extract F) d ≠ none ↔ (extractEdge F d).isSome = true := by
  unfold rowsOf
  change (extractEdge F d).map _ ≠ none ↔ _
  cases extractEdge F d <;> simp

theorem no_extracted_outside (m n : Nat) (hn : 0<n) (hm : n≤m)
    (F : BoardMatching ((2*n : Nat) : Int) ((2*m : Nat) : Int)) {d : Int}
    (h : d ∉ rectangleCuts m n) : rowsOf (extract F) d = none := by
  classical
  apply Classical.byContradiction
  intro hr
  have hh := (rows_extract_support F d).mp hr
  cases ex : extractEdge F d with
  | none => simp [ex] at hh
  | some e =>
    have he := extractEdge_sound F ex
    apply h
    rw [← he.1]
    apply complete_rectangleCuts hn (by omega)
    simpa [Int.natCast_mul] using e.1.property

structure Bijection (α β : Type) where
  toFun : α → β
  invFun : β → α
  left_inv : ∀ a, invFun (toFun a) = a
  right_inv : ∀ b, toFun (invFun b) = b

noncomputable def optimalChoices (m n : Nat) (hn : 0<n) (hm : n≤m)
    (M : Model ((2*n : Nat) : Int) ((2*m : Nat) : Int))
    (active : ∀ i < cutLength m n,
      covers M.blocks (cutBase n + (i:Int)) ↔ forcedAt m n i = true)
    (inactive : ∀ d ∉ rectangleCuts m n, ¬ covers M.blocks d) :
    Bijection {L // L ∈ selected M.blocks}
    {F : BoardMatching ((2*n : Nat) : Int) ((2*m : Nat) : Int) //
      cost F = (weight (profile false ((rectangleLengths m n).map odd)))} := by
  classical
  have sound (z : {L // L ∈ selected M.blocks}) :
      cost (assemble M z) = (weight (profile false ((rectangleLengths m n).map odd))) := by
    apply (lower_and_exact_iff m n hn hm (assemble M z)).2.mpr
    obtain ⟨hs,hp⟩ := assembly_profile M z
    refine ⟨hs,?_⟩
    intro i hi
    have hh := (rows_extract_support (assemble M z) (cutBase n + (i:Int))).symm.trans
      ((hp _).trans (active i hi))
    cases h₁ : (extractEdge (assemble M z) (cutBase n + (i:Int))).isSome <;>
      cases h₂ : forcedAt m n i <;> simp_all
  have onto (F : BoardMatching ((2*n : Nat) : Int) ((2*m : Nat) : Int))
      (hCost : cost F = (weight (profile false ((rectangleLengths m n).map odd)))) :
      ∃ z : {L // L ∈ selected M.blocks}, assemble M z = F := by
    obtain ⟨hs,hp⟩ := (lower_and_exact_iff m n hn hm F).2.mp hCost
    apply assembly_surjective M F hs
    intro d
    by_cases hd : d ∈ rectangleCuts m n
    · obtain ⟨i,hi,he⟩ := List.mem_iff_getElem.mp hd
      have hi' : i < cutLength m n := by simpa [rectangleCuts] using hi
      have he' : (rectangleCuts m n)[i] = cutBase n + (i:Int) := by
        unfold rectangleCuts
        rw [List.getElem_ofFn]
      rw [← he,he',rows_extract_support,hp i hi',active i hi']
    · simp [no_extracted_outside m n hn hm F hd,inactive d hd]
  exact
    { toFun := fun z => ⟨assemble M z,sound z⟩
      invFun := fun z => Classical.choose (onto z.val z.property)
      left_inv := fun z => assembly_injective M _ _ (Classical.choose_spec (onto (assemble M z) (sound z)))
      right_inv := fun z => Subtype.ext (Classical.choose_spec (onto z.val z.property)) }

end DimerCountBridge
