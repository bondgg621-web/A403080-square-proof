import DimerNecessity

namespace DimerEquiv
open DimerCore DimerBridge DimerMasks DimerSystem DimerNecessity

def AtCut {H W : Int} (F : BoardMatching H W) (d : Int)
    (e : Board H W × Board H W) : Prop :=
  level e.1.val = d ∧ level e.2.val = d+1 ∧
    Straight e.1.val e.2.val ∧ F.mate e.1 = e.2

def Sparse {H W : Int} (F : BoardMatching H W) : Prop :=
  ∀ {d e f}, AtCut F d e → AtCut F d f → e=f

theorem fromCuts_out_iff {H W : Int} (A : CutAssignment H W)
    (g : ∀ d, good (low d) (high H W d) (marksAt A d))
    (v w : Board H W) (d : Int) :
    AtCut (fromCuts A g) d (v,w) ↔ A.edge d = some (v,w) := by
  classical
  constructor
  · rintro ⟨hL,hR,hS,hM⟩
    simp only [Prod.fst,Prod.snd] at hL hR hS hM
    have hsk : skeleton (fromCuts A g) v = some w := by
      have hS' : Straight v.val ((fromCuts A g).mate v).val := by rwa [hM]
      rw [skeleton,if_pos hS',hM]
    rw [fromCuts_straight_skeleton A g] at hsk
    rcases two_ways_to_propose A hsk with hout | hin
    · simpa [hL] using (out_iff A v w).1 hout
    · have hBad := (A.legal ((in_iff A v w).1 hin)).1
      omega
  · intro h
    obtain ⟨hL,hR,hS⟩ := A.legal h
    have hsk : skeleton (fromCuts A g) v = some w := by
      rw [fromCuts_straight_skeleton A g]
      exact proposed_out_used A ((out_iff A v w).2 (by rwa [hL]))
    have hM : (fromCuts A g).mate v = w := by
      unfold skeleton at hsk
      split at hsk <;> simp_all
    exact ⟨hL,hR,hS,hM⟩

theorem fromCuts_sparse {H W : Int} (A : CutAssignment H W)
    (g : ∀ d, good (low d) (high H W d) (marksAt A d)) : Sparse (fromCuts A g) := by
  intro d e f he hf
  obtain ⟨v,w⟩ := e
  obtain ⟨x,y⟩ := f
  have h₁ := (fromCuts_out_iff A g v w d).mp he
  have h₂ := (fromCuts_out_iff A g x y d).mp hf
  rw [h₁] at h₂
  exact Option.some.inj h₂

noncomputable def extractEdge {H W : Int} (F : BoardMatching H W) (d : Int) :
    Option (Board H W × Board H W) := by
  classical
  exact if h : ∃ e, AtCut F d e then some (Classical.choose h) else none

theorem extractEdge_sound {H W : Int} (F : BoardMatching H W)
    {d : Int} {e : Board H W × Board H W} (h : extractEdge F d = some e) :
    AtCut F d e := by
  classical
  unfold extractEdge at h
  split at h
  · rename_i hx
    have hh := Option.some.inj h
    exact hh ▸ Classical.choose_spec hx
  · cases h

theorem extractEdge_complete {H W : Int} (F : BoardMatching H W)
    (s : Sparse F) {d : Int} {e : Board H W × Board H W} (h : AtCut F d e) :
    extractEdge F d = some e := by
  classical
  let hp : ∃ z, AtCut F d z := ⟨e,h⟩
  rw [extractEdge,dif_pos hp]
  exact congrArg some (s (Classical.choose_spec hp) h)

noncomputable def extract {H W : Int} (F : BoardMatching H W) : CutAssignment H W where
  edge := extractEdge F
  legal h := by
    obtain ⟨a,b,c,_⟩ := extractEdge_sound F h
    exact ⟨a,b,c⟩
  disjoint := by
    intro d a v w hi ho
    obtain ⟨ha,hv,_,hav⟩ := extractEdge_sound F hi
    obtain ⟨hv',hw,_,hvw⟩ := extractEdge_sound F ho
    simp only [Prod.fst,Prod.snd] at ha hv hv' hw hav hvw
    have eq : a=w := by rw [← F.inv a, hav, hvw]
    rw [eq] at ha
    omega

theorem extract_same_skeleton {H W : Int} (F : BoardMatching H W)
    (s : Sparse F) : proposedMate (extract F) = skeleton F := by
  classical
  funext v
  by_cases h : Straight v.val (F.mate v).val
  · change proposedMate (extract F) v = _
    have hr : skeleton F v = some (F.mate v) := by simp [skeleton,h]
    rw [hr]
    rcases straight_level h with hUp | hDown
    · apply proposed_out_used (extract F)
      apply (out_iff (extract F) v (F.mate v)).2
      exact extractEdge_complete F s ⟨rfl,hUp.symm,h,rfl⟩
    · apply proposed_in_used (extract F)
      apply (in_iff (extract F) v (F.mate v)).2
      have hL : level (F.mate v).val = level v.val-1 := by omega
      have hR : level v.val = level v.val-1+1 := by omega
      exact extractEdge_complete F s ⟨hL,hR,straight_symmetric h,F.inv v⟩
  · have hR : skeleton F v = none := by simp [skeleton,h]
    rw [hR]
    cases hm : proposedMate (extract F) v with
    | none => rfl
    | some w =>
      exact False.elim (by
        rcases two_ways_to_propose (extract F) hm with ho | hi
        · obtain ⟨_,_,hS,hM⟩ := extractEdge_sound F ((out_iff _ _ _).1 ho)
          exact h (by rwa [hM])
        · obtain ⟨_,_,hS,hM⟩ := extractEdge_sound F ((in_iff _ _ _).1 hi)
          change F.mate w = v at hM
          have inv : F.mate v = w := by rw [← hM,F.inv w]
          exact h (by rw [inv]; exact straight_symmetric hS))

theorem every_marks_located {H W : Int} (A : CutAssignment H W) (d : Int) :
    Located (low d) (high H W d) (marksAt A d) := by
  have loc (v : Board H W) (hv : level v.val = d) :
      low d ≤ v.val.1 ∧ v.val.1 < high H W d := by
    apply (board_segment H W _ _).mp
    rw [← hv,level_position]
    exact v.property
  unfold marksAt endpointsAt
  cases hl : A.edge (d-1) with
  | none =>
    cases hr : A.edge d with
    | none => trivial
    | some e =>
      obtain ⟨a,b⟩ := e
      exact loc a (A.legal hr).1
  | some e =>
    obtain ⟨a,v⟩ := e
    have hv : level v.val = d := by have hh := (A.legal hl).2.1; omega
    have hLoc := loc v hv
    cases hr : A.edge d with
    | none => exact hLoc
    | some f =>
      obtain ⟨w,b⟩ := f
      have hw := (A.legal hr).1
      have hLoc' := loc w hw
      have ne : v.val.1 ≠ w.val.1 := by
        intro he
        have hEq := cell_identified (hv.trans hw.symm) he
        subst w
        exact A.disjoint hl hr
      change Located (low d) (high H W d)
        (if v.val.1 ≤ w.val.1 then Marks.two v.val.1 w.val.1 else Marks.two w.val.1 v.val.1)
      split <;> simp only [Located] <;> omega

theorem extract_good {H W : Int} (F : BoardMatching H W) (s : Sparse F) (d : Int) :
    good (low d) (high H W d) (marksAt (extract F) d) := by
  apply physical_matching_requires_good F _ (every_marks_located _ _)
  intro v hv
  rw [← extract_same_skeleton F s]
  simpa [hv] using (proposedMate_matches_marks (extract F) v)

theorem fromCuts_extract {H W : Int} (F : BoardMatching H W) (s : Sparse F) :
    fromCuts (extract F) (extract_good F s) = F := by
  apply skeleton_injective
  rw [fromCuts_straight_skeleton, extract_same_skeleton F s]

theorem extract_fromCuts {H W : Int} (A : CutAssignment H W)
    (g : ∀ d, good (low d) (high H W d) (marksAt A d)) :
    (extract (fromCuts A g)).edge = A.edge := by
  funext d
  cases he : A.edge d with
  | none =>
    change extractEdge (fromCuts A g) d = none
    cases hs : extractEdge (fromCuts A g) d with
    | none => rfl
    | some e =>
      obtain ⟨v,w⟩ := e
      have h := (fromCuts_out_iff A g v w d).1 (extractEdge_sound _ hs)
      rw [he] at h
      cases h
  | some e =>
    obtain ⟨v,w⟩ := e
    exact extractEdge_complete _ (fromCuts_sparse A g) ((fromCuts_out_iff A g v w d).2 he)

#print axioms fromCuts_sparse
#print axioms extract_same_skeleton
#print axioms extract_good
#print axioms fromCuts_extract
#print axioms extract_fromCuts
end DimerEquiv
