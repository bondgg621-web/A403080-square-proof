import DimerMasks

namespace DimerSystem

open DimerCore DimerBridge DimerMasks

structure CutAssignment (H W : Int) where
  edge : Int → Option (Board H W × Board H W)
  legal : ∀ {d v w}, edge d = some (v,w) →
    level v.val = d ∧ level w.val = d+1 ∧ Straight v.val w.val
  disjoint : ∀ {d a v w}, edge (d-1) = some (a,v) → edge d ≠ some (v,w)

def proposedOut {H W : Int} (A : CutAssignment H W) (v : Board H W) :
    Option (Board H W) := by
  classical
  exact match A.edge (level v.val) with
    | none => none
    | some (a,b) => if a = v then some b else none

def proposedIn {H W : Int} (A : CutAssignment H W) (v : Board H W) :
    Option (Board H W) := by
  classical
  exact match A.edge (level v.val-1) with
    | none => none
    | some (a,b) => if b = v then some a else none

theorem out_iff {H W : Int} (A : CutAssignment H W) (v w : Board H W) :
    proposedOut A v = some w ↔ A.edge (level v.val) = some (v,w) := by
  classical
  unfold proposedOut
  split
  · rename_i h
    rw [h]
    simp
  · rename_i a b h
    rw [h]
    by_cases t : a = v <;> simp [t]

theorem in_iff {H W : Int} (A : CutAssignment H W) (v w : Board H W) :
    proposedIn A v = some w ↔ A.edge (level v.val-1) = some (w,v) := by
  classical
  unfold proposedIn
  split
  · rename_i h
    rw [h]
    simp
  · rename_i a b h
    rw [h]
    by_cases t : b = v
    · simp [t]
    · simp [t,Ne.symm t]

def proposedMate {H W : Int} (A : CutAssignment H W) (v : Board H W) :
    Option (Board H W) := (proposedOut A v).or (proposedIn A v)

theorem proposedMate_none {H W : Int} (A : CutAssignment H W) (v : Board H W) :
    proposedMate A v = none ↔ proposedOut A v = none ∧ proposedIn A v = none := by
  cases h : proposedOut A v <;> simp [proposedMate, h, Option.or]

theorem two_ways_to_propose {H W : Int} (A : CutAssignment H W) {v w : Board H W}
    (h : proposedMate A v = some w) :
    proposedOut A v = some w ∨ proposedIn A v = some w := by
  cases h' : proposedOut A v with
  | none =>
    right
    simpa [proposedMate,h',Option.or] using h
  | some x =>
    left
    simpa [proposedMate,h',Option.or] using h

theorem proposed_out_used {H W : Int} (A : CutAssignment H W) {v w : Board H W}
    (h : proposedOut A v = some w) : proposedMate A v = some w := by
  simp [proposedMate,h,Option.or]

theorem proposed_in_used {H W : Int} (A : CutAssignment H W) {v w : Board H W}
    (h : proposedIn A v = some w) : proposedMate A v = some w := by
  cases h' : proposedOut A v with
  | none => simp [proposedMate,h',h,Option.or]
  | some x =>
    exact False.elim (A.disjoint ((in_iff A v w).1 h) ((out_iff A v x).1 h'))

theorem proposedMate_symm {H W : Int} (A : CutAssignment H W) {v w : Board H W}
    (h : proposedMate A v = some w) : proposedMate A w = some v := by
  rcases two_ways_to_propose A h with h₁ | h₁
  · have he := (out_iff A v w).1 h₁
    have hw := (A.legal he).2.1
    apply proposed_in_used A
    apply (in_iff A w v).2
    have heq : level w.val - 1 = level v.val := by omega
    rw [heq]
    exact he
  · have he := (in_iff A v w).1 h₁
    have hw := (A.legal he).1
    apply proposed_out_used A
    apply (out_iff A w v).2
    rw [hw]
    exact he

def toSkeleton {H W : Int} (A : CutAssignment H W) : StraightSkeleton H W where
  mate := proposedMate A
  legal h := by
    rcases two_ways_to_propose A h with h₁ | h₁
    · exact (A.legal ((out_iff A _ _).1 h₁)).2.2
    · exact straight_symmetric (A.legal ((in_iff A _ _).1 h₁)).2.2
  inverse := proposedMate_symm A

def endpointsAt {H W : Int} (A : CutAssignment H W) (d : Int) :
    Option Int × Option Int :=
  ((A.edge (d-1)).map (fun e => e.2.val.1),(A.edge d).map (fun e => e.1.val.1))

def orderMarks (ins outs : Option Int) : Marks :=
  match ins,outs with
  | none, none => .nil
  | some a, none => .one a
  | none, some b => .one b
  | some a, some b => if a ≤ b then .two a b else .two b a

def marksAt {H W : Int} (A : CutAssignment H W) (d : Int) : Marks :=
  orderMarks (endpointsAt A d).1 (endpointsAt A d).2

theorem hits_order_marks (a b : Option Int) (x : Int) :
    Hits (orderMarks a b) x ↔ a = some x ∨ b = some x := by
  cases a with
  | none => cases b <;> simp [orderMarks,Hits,eq_comm]
  | some a =>
    cases b with
    | none => simp [orderMarks,Hits,eq_comm]
    | some b =>
      by_cases h : a ≤ b <;> simp [orderMarks,Hits,h,eq_comm,or_comm]

theorem cell_identified {H W : Int} {v w : Board H W}
    (hD : level v.val = level w.val) (hR : v.val.1 = w.val.1) : v=w := by
  apply Subtype.ext
  rw [← level_position v.val, ← level_position w.val, hD,hR]

theorem proposedMate_matches_marks {H W : Int} (A : CutAssignment H W) (v : Board H W) :
    proposedMate A v = none ↔ ¬ Hits (marksAt A (level v.val)) v.val.1 := by
  classical
  let d := level v.val
  unfold marksAt
  rw [hits_order_marks, proposedMate_none]
  have hI : (endpointsAt A d).1 = some v.val.1 ↔ proposedIn A v ≠ none := by
    cases h : A.edge (d-1) with
    | none =>
      have hn : proposedIn A v = none := by simp [proposedIn,d,h]
      simp [endpointsAt,h,hn]
    | some e =>
      obtain ⟨a,b⟩ := e
      have hd : level b.val = level v.val := by
        have hh := (A.legal h).2.1
        dsimp [d] at hh
        omega
      by_cases hs : b=v
      · simp [endpointsAt,h,proposedIn,d,hs]
      · have hn : b.val.1 ≠ v.val.1 := fun hr => hs (cell_identified hd hr)
        simp [endpointsAt,h,proposedIn,d,hs,hn]
  have hO : (endpointsAt A d).2 = some v.val.1 ↔ proposedOut A v ≠ none := by
    cases h : A.edge d with
    | none =>
      have hn : proposedOut A v = none := by simp [proposedOut,d,h]
      simp [endpointsAt,h,hn]
    | some e =>
      obtain ⟨a,b⟩ := e
      have hd : level a.val = level v.val := (A.legal h).1
      by_cases hs : a=v
      · simp [endpointsAt,h,proposedOut,d,hs]
      · have hn : a.val.1 ≠ v.val.1 := fun hr => hs (cell_identified hd hr)
        simp [endpointsAt,h,proposedOut,d,hs,hn]
  change _ ↔ ¬ ((endpointsAt A d).1 = some v.val.1 ∨ (endpointsAt A d).2 = some v.val.1)
  rw [hI,hO]
  simp [and_comm]

noncomputable def fromCuts {H W : Int} (A : CutAssignment H W)
    (goodAt : ∀ d, good (low d) (high H W d) (marksAt A d)) : BoardMatching H W :=
  complete (S := toSkeleton A) ⟨marksAt A,goodAt,proposedMate_matches_marks A⟩

theorem fromCuts_straight_skeleton {H W : Int} (A : CutAssignment H W)
    (g : ∀ d, good (low d) (high H W d) (marksAt A d)) :
    skeleton (fromCuts A g) = proposedMate A :=
  complete_has_exactly_given_straights (S := toSkeleton A) ⟨marksAt A,g,proposedMate_matches_marks A⟩

theorem assignments_same_of_same_skeletons {H W : Int} (A B : CutAssignment H W)
    (h : proposedMate A = proposedMate B) : A.edge = B.edge := by
  funext d
  have uses (C D : CutAssignment H W) (hCD : proposedMate C = proposedMate D)
      (v w : Board H W) (he : C.edge d = some (v,w)) : D.edge d = some (v,w) := by
    have hLoc := (C.legal he).1
    have hm : proposedMate C v = some w :=
      proposed_out_used C ((out_iff C v w).2 (by rwa [hLoc]))
    rw [hCD] at hm
    rcases two_ways_to_propose D hm with ho | hi
    · have hh := (out_iff D v w).1 ho
      rwa [hLoc] at hh
    · have hh := (D.legal ((in_iff D v w).1 hi)).2.1
      have hh' := (C.legal he).2.1
      have hw := (D.legal ((in_iff D v w).1 hi)).1
      omega
  cases hA : A.edge d with
  | some z =>
    obtain ⟨v,w⟩ := z
    exact (uses A B h v w hA).symm
  | none =>
    cases hB : B.edge d with
    | none => rfl
    | some z =>
      obtain ⟨v,w⟩ := z
      have hContr := uses B A h.symm v w hB
      rw [hA] at hContr
      cases hContr

theorem fromCuts_injective {H W : Int} (A B : CutAssignment H W)
    (ga : ∀ d, good (low d) (high H W d) (marksAt A d))
    (gb : ∀ d, good (low d) (high H W d) (marksAt B d))
    (h : fromCuts A ga = fromCuts B gb) : A.edge = B.edge := by
  apply assignments_same_of_same_skeletons
  rw [← fromCuts_straight_skeleton A ga, ← fromCuts_straight_skeleton B gb, h]

#print axioms proposedMate_matches_marks
#print axioms fromCuts_straight_skeleton
#print axioms fromCuts_injective

end DimerSystem
