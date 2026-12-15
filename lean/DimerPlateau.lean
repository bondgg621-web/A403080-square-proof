import Std

namespace DimerPlateau

abbrev Word := List (Nat × Nat)

def allowed (L a b : Nat) : Prop :=
  a < L ∧ b < L ∧ min a b % 2 = 0 ∧ max a b % 2 = 1

def conn (L b q : Nat) : Prop :=
  q < L ∧ (q = b ∨ q + 1 = b)

def exits (L a : Nat) : List Nat :=
  (List.range L).filter (fun b => decide (a < L ∧
    min a b % 2 = 0 ∧ max a b % 2 = 1))

def nexts (L b : Nat) : List Nat :=
  (List.range L).filter (fun q => decide (q = b ∨ q + 1 = b))

theorem mem_exits {L a b : Nat} : b ∈ exits L a ↔ allowed L a b := by
  simp [exits, allowed, and_assoc, and_left_comm]

theorem mem_nexts {L b q : Nat} : q ∈ nexts L b ↔ conn L b q := by
  simp [nexts, conn]

theorem exits_nodup (L a : Nat) : (exits L a).Nodup :=
  List.Pairwise.filter _ List.nodup_range

theorem nexts_nodup (L b : Nat) : (nexts L b).Nodup :=
  List.Pairwise.filter _ List.nodup_range

theorem allowed_distinct {L a b : Nat} (h : allowed L a b) : a ≠ b := by
  rintro rfl
  simp [allowed] at h
  omega

/-- A plateau word with k internal transitions has k+1 chains.
    Each pair gives the chosen incoming and outgoing row indices. -/
def validFrom (L : Nat) : Nat → Nat → Word → Prop
  | 0,a,w => ∃ b, allowed L a b ∧ w = [(a,b)]
  | k+1,a,w => ∃ b q t, allowed L a b ∧ conn L b q ∧
      validFrom L k q t ∧ w = (a,b)::t

def enumFrom (L : Nat) : Nat → Nat → List Word
  | 0,a => (exits L a).map (fun b => [(a,b)])
  | k+1,a => (exits L a).flatMap (fun b =>
      (nexts L b).flatMap (fun q =>
        (enumFrom L k q).map (fun t => (a,b)::t)))

theorem mem_enumFrom (L k a : Nat) (w : Word) :
    w ∈ enumFrom L k a ↔ validFrom L k a w := by
  induction k generalizing a w with
  | zero =>
    simp [enumFrom, validFrom, mem_exits, List.mem_map, eq_comm]
  | succ k ih =>
    simp [enumFrom, validFrom, mem_exits, mem_nexts, List.mem_flatMap,
      List.mem_map, ih, eq_comm]

theorem validFrom_head (L k a : Nat) {w : Word} (h : validFrom L k a w) :
    ∃ b t, w = (a,b)::t := by
  cases k with
  | zero =>
    obtain ⟨b,_,rfl⟩ := h
    exact ⟨b,[],rfl⟩
  | succ k =>
    obtain ⟨b,_,t,_,_,_,rfl⟩ := h
    exact ⟨b,t,rfl⟩

theorem validFrom_length (L k a : Nat) {w : Word} (h : validFrom L k a w) :
    w.length = k+1 := by
  induction k generalizing a w with
  | zero =>
    obtain ⟨b,_,rfl⟩ := h
    rfl
  | succ k ih =>
    obtain ⟨b,q,t,_,_,ht,rfl⟩ := h
    simp [ih q ht]

/-- Constraint form convenient for matching a numbered sequence of physical cuts. -/
def indexed (L k a : Nat) (w : Word) : Prop :=
  w.length = k+1 ∧ w.head?.map Prod.fst = some a ∧
  (∀ p ∈ w, allowed L p.1 p.2) ∧
  (∀ i p q, w[i]? = some p → w[i+1]? = some q → conn L p.2 q.1)

theorem indexed_valid (L k a : Nat) (w : Word) :
    indexed L k a w ↔ validFrom L k a w := by
  unfold indexed
  induction k generalizing a w with
  | zero =>
    cases w with
    | nil =>
      constructor
      · simp
      · rintro ⟨b,_,h⟩
        cases h
    | cons v t =>
      obtain ⟨j,b⟩ := v
      cases t with
      | nil =>
        constructor
        · rintro ⟨_,h₁,h₂,_⟩
          have he : j = a := by simpa using h₁
          subst j
          exact ⟨b,h₂ (a,b) (by simp),rfl⟩
        · rintro ⟨b',h,h⟩
          cases h
          refine ⟨rfl,rfl,?_,?_⟩
          · simp [h]
          · intro i p q he he'
            cases i <;> simp at he'
      | cons v' t =>
        constructor
        · rintro ⟨h,_,_,_⟩
          simp at h
        · rintro ⟨_,_,h⟩
          cases h
  | succ k ih =>
    constructor
    · rintro ⟨hLen,hHd,hA,hC⟩
      cases w with
      | nil => simp at hLen
      | cons p t =>
        obtain ⟨j,b⟩ := p
        have hej : j=a := by simpa using hHd
        subst j
        cases t with
        | nil => simp at hLen
        | cons q u =>
          obtain ⟨c,e⟩ := q
          refine ⟨b,c,(c,e)::u,hA (a,b) (by simp),hC 0 _ _ rfl rfl,(ih c _).1 ?_,rfl⟩
          refine ⟨by simpa using hLen,rfl,?_,?_⟩
          · intro g hg
            exact hA g (List.mem_cons_of_mem _ hg)
          · intro i p q hi hj
            exact hC (i+1) p q hi hj
    · rintro ⟨b,q,t,hA,hC,hV,rfl⟩
      obtain ⟨hLen,hHd,hA',hC'⟩ := (ih q t).2 hV
      refine ⟨by simp [hLen],rfl,?_,?_⟩
      · intro p hp
        rcases List.mem_cons.1 hp with h | h
        · subst p
          exact hA
        · exact hA' p h
      · intro i p p' hi hj
        cases i with
        | zero =>
          have he : p = (a,b) := (Option.some.inj hi).symm
          subst p
          cases t with
          | nil => simp at hj
          | cons x xs =>
            have hx : x = p' := Option.some.inj hj
            subst x
            have hq : p'.1 = q := by simpa using hHd
            simpa [hq] using hC
        | succ i => exact hC' i p p' hi hj

theorem enumFrom_nodup (L k a : Nat) : (enumFrom L k a).Nodup := by
  induction k generalizing a with
  | zero =>
    change ((exits L a).map (fun b => [(a,b)])).Pairwise (· ≠ ·)
    rw [List.pairwise_map]
    exact (exits_nodup L a).imp (by intro b c h he; simp at he; exact h he)
  | succ k ih =>
    change ((exits L a).flatMap _).Pairwise (· ≠ ·)
    rw [List.pairwise_flatMap]
    constructor
    · intro b _
      rw [List.pairwise_flatMap]
      constructor
      · intro q _
        rw [List.pairwise_map]
        exact (ih q).imp (by intro t u h he; exact h (List.cons.inj he).2)
      · refine (nexts_nodup L b).imp ?_
        intro q q' hq x hx y hy hxy
        obtain ⟨x', hx', rfl⟩ := List.mem_map.mp hx
        obtain ⟨y', hy', rfl⟩ := List.mem_map.mp hy
        have ht := (List.cons.inj hxy).2
        obtain ⟨bx,tx,hx''⟩ := validFrom_head L k q ((mem_enumFrom ..).mp hx')
        obtain ⟨by',ty,hy''⟩ := validFrom_head L k q' ((mem_enumFrom ..).mp hy')
        rw [hx'',hy''] at ht
        exact hq (congrArg Prod.fst (List.cons.inj ht).1)
    · refine (exits_nodup L a).imp ?_
      intro b c hb w hw z hz hwz
      obtain ⟨q,_,hq⟩ := List.mem_flatMap.mp hw
      obtain ⟨q',_,hq'⟩ := List.mem_flatMap.mp hz
      obtain ⟨t,_,rfl⟩ := List.mem_map.mp hq
      obtain ⟨u,_,rfl⟩ := List.mem_map.mp hq'
      exact hb (congrArg Prod.snd (List.cons.inj hwz).1)

def enum (L k : Nat) : List Word :=
  (List.range L).flatMap (enumFrom L k)

theorem enum_nodup (L k : Nat) : (enum L k).Nodup := by
  change ((List.range L).flatMap (enumFrom L k)).Pairwise (· ≠ ·)
  rw [List.pairwise_flatMap]
  refine ⟨fun a _ => enumFrom_nodup L k a, (List.nodup_range (n := L)).imp ?_⟩
  intro a a' h w hw w' hw' he
  obtain ⟨b,t,hx⟩ := validFrom_head L k a ((mem_enumFrom ..).mp hw)
  obtain ⟨b',t',hy⟩ := validFrom_head L k a' ((mem_enumFrom ..).mp hw')
  rw [hx,hy] at he
  exact h (congrArg Prod.fst (List.cons.inj he).1)

theorem mem_enum (L k : Nat) (w : Word) :
    w ∈ enum L k ↔ ∃ a, a < L ∧ validFrom L k a w := by
  simp [enum, List.mem_flatMap, mem_enumFrom]

#print axioms mem_enum
#print axioms enum_nodup
end DimerPlateau
