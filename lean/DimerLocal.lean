import DimerCore
namespace DimerLocal

open DimerCore

def crossList (xs : List α) (ys : List β) : List (α × β) :=
  xs.flatMap (fun a => ys.map (fun b => (a,b)))

theorem mem_cross {a : α} {b : β} {xs : List α} {ys : List β} :
    (a,b) ∈ crossList xs ys ↔ a ∈ xs ∧ b ∈ ys := by
  simp [crossList,List.mem_flatMap,List.mem_map]

theorem cross_length (xs : List α) (ys : List β) :
    (crossList xs ys).length = xs.length * ys.length := by
  induction xs with
  | nil => simp [crossList]
  | cons a xs ih =>
    simp only [crossList,List.flatMap_cons,List.length_append,List.length_map] at *
    simp only [List.length_cons,Nat.add_mul,Nat.one_mul]
    omega

theorem nodup_map_of_inj {f : α → β} (hinj : ∀ a b, f a = f b → a = b)
    {xs : List α} (h : xs.Nodup) : (xs.map f).Nodup := by
  unfold List.Nodup at *
  exact List.pairwise_map.mpr (h.imp (fun ha he => ha (hinj _ _ he)))

theorem cross_nodup {xs : List α} {ys : List β} (hx : xs.Nodup) (hy : ys.Nodup) :
    (crossList xs ys).Nodup := by
  induction xs with
  | nil => simp [crossList]
  | cons x xs ih =>
    obtain ⟨hn,ht⟩ := List.nodup_cons.mp hx
    change (ys.map (fun b => (x,b)) ++ crossList xs ys).Pairwise (· ≠ ·)
    refine List.pairwise_append.mpr ⟨nodup_map_of_inj (fun a b h => congrArg Prod.snd h) hy,
      ih ht, ?_⟩
    rintro ⟨a,b⟩ hab ⟨a',b'⟩ hab' he
    obtain ⟨u,_,heu⟩ := List.mem_map.mp hab
    have ha : x = a := congrArg Prod.fst heu
    have ha' : a = a' := congrArg Prod.fst he
    exact hn ((ha.trans ha').symm ▸ (mem_cross.mp hab').1)

structure RampChoice where
  a : Nat
  b : Nat
  -- true means the earlier (even) position is assigned to the short side
  earlierToShort : Bool
  deriving DecidableEq, Repr

def Valid (j : Nat) (x : RampChoice) : Prop :=
  x.a % 2 = 0 ∧ x.b % 2 = 1 ∧ x.a < x.b ∧ x.b < 2*j

def fromTriangle (u v : Nat) (dir : Bool) : RampChoice :=
  ⟨2*u, 2*v+1, dir⟩

theorem fromTriangle_valid (j u v : Nat) (dir : Bool) :
    Valid j (fromTriangle u v dir) ↔ u ≤ v ∧ v < j := by
  simp [Valid,fromTriangle]
  omega

theorem triangle_complete (j : Nat) (x : RampChoice) :
    Valid j x ↔ ∃ u v, u ≤ v ∧ v < j ∧ fromTriangle u v x.earlierToShort = x := by
  constructor
  · rintro ⟨ha,hb,hab,hj⟩
    refine ⟨x.a/2,x.b/2,by omega,by omega,?_⟩
    cases x
    simp only [fromTriangle] at *
    congr <;> omega
  · rintro ⟨u,v,hu,hv,h⟩
    rw [← h]
    exact (fromTriangle_valid _ _ _ _).2 ⟨hu,hv⟩

def rowChoices (v : Nat) : List RampChoice :=
  (crossList (List.range (v+1)) [false,true]).map
    (fun p => fromTriangle p.1 v p.2)

theorem row_mem (v : Nat) (x : RampChoice) :
    x ∈ rowChoices v ↔ ∃ u ≤ v, fromTriangle u v x.earlierToShort = x := by
  unfold rowChoices
  constructor
  · intro h
    obtain ⟨⟨u,t⟩,hp,he⟩ := List.mem_map.mp h
    have hu := List.mem_range.mp (mem_cross.mp hp).1
    have hd : t = x.earlierToShort := congrArg RampChoice.earlierToShort he
    exact ⟨u,by omega,hd ▸ he⟩
  · rintro ⟨u,hu,he⟩
    refine List.mem_map.mpr ⟨(u,x.earlierToShort),mem_cross.mpr ⟨List.mem_range.mpr (by omega),?_⟩,he⟩
    cases x.earlierToShort <;> simp

theorem row_length (v : Nat) : (rowChoices v).length = 2*(v+1) := by
  simp [rowChoices,cross_length,Nat.mul_comm]

theorem row_nodup (v : Nat) : (rowChoices v).Nodup := by
  apply nodup_map_of_inj
  · rintro ⟨u,t⟩ ⟨u',t'⟩ h
    have ha := congrArg RampChoice.a h
    have hd := congrArg RampChoice.earlierToShort h
    simp only [fromTriangle] at ha hd
    exact Prod.ext (by omega) hd
  · apply cross_nodup List.nodup_range
    decide

def rampChoices : Nat → List RampChoice
  | 0 => []
  | j+1 => rampChoices j ++ rowChoices j

theorem ramp_mem (j : Nat) (x : RampChoice) :
    x ∈ rampChoices j ↔ Valid j x := by
  induction j with
  | zero => simp [rampChoices,Valid]
  | succ j ih =>
    rw [rampChoices,List.mem_append,ih,row_mem]
    constructor
    · rintro (⟨a,b,c,d⟩ | ⟨u,hu,he⟩)
      · exact ⟨a,b,c,by omega⟩
      · rw [← he]
        exact (fromTriangle_valid _ _ _ _).2 ⟨hu,by omega⟩
    · intro hx
      by_cases h : x.b < 2*j
      · exact Or.inl ⟨hx.1,hx.2.1,hx.2.2.1,h⟩
      · right
        obtain ⟨u,v,hu,hv,he⟩ := (triangle_complete _ _).1 hx
        have hb : (fromTriangle u v x.earlierToShort).b = x.b := congrArg RampChoice.b he
        simp only [fromTriangle] at hb
        have hvj : v = j := by omega
        exact ⟨u,by omega,hvj ▸ he⟩

theorem ramp_nodup (j : Nat) : (rampChoices j).Nodup := by
  induction j with
  | zero => decide
  | succ j ih =>
    rw [rampChoices]
    refine List.pairwise_append.mpr ⟨ih,row_nodup j,?_⟩
    intro a ha b hb he
    obtain ⟨u,_,hu⟩ := (row_mem j b).1 hb
    have hv := ((ramp_mem j a).1 ha).2.2.2
    have hEq := congrArg RampChoice.b (hu.trans he.symm)
    simp only [fromTriangle] at hEq
    omega

theorem ramp_length (j : Nat) : (rampChoices j).length = j*(j+1) := by
  suffices aux : (rampChoices j).length = 2*triangular j by
    rw [aux,local_two_assignment_count]
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [rampChoices,List.length_append,ih,row_length,triangular,Nat.mul_add]
    omega

theorem ramp_block_exact (j : Nat) :
    ∃ xs : List RampChoice, xs.Nodup ∧ xs.length = j*(j+1) ∧
      ∀ x, x ∈ xs ↔ Valid j x :=
  ⟨rampChoices j, ramp_nodup j, ramp_length j, ramp_mem j⟩

#print axioms triangle_complete
#print axioms ramp_block_exact


-- Coordinates are along chains, increasing in the common diagonal direction.
-- The shorter and longer neighboring chains have lengths 2j-1 and 2j+1.
structure BlockPlacement where
  shortMid : Nat
  longMid : Nat
  shortOuter : Nat
  longOuter : Nat
  deriving DecidableEq, Repr

def PlacementValid (j : Nat) (p : BlockPlacement) : Prop :=
  let a := min p.shortMid p.longMid
  let b := max p.shortMid p.longMid
  a % 2 = 0 ∧ b % 2 = 1 ∧ a < b ∧ b < 2*j ∧
  p.shortOuter < 2*j-1 ∧ p.shortOuter%2=0 ∧
  (p.shortOuter=p.shortMid ∨ p.shortOuter+1=p.shortMid) ∧
  p.longOuter < 2*j+1 ∧ p.longOuter%2=0 ∧
  (p.longOuter=p.longMid ∨ p.longOuter=p.longMid+1)

def placedFromChoice (x : RampChoice) : BlockPlacement :=
  let s := if x.earlierToShort then x.a else x.b
  let l := if x.earlierToShort then x.b else x.a
  ⟨s,l,s-s%2,l+l%2⟩

def choiceFromPlaced (p : BlockPlacement) : RampChoice :=
  ⟨min p.shortMid p.longMid, max p.shortMid p.longMid, p.shortMid < p.longMid⟩

theorem placedFromChoice_valid {j x} (h : Valid j x) :
    PlacementValid j (placedFromChoice x) := by
  rcases x with ⟨a,b,t⟩
  rcases h with ⟨ha,hb,hab,hbj⟩
  change a < b at hab
  have hAB : a ≤ b := by omega
  have hBA : ¬ b ≤ a := by omega
  cases t <;> simp [PlacementValid,placedFromChoice,Nat.min_def,Nat.max_def,hAB,hBA] at * <;>
    omega

theorem choiceFromPlaced_valid {j p} (h : PlacementValid j p) :
    Valid j (choiceFromPlaced p) := by
  exact ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1⟩

theorem choice_placement_inverse {j x} (h : Valid j x) :
    choiceFromPlaced (placedFromChoice x) = x := by
  rcases x with ⟨a,b,t⟩
  rcases h with ⟨_,_,h,_⟩
  change a < b at h
  have h' : ¬ b ≤ a := by omega
  cases t <;> simp [choiceFromPlaced,placedFromChoice,Nat.min_def,Nat.max_def,
    h, h', show ¬ b < a by omega,show a ≤ b by omega]

theorem placement_choice_inverse {j p} (h : PlacementValid j p) :
    placedFromChoice (choiceFromPlaced p) = p := by
  rcases p with ⟨s,l,u,v⟩
  simp only [PlacementValid] at h
  have hu : s-s%2 = u := by obtain ⟨_,_,_,_,_,ha,hb,_,_,_⟩ := h; omega
  have hv : l+l%2 = v := by obtain ⟨_,_,_,_,_,_,_,_,ha,hb⟩ := h; omega
  have hne : s ≠ l := by
    intro he
    subst l
    simpa using h.2.2.1
  by_cases hs : s < l
  · simp [placedFromChoice,choiceFromPlaced,Nat.min_def,Nat.max_def,
      hs,show s ≤ l by omega,hu,hv]
  · simp [placedFromChoice,choiceFromPlaced,Nat.min_def,Nat.max_def,
      hs,show ¬ s ≤ l by omega,hu,hv]

def rampPlacements (j : Nat) : List BlockPlacement :=
  (rampChoices j).map placedFromChoice

theorem ramp_placement_enumerates (j : Nat) :
    (rampPlacements j).Nodup ∧ (rampPlacements j).length = j*(j+1) ∧
      ∀ p, p ∈ rampPlacements j ↔ PlacementValid j p := by
  let f := placedFromChoice
  unfold rampPlacements
  refine ⟨?_, by simp [ramp_length],?_⟩
  · unfold List.Nodup
    apply List.pairwise_map.mpr
    have aux : ∀ xs : List RampChoice, xs.Nodup →
        (∀ a, a ∈ xs → Valid j a) → xs.Pairwise (fun a b => f a ≠ f b) := by
      intro xs h
      induction xs with
      | nil => simp
      | cons a xs ih =>
        intro hValid
        have hn := List.nodup_cons.mp h
        rw [List.pairwise_cons]
        refine ⟨?_,ih hn.2 (fun b hb => hValid b (List.mem_cons_of_mem a hb))⟩
        intro b hb he
        have ha := hValid a List.mem_cons_self
        have hc := hValid b (List.mem_cons_of_mem a hb)
        have eq : a = b := (choice_placement_inverse ha).symm.trans
          ((congrArg choiceFromPlaced he).trans (choice_placement_inverse hc))
        exact hn.1 (eq.symm ▸ hb)
    exact aux _ (ramp_nodup _) (fun a ha => (ramp_mem _ _).1 ha)
  · intro p
    constructor
    · intro h
      obtain ⟨x,hx,he⟩ := List.mem_map.mp h
      exact he ▸ placedFromChoice_valid ((ramp_mem j x).1 hx)
    · intro h
      exact List.mem_map.mpr ⟨choiceFromPlaced p,
        (ramp_mem j _).2 (choiceFromPlaced_valid h),placement_choice_inverse h⟩

#print axioms choice_placement_inverse
#print axioms placement_choice_inverse
#print axioms ramp_placement_enumerates


def multiplyChoices : List (List α) → List (List α)
  | [] => [[]]
  | xs::ls => (crossList xs (multiplyChoices ls)).map (fun p => p.1::p.2)

def picksOneFromEach : List (List α) → List α → Prop
  | [],[] => True
  | xs::xss,a::as => a ∈ xs ∧ picksOneFromEach xss as
  | _,_ => False

theorem multiplyChoices_mem (xs : List (List α)) (p : List α) :
    p ∈ multiplyChoices xs ↔ picksOneFromEach xs p := by
  induction xs generalizing p with
  | nil => cases p <;> simp [multiplyChoices,picksOneFromEach]
  | cons x xs ih =>
    cases p with
    | nil => simp [multiplyChoices,picksOneFromEach]
    | cons a p =>
      simp [multiplyChoices,picksOneFromEach,List.mem_map,mem_cross,ih]

def natProduct : List Nat → Nat
  | [] => 1
  | a::as => a * natProduct as

theorem natProduct_append (xs ys : List Nat) :
    natProduct (xs ++ ys) = natProduct xs * natProduct ys := by
  induction xs with
  | nil => simp [natProduct]
  | cons x xs ih => simp [natProduct,ih,Nat.mul_assoc]

theorem multiplyChoices_length (xs : List (List α)) :
    (multiplyChoices xs).length = natProduct (xs.map List.length) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [multiplyChoices,cross_length,natProduct,ih]

theorem multiplyChoices_nodup (xs : List (List α)) (h : ∀ ys ∈ xs, List.Nodup ys) :
    (multiplyChoices xs).Nodup := by
  induction xs with
  | nil => simp [multiplyChoices]
  | cons x xs ih =>
    rw [multiplyChoices]
    refine nodup_map_of_inj ?_ (cross_nodup (h x List.mem_cons_self)
      (ih (fun a ha => h a (List.mem_cons_of_mem x ha))))
    rintro ⟨x,xs⟩ ⟨y,ys⟩ he
    obtain ⟨ha,hb⟩ := List.cons.inj he
    exact Prod.ext ha hb

def rampSizes (s : Nat) : List Nat := (List.range s).map (fun i => 2*i+1)

theorem rampSizes_succ (s : Nat) :
    rampSizes (s+1) = rampSizes s ++ [2*s+1] := by
  simp [rampSizes,List.range_succ]

theorem ramp_product (s : Nat) :
    natProduct ((rampSizes s).map (fun j => (rampPlacements j).length)) = fac (2*s) := by
  rw [← ramp_factorial]
  induction s with
  | zero => rfl
  | succ s ih =>
    rw [rampSizes_succ,List.map_append,natProduct_append,ih,ramp]
    simp only [List.map_cons,List.map_nil,natProduct,Nat.mul_one]
    rw [(ramp_placement_enumerates (2*s+1)).2.1]

theorem one_ramp_count (s : Nat) :
    (multiplyChoices ((rampSizes s).map rampPlacements)).length = fac (2*s) ∧
    (multiplyChoices ((rampSizes s).map rampPlacements)).Nodup := by
  constructor
  · rw [multiplyChoices_length,← ramp_product s,List.map_map]
    rfl
  · refine multiplyChoices_nodup _ (fun ys h => ?_)
    obtain ⟨j,_,he⟩ := List.mem_map.mp h
    exact he ▸ (ramp_placement_enumerates j).1

#print axioms multiplyChoices_mem
#print axioms multiplyChoices_length
#print axioms multiplyChoices_nodup
#print axioms one_ramp_count


theorem nodup_map_of_inj_on (f : α → β) (xs : List α) (h : xs.Nodup)
    (hinj : ∀ a ∈ xs, ∀ b ∈ xs, f a = f b → a = b) : (xs.map f).Nodup := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    obtain ⟨hna,hns⟩ := List.nodup_cons.mp h
    rw [List.map_cons,List.nodup_cons]
    refine ⟨?_,ih hns (fun x hx y hy eq =>
      hinj x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy) eq)⟩
    intro he
    obtain ⟨b,hb,hfb⟩ := List.mem_map.mp he
    exact hna ((hinj b (List.mem_cons_of_mem _ hb) a List.mem_cons_self hfb) ▸ hb)

def orderedMidPairs (j : Nat) : List (Nat × Nat) :=
  (rampPlacements j).map (fun p => (p.shortMid,p.longMid))

theorem orderedMidPairs_length (j : Nat) : (orderedMidPairs j).length = j*(j+1) := by
  unfold orderedMidPairs
  rw [List.length_map,(ramp_placement_enumerates j).2.1]

theorem orderedMidPairs_nodup (j : Nat) : (orderedMidPairs j).Nodup := by
  unfold orderedMidPairs
  apply nodup_map_of_inj_on _ _ (ramp_placement_enumerates j).1
  intro p hp q hq he
  have hp' := ((ramp_placement_enumerates j).2.2 p).1 hp
  have hq' := ((ramp_placement_enumerates j).2.2 q).1 hq
  have hEnc : choiceFromPlaced p = choiceFromPlaced q := by
    unfold choiceFromPlaced
    rw [show p.shortMid = q.shortMid from congrArg Prod.fst he,
      show p.longMid = q.longMid from congrArg Prod.snd he]
  exact (placement_choice_inverse hp').symm.trans
    ((congrArg placedFromChoice hEnc).trans (placement_choice_inverse hq'))

theorem orderedMidPairs_mem (j a b : Nat) :
    (a,b) ∈ orderedMidPairs j ↔
      a < 2*j ∧ b < 2*j ∧ min a b % 2 = 0 ∧ max a b % 2 = 1 := by
  constructor
  · intro h
    obtain ⟨p,hp,he⟩ := List.mem_map.mp h
    have hp' := ((ramp_placement_enumerates j).2.2 p).1 hp
    simp only [PlacementValid] at hp'
    have ha : p.shortMid = a := congrArg Prod.fst he
    have hb : p.longMid = b := congrArg Prod.snd he
    rw [ha,hb] at hp'
    refine ⟨?_,?_,hp'.1,hp'.2.1⟩ <;>
      have hh := hp'.2.2.2.1 <;> simp only [Nat.max_def] at hh <;> split at hh <;> omega
  · rintro ⟨ha,hb,hm,hM⟩
    let p : BlockPlacement := ⟨a,b,a-a%2,b+b%2⟩
    have hp : PlacementValid j p := by
      change _ ∧ _ ∧ _ ∧ _ ∧ _
      have hmn : min a b < max a b := by
        simp only [Nat.min_def,Nat.max_def] at hm hM ⊢
        by_cases h : a ≤ b <;> simp [h] at hm hM ⊢ <;> omega
      have hmx : max a b < 2*j := by simp [Nat.max_def]; split <;> omega
      refine ⟨hm,hM,hmn,hmx,?_,?_,?_,?_,?_,?_⟩ <;> dsimp [p] <;> omega
    exact List.mem_map.mpr ⟨p,((ramp_placement_enumerates j).2.2 p).2 hp,rfl⟩

#print axioms nodup_map_of_inj_on
#print axioms orderedMidPairs_length
#print axioms orderedMidPairs_nodup
#print axioms orderedMidPairs_mem


def tileSegment (len : Nat) : Prop := ∃ f, PathMate len f

theorem tile_after_one {len a : Nat} (hb : a < len) (ho : len%2=1) :
    (tileSegment a ∧ tileSegment (len-a-1)) ↔ a%2=0 := by
  simp only [tileSegment,path_mate_iff]
  omega

def GeometricAndFillable (j : Nat) (d : Int) (p : BlockPlacement) : Prop :=
  let a := min p.shortMid p.longMid
  let b := max p.shortMid p.longMid
  a < b ∧ b < 2*j ∧ p.shortOuter < 2*j-1 ∧ p.longOuter < 2*j+1 ∧
  Straight (placed d p.shortMid) (placed (d+1) p.shortOuter) ∧
  Straight (placed d p.longMid) (placed (d-1) p.longOuter) ∧
  tileSegment a ∧ tileSegment (b-a-1) ∧ tileSegment (2*j-b-1) ∧
  tileSegment p.shortOuter ∧ tileSegment (2*j-1-p.shortOuter-1) ∧
  tileSegment p.longOuter ∧ tileSegment (2*j+1-p.longOuter-1)

theorem placement_geometry (j : Nat) (d : Int) (p : BlockPlacement) :
    GeometricAndFillable j d p ↔ PlacementValid j p := by
  unfold GeometricAndFillable PlacementValid
  simp only [next_diagonal_neighbors,prev_diagonal_neighbors,tileSegment,path_mate_iff]
  constructor
  · rintro ⟨h₁,h₂,h₃,h₄,hs,hl,ha,hb,hc,hd,he,hf,hg⟩
    refine ⟨ha,by omega,h₁,h₂,h₃,hd,?_,h₄,hf,?_⟩
    · rcases hs with h | h <;> omega
    · rcases hl with h | h <;> omega
  · rintro ⟨ha,hb,h₁,h₂,h₃,hd,hs,h₄,hf,hl⟩
    refine ⟨h₁,h₂,h₃,h₄,?_,?_,ha,by omega,by omega,hd,by omega,hf,by omega⟩
    · rcases hs with h | h <;> omega
    · rcases hl with h | h <;> omega

theorem geometric_block_count (j : Nat) (d : Int) :
    ∃ xs : List BlockPlacement, xs.Nodup ∧ xs.length = j*(j+1) ∧
      ∀ p, p ∈ xs ↔ GeometricAndFillable j d p := by
  obtain ⟨hn,hl,hm⟩ := ramp_placement_enumerates j
  exact ⟨rampPlacements j,hn,hl, fun p => (hm p).trans (placement_geometry j d p).symm⟩

#print axioms placement_geometry
#print axioms geometric_block_count

end DimerLocal




