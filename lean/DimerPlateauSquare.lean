import DimerPlateau
import DimerLocal

namespace DimerPlateauSquare

open DimerPlateau DimerLocal

theorem count_of_nodup {α : Type} [DecidableEq α] (x : α)
    (l : List α) (h : l.Nodup) :
    l.count x = if x ∈ l then 1 else 0 := by
  induction l with
  | nil => simp
  | cons a l ih =>
    obtain ⟨ha,hl⟩ := List.nodup_cons.mp h
    by_cases he : a = x
    · subst a
      simp [ha,List.count_eq_zero_of_not_mem]
    · rw [List.count_cons_of_ne he, ih hl]
      have hn : x ≠ a := Ne.symm he
      simp [hn]

theorem perm_of_nodup_same_mem {α : Type} [DecidableEq α] (l r : List α)
    (hl : l.Nodup) (hr : r.Nodup) (he : ∀ x, x ∈ l ↔ x ∈ r) : l.Perm r := by
  apply List.perm_iff_count.2
  intro a
  simp only [count_of_nodup a l hl, count_of_nodup a r hr, he]

def liftSquare (p : Nat × Nat) : Word := [p]

theorem lift_square_nodup (n : Nat) :
    ((orderedMidPairs n).map liftSquare).Nodup := by
  apply nodup_map_of_inj _ (orderedMidPairs_nodup n)
  intro p q h
  exact (List.cons.inj h).1

theorem square_perm (n : Nat) :
    (enum (2*n) 0).Perm ((orderedMidPairs n).map liftSquare) := by
  apply perm_of_nodup_same_mem _ _ (enum_nodup _ _) (lift_square_nodup n)
  intro w
  constructor
  · intro hw
    obtain ⟨a,_,b,h,rfl⟩ := (mem_enum (2*n) 0 w).1 hw
    apply List.mem_map.2
    exact ⟨(a,b),(orderedMidPairs_mem n a b).2 h,rfl⟩
  · intro hw
    obtain ⟨⟨a,b⟩,hp,rfl⟩ := List.mem_map.1 hw
    have h := (orderedMidPairs_mem n a b).1 hp
    exact (mem_enum ..).2 ⟨a,h.1,b,h,rfl⟩

theorem square_plateau_count (n : Nat) : (enum (2*n) 0).length = n*(n+1) := by
  rw [(square_perm n).length_eq,List.length_map,orderedMidPairs_length]


#print axioms square_plateau_count
end DimerPlateauSquare
