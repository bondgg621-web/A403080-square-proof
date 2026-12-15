import DimerPlateau
import DimerBridge

namespace DimerPlateauGeometry

open DimerCore DimerBridge DimerPlateau

def H (n : Nat) : Int := 2*(n : Int)
def W (m : Nat) : Int := 2*(m : Int)
def last (m n : Nat) : Int := W m - H n

theorem right_width_after_last (m n : Nat) : W m - (last m n+1) = H n - 1 := by
  unfold last
  omega

theorem row_on_plateau {m n : Nat} {d : Int} {i : Nat}
    (hd0 : 0 ≤ d) (hd : d ≤ last m n) (hi : i < 2*n) :
    onBoard (H n) (W m) (placed d (i : Int)) := by
  unfold onBoard placed last H W at *
  omega

theorem plateau_row_iff {m n : Nat} {d r : Int}
    (hd0 : 0 ≤ d) (hd : d ≤ last m n) :
    onBoard (H n) (W m) (placed d r) ↔ 0 ≤ r ∧ r < H n := by
  unfold onBoard placed last H W at *
  omega

theorem first_external_pos {m n j : Nat} (hmn : n ≤ m) (hj : j < 2*n-1) :
    onBoard (H n) (W m) (placed (-1) (j+1 : Int)) := by
  unfold onBoard placed H W
  omega

theorem last_external_pos {m n j : Nat} (hmn : n ≤ m) (hj : j < 2*n-1) :
    onBoard (H n) (W m) (placed (last m n+1) (j : Int)) := by
  unfold onBoard placed last H W
  omega

theorem left_join_iff (a j : Nat) :
    Straight (placed (-1) (j+1 : Int)) (placed 0 (a : Int))
      ↔ j = a ∨ j+1 = a := by
  rw [show (0 : Int) = (-1)+1 by decide, next_diagonal_neighbors]
  omega

theorem right_join_iff (m n b j : Nat) :
    Straight (placed (last m n) (b : Int)) (placed (last m n+1) (j : Int))
      ↔ j = b ∨ j+1 = b := by
  rw [next_diagonal_neighbors]
  omega

theorem left_external_unique {m n a : Nat} (hmn : n ≤ m) (ha : a < 2*n) :
    (∃ j : Nat, j < 2*n-1 ∧ j%2=0 ∧
      onBoard (H n) (W m) (placed (-1) (j+1 : Int)) ∧
      Straight (placed (-1) (j+1 : Int)) (placed 0 (a : Int))) ∧
    (∀ j k : Nat, j%2=0 → Straight (placed (-1) (j+1 : Int)) (placed 0 (a : Int)) →
      k%2=0 → Straight (placed (-1) (k+1 : Int)) (placed 0 (a : Int)) → j=k) := by
  obtain ⟨⟨j,hj,he,hs⟩,hu⟩ := short_neighbor_exists_unique n a ha
  refine ⟨⟨j,hj,he,first_external_pos hmn hj,(left_join_iff ..).2 hs⟩,?_⟩
  intro u v hp hp' hq hq'
  exact hu u v hp ((left_join_iff ..).1 hp') hq ((left_join_iff ..).1 hq')

theorem right_external_unique {m n b : Nat} (hmn : n ≤ m) (hb : b < 2*n) :
    (∃ j : Nat, j < 2*n-1 ∧ j%2=0 ∧
      onBoard (H n) (W m) (placed (last m n+1) (j : Int)) ∧
      Straight (placed (last m n) (b : Int)) (placed (last m n+1) (j : Int))) ∧
    (∀ j k : Nat, j%2=0 → Straight (placed (last m n) (b : Int)) (placed (last m n+1) (j : Int)) →
      k%2=0 → Straight (placed (last m n) (b : Int)) (placed (last m n+1) (k : Int)) → j=k) := by
  obtain ⟨⟨j,hj,he,hs⟩,hu⟩ := short_neighbor_exists_unique n b hb
  refine ⟨⟨j,hj,he,last_external_pos hmn hj,(right_join_iff ..).2 hs⟩,?_⟩
  intro u v hp hp' hq hq'
  exact hu u v hp ((right_join_iff ..).1 hp') hq ((right_join_iff ..).1 hq')

theorem inner_cut_iff {m n b q : Nat} {d : Int} (hd0 : 0 ≤ d) (hd : d < last m n) :
    conn (2*n) b q ↔
      onBoard (H n) (W m) (placed (d+1) (q : Int)) ∧
      Straight (placed d (b : Int)) (placed (d+1) (q : Int)) := by
  rw [plateau_row_iff (show 0 ≤ d+1 by omega) (show d+1 ≤ last m n by omega)]
  rw [next_diagonal_neighbors]
  unfold conn H
  omega

theorem geometry_interior_edge {m n b q : Nat} {d : Int}
    (hd0 : 0 ≤ d) (hd : d < last m n) (hb : b < 2*n) (hc : conn (2*n) b q) :
    onBoard (H n) (W m) (placed d (b : Int)) ∧
      onBoard (H n) (W m) (placed (d+1) (q : Int)) ∧
      Straight (placed d (b : Int)) (placed (d+1) (q : Int)) :=
  ⟨row_on_plateau hd0 (by omega) hb,(inner_cut_iff hd0 hd).mp hc⟩


def shortIdx (i : Nat) : Nat := i-i%2

theorem shortIdx_bounds {n i : Nat} (hi : i < 2*n) :
    shortIdx i < 2*n-1 ∧ shortIdx i%2=0 ∧ (shortIdx i=i ∨ shortIdx i+1=i) := by
  unfold shortIdx
  omega

/-- Entry is cut 0 (level -1). Interior cut i+1 has level i; the final
    cut attaches to the short external chain instead of to a further pair. -/
def rawCut (w : Word) : Nat → Option (Cell × Cell)
  | 0 => (w[0]?).map (fun p =>
      (placed (-1) ((shortIdx p.1 : Int)+1), placed 0 (p.1 : Int)))
  | i+1 => match w[i]?,w[i+1]? with
    | some p,some q => some (placed (i : Int) (p.2 : Int),
        placed ((i : Int)+1) (q.1 : Int))
    | some p,none => some (placed (i : Int) (p.2 : Int),
        placed ((i : Int)+1) (shortIdx p.2 : Int))
    | _,_ => none

theorem cut_reads_in {w : Word} {i : Nat} {p : Nat × Nat} (h : w[i]? = some p) :
    (rawCut w i).map (fun e => e.2.1) = some (p.1 : Int) := by
  cases i with
  | zero => simp [rawCut,h,placed]
  | succ i =>
    obtain ⟨hi,_⟩ := List.getElem?_eq_some_iff.mp h
    have hi' : i < w.length := by omega
    simp [rawCut, h, List.getElem?_eq_getElem hi', placed]

theorem cut_reads_out {w : Word} {i : Nat} {p : Nat × Nat} (h : w[i]? = some p) :
    (rawCut w (i+1)).map (fun e => e.1.1) = some (p.2 : Int) := by
  cases h' : w[i+1]? <;> simp [rawCut,h,h',placed]

theorem raw_cut_present {w : Word} (h : 0 < w.length) (j : Nat) :
    rawCut w j ≠ none ↔ j ≤ w.length := by
  cases j with
  | zero => simp [rawCut,List.getElem?_eq_getElem h]
  | succ i =>
    by_cases hi : i < w.length
    · have hle : i+1 ≤ w.length := by omega
      cases h' : w[i+1]? <;> simp [rawCut,List.getElem?_eq_getElem hi,h',hle]
    · have hno : ¬ i+1 ≤ w.length := by omega
      simp [rawCut,List.getElem?_eq_none (by omega : w.length ≤ i),hno]

theorem raw_cut_legal {m n a : Nat} {w : Word}
    (hmn : n ≤ m) (hV : validFrom (2*n) (2*(m-n)) a w)
    {j : Nat} {v u : Cell} (h : rawCut w j = some (v,u)) :
    onBoard (H n) (W m) v ∧ onBoard (H n) (W m) u ∧
      level v = (j : Int)-1 ∧ level u = (j : Int) ∧ Straight v u := by
  obtain ⟨hlen,_,hPair,hConn⟩ := (indexed_valid ..).2 hV
  have hlast : last m n = (2*(m-n) : Nat) := by
    unfold last H W
    omega
  cases j with
  | zero =>
    cases hp : w[0]? with
    | none => simp [rawCut,hp] at h
    | some p =>
      have ha := (hPair p (List.mem_of_getElem? hp)).1
      simp only [rawCut,hp,Option.map_some,Option.some.injEq,Prod.mk.injEq] at h
      obtain ⟨rfl,rfl⟩ := h
      have hh := shortIdx_bounds ha
      refine ⟨first_external_pos hmn hh.1,row_on_plateau (by omega) (by omega) ha,?_,?_,(left_join_iff ..).2 hh.2.2⟩
      · rw [level_placed]; omega
      · rw [level_placed]; omega
  | succ i =>
    cases hp : w[i]? with
    | none => simp [rawCut,hp] at h
    | some p =>
      have hi := (List.getElem?_eq_some_iff.mp hp).1
      have hb := (hPair p (List.mem_of_getElem? hp)).2.1
      cases hq : w[i+1]? with
      | none =>
        have hiK : (i : Int) = last m n := by
          by_cases hlt : i+1 < w.length
          · rw [List.getElem?_eq_getElem hlt] at hq
            cases hq
          · omega
        simp only [rawCut,hp,hq,Option.some.injEq,Prod.mk.injEq] at h
        obtain ⟨rfl,rfl⟩ := h
        have hh := shortIdx_bounds hb
        have hu : onBoard (H n) (W m) (placed ((i : Int)+1) (shortIdx p.2 : Int)) := by
          rw [hiK]; exact last_external_pos hmn hh.1
        refine ⟨row_on_plateau (by omega) (by omega) hb,hu,?_,?_,?_⟩
        · rw [level_placed]; omega
        · rw [level_placed]; omega
        · rw [hiK]; exact (right_join_iff ..).2 hh.2.2
      | some q =>
        have hiK := (List.getElem?_eq_some_iff.mp hq).1
        simp only [rawCut,hp,hq,Option.some.injEq,Prod.mk.injEq] at h
        obtain ⟨rfl,rfl⟩ := h
        obtain ⟨hv,hu,hs⟩ := geometry_interior_edge (m := m) (d := (i : Int))
          (by omega) (by omega) hb (hConn i p q hp hq)
        refine ⟨hv,hu,?_,?_,hs⟩
        · rw [level_placed]; omega
        · rw [level_placed]; omega

theorem raw_cut_injective {u v : Word} (hlen : u.length = v.length)
    (hcut : rawCut u = rawCut v) : u = v := by
  apply List.ext_getElem hlen
  intro i hui hvi
  have hu := List.getElem?_eq_getElem hui
  have hv := List.getElem?_eq_getElem hvi
  have hin := cut_reads_in hu
  have hout := cut_reads_out hu
  rw [hcut,cut_reads_in hv] at hin
  rw [hcut,cut_reads_out hv] at hout
  apply Prod.ext
  · have h := Option.some.inj hin
    omega
  · have h := Option.some.inj hout
    omega

theorem raw_cut_injective_general {u v : Word} (hcut : rawCut u = rawCut v) :
    u = v := by
  cases u with
  | nil =>
    cases v with
    | nil => rfl
    | cons a l =>
      have h := congrFun hcut 0
      simp [rawCut] at h
  | cons a l =>
    cases v with
    | nil =>
      have h := congrFun hcut 0
      simp [rawCut] at h
    | cons b r =>
      have hu : 0 < (a::l).length := by simp
      have hv : 0 < (b::r).length := by simp
      apply raw_cut_injective _ hcut
      apply Nat.le_antisymm
      · apply (raw_cut_present hv _).mp
        rw [← hcut]
        exact (raw_cut_present hu _).mpr (Nat.le_refl _)
      · apply (raw_cut_present hu _).mp
        rw [hcut]
        exact (raw_cut_present hv _).mpr (Nat.le_refl _)

theorem raw_cut_join_distinct {L k a : Nat} {w : Word}
    (hV : validFrom L k a w) {i : Nat} {u v x y : Cell}
    (hin : rawCut w i = some (u,v)) (hout : rawCut w (i+1) = some (x,y)) :
    v ≠ x := by
  cases hp : w[i]? with
  | none => simp [rawCut,hp] at hout
  | some p =>
    have hi := cut_reads_in hp
    have ho := cut_reads_out hp
    rw [hin] at hi
    rw [hout] at ho
    have hi' : v.1 = p.1 := Option.some.inj hi
    have ho' : x.1 = p.2 := Option.some.inj ho
    obtain ⟨_,_,hs,_⟩ := (indexed_valid ..).2 hV
    have hs' := hs p (List.mem_of_getElem? hp)
    intro hh
    have he : p.1=p.2 := by rw [hh,ho'] at hi'; omega
    unfold allowed at hs'
    simp [he] at hs'
    omega

#print axioms raw_cut_join_distinct
#print axioms raw_cut_injective_general
#print axioms raw_cut_injective

#print axioms cut_reads_in
#print axioms cut_reads_out
#print axioms raw_cut_present
#print axioms raw_cut_legal

#print axioms plateau_row_iff
#print axioms left_external_unique
#print axioms right_external_unique
#print axioms inner_cut_iff
#print axioms geometry_interior_edge

end DimerPlateauGeometry
