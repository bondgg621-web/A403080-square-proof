import SquareAssembly
import SquareEndpointAudit

namespace SquareProof

open DimerCore DimerBridge DimerCuts SquareTarget SquareEndpointAudit

private theorem count_partition {α : Type} (P : α → Bool) (L : List α) :
    L.countP P + L.countP (fun v => !(P v)) = L.length := by
  induction L with
  | nil => rfl
  | cons a L ih => cases h : P a <;> simp [List.countP_cons,h] <;> omega

private theorem straight_pairs (n : Nat) (F : Matching n) {es : List (Edge n)}
    (hm : ∀ a ∈ es, F.mate a.1 = a.2) :
    (es.map orientToCells).countP straightBool = es.countP (fun e => !(diagFlag n F e)) := by
  classical
  induction es with
  | nil => rfl
  | cons e es ih =>
    have hM := hm e List.mem_cons_self
    have hh := ih (fun a ha => hm a (List.mem_cons_of_mem _ ha))
    have hLegal := F.edge e.1
    rw [hM] at hLegal
    have hEdge : straightBool (orientToCells e) = !(diagFlag n F e) := by
      rcases hLegal with hs | hd
      · have hnd := straight_not_diagonal hs
        simp [straightBool, orientToCells,diagFlag,diagonalEndpoint,hM,hs,hnd]
      · have hns : ¬ Straight e.1.val e.2.val := fun x => straight_not_diagonal x hd
        simp [straightBool, orientToCells,diagFlag,diagonalEndpoint,hM,hd,hns]
    simp only [List.map_cons,List.countP_cons,hEdge,hh]

theorem totalTileCounts (n : Nat) (F : Matching n) :
    diagonalCount n F + DimerCost.cost F = 2*n*n := by
  obtain ⟨es,hp,hM,hLen,hDiag⟩ := diagonalCount_edges n F
  have hc : (endpoints (es.map orientToCells)).Perm (boardCells (2*n) (2*n)) := by
    rw [endpoints_cell_map,boardCells]
    exact hp.map Subtype.val
  have hCost := DimerCost.cost_eq_count (F:=F) hc hM
  unfold nStraight at hCost
  rw [straight_pairs n F hM] at hCost
  have h := count_partition (diagFlag n F) es
  rw [← hDiag,← hCost,hLen] at h
  have hSize : (2*n)*(2*n)/2 = 2*n*n := by
    rw [show (2*n)*(2*n)= (2*n*n)*2 by simp [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm],
      Nat.mul_div_cancel _ (by decide)]
  exact h.trans hSize

private theorem standard_cap (n : Nat) : 2*n*n-2*n = 2*n*(n-1) := by
  rw [Nat.mul_sub_left_distrib,Nat.mul_one]

private theorem square_budget_le_total (n : Nat) (hn : 0<n) :
    2*n ≤ 2*n*n := by
  simpa only [Nat.mul_one] using (Nat.mul_le_mul_left (2*n) (show 1≤n by omega))

theorem diagonalWinner_iff (n : Nat) (hn : 0<n) (F : Matching n) :
    diagonalCount n F = 2*n*(n-1) ↔ DimerCost.cost F = 2*n := by
  have h := totalTileCounts n F
  have hb := square_budget_le_total n hn
  rw [← standard_cap]
  omega

theorem squareBound (n : Nat) (hn : 0<n) (F : Matching n) :
    diagonalCount n F ≤ 2*n*(n-1) := by
  have h := totalTileCounts n F
  have hc := (DimerCost.square_lower_and_exact_iff n hn F).1
  rw [← standard_cap]
  omega

noncomputable def squareCounting (n : Nat) (hn : 0<n) :
    SquareTarget.Bijection (Fin (extremalNumber n))
      {F : Matching n // diagonalCount n F = 2*n*(n-1)} := by
  let f := SquareAssembly.exactStraight n hn
  let g : DimerCountBridge.Bijection {F : Matching n // DimerCost.cost F = 2*n}
      {F : Matching n // diagonalCount n F = 2*n*(n-1)} :=
    ⟨fun F => ⟨F.val,(diagonalWinner_iff n hn F.val).mpr F.property⟩,
      fun F => ⟨F.val,(diagonalWinner_iff n hn F.val).mp F.property⟩,
      fun _ => rfl,fun _ => rfl⟩
  let b := SquareAssembly.compose f g
  exact ⟨b.toFun,b.invFun,b.left_inv,b.right_inv⟩

theorem proof : SquareTarget.Statement := by
  intro n hn
  exact ⟨squareBound n hn,⟨squareCounting n hn⟩⟩

#check proof
#print axioms proof
end SquareProof
