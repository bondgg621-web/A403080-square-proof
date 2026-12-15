import SquareTarget

/- Square-only endpoint accounting. This file does not prove the extremal theorem. -/
namespace SquareEndpointAudit
open DimerCore DimerBridge DimerCuts SquareTarget

abbrev Edge (n : Nat) := Board (side n) (side n) × Board (side n) (side n)

noncomputable def diagFlag (n : Nat) (F : Matching n) (e : Edge n) :=
  diagonalEndpoint n F e.1

theorem mate_diag (n : Nat) (F : Matching n) (v : Board (side n) (side n)) :
    diagonalEndpoint n F (F.mate v) = diagonalEndpoint n F v := by
  classical
  have h : Diagonal (F.mate v).val v.val ↔ Diagonal v.val (F.mate v).val := by
    unfold Diagonal
    omega
  simp only [diagonalEndpoint,F.inv]
  by_cases hv : Diagonal v.val (F.mate v).val
  · simp [hv,h.mpr hv]
  · have hh : ¬ Diagonal (F.mate v).val v.val := fun x => hv (h.mp x)
    simp [hv,hh]

theorem counted_endpoints {n : Nat} (F : Matching n) {es : List (Edge n)}
    (hm : ∀ e ∈ es, F.mate e.1 = e.2) :
    (typedEndpoints es).countP (diagonalEndpoint n F) = 2 * es.countP (diagFlag n F) := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    obtain ⟨v,w⟩ := e
    have he : F.mate v = w := hm (v,w) (by simp)
    have hw : diagonalEndpoint n F w = diagonalEndpoint n F v := he ▸ mate_diag n F v
    have htail := ih (fun a ha => hm a (List.mem_cons_of_mem _ ha))
    change (v :: w :: typedEndpoints es).countP (diagonalEndpoint n F) = _
    simp only [List.countP_cons,diagFlag,hw,htail]
    split <;> simp_all <;> omega

private theorem endpoint_len {α : Type} (es : List (α × α)) :
    (typedEndpoints es).length = 2 * es.length := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    change (e.1 :: e.2 :: typedEndpoints es).length = _
    simp [ih]
    omega

theorem diagonalCount_edges (n : Nat) (F : Matching n) :
    ∃ es : List (Edge n),
    (typedEndpoints es).Perm (boardEnum (2*n) (2*n)) ∧
    (∀ e ∈ es, F.mate e.1 = e.2) ∧
    es.length = (2*n)*(2*n)/2 ∧ diagonalCount n F = es.countP (diagFlag n F) := by
  classical
  obtain ⟨es,hp,hm⟩ := exists_edgeList_cover F (boardEnum (2*n) (2*n))
    (boardEnum_nodup _ _) (fun v _ => mem_boardEnum (2*n) (2*n) (F.mate v))
  have hLen := hp.length_eq
  rw [endpoint_len,boardEnum,List.length_ofFn] at hLen
  have hCount := hp.countP_eq (diagonalEndpoint n F)
  rw [counted_endpoints F hm] at hCount
  refine ⟨es,hp,hm,?_,?_⟩
  · omega
  · unfold diagonalCount
    omega

#print axioms diagonalCount_edges
end SquareEndpointAudit

