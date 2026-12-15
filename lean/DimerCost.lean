import DimerSaturation
namespace DimerCost
open DimerCore DimerBridge DimerCuts DimerGeometry DimerProfile DimerEquiv DimerSaturation

noncomputable def straightVertex {H W : Int} (F : BoardMatching H W) (v : Board H W) : Bool :=
  straightBool (v.val,(F.mate v).val)

noncomputable def cost {H W : Nat} (F : BoardMatching (H:Int) (W:Int)) : Nat :=
  ((boardEnum H W).countP (straightVertex F)) / 2

theorem count_endpoints {H W : Int} {F : BoardMatching H W}
    {es : List (Board H W × Board H W)}
    (hm : ∀ a ∈ es, F.mate a.1 = a.2) :
    (typedEndpoints es).countP (straightVertex F) = 2 * nStraight (es.map orientToCells) := by
  classical
  induction es with
  | nil => rfl
  | cons e es ih =>
    obtain ⟨v,w⟩ := e
    have h1 : F.mate v = w := hm (v,w) (by simp)
    have h2 : F.mate w = v := by rw [← h1,F.inv]
    have hi := ih (fun a ha => hm a (List.mem_cons_of_mem _ ha))
    have hs : Straight v.val w.val ↔ Straight w.val v.val :=
      ⟨straight_symmetric,straight_symmetric⟩
    change (v :: w :: typedEndpoints es).countP (straightVertex F) = _
    simp only [List.countP_cons,List.map_cons,nStraight] at *
    rw [straightVertex,straightVertex,h1,h2,hi]
    simp only [orientToCells, straightBool,← hs]
    split <;> omega


noncomputable def straightCell {H W : Int} (F : BoardMatching H W) (v : Cell) : Bool := by
  classical
  exact if h : onBoard H W v then straightVertex F ⟨v,h⟩ else false

theorem count_cell_map {H W : Int} (F : BoardMatching H W) (t : List (Board H W)) :
    (t.map Subtype.val).countP (straightCell F) = t.countP (straightVertex F) := by
  induction t with
  | nil => rfl
  | cons v t ih =>
    simp only [List.map_cons,List.countP_cons,ih]
    have eq : straightCell F v.val = straightVertex F v := by
      unfold straightCell
      rw [dif_pos v.property]
    rw [eq]

theorem cost_eq_count {H W : Nat} {F : BoardMatching (H:Int) (W:Int)}
    {es : List (Board (H:Int) (W:Int) × Board (H:Int) (W:Int))}
    (hc : (endpoints (es.map orientToCells)).Perm (boardCells H W))
    (hm : ∀ a ∈ es, F.mate a.1 = a.2) :
    cost F = nStraight (es.map orientToCells) := by
  have hh := count_endpoints hm
  rw [endpoints_cell_map,boardCells] at hc
  have hh' := hc.countP_eq (straightCell F)
  rw [count_cell_map,count_cell_map] at hh'
  rw [hh'] at hh
  unfold cost
  omega

theorem lower_and_exact_iff (m n : Nat) (hn : 0<n) (hm : n≤m)
    (F : BoardMatching ((2*n : Nat) : Int) ((2*m : Nat) : Int)) :
    (weight (profile false ((rectangleLengths m n).map odd))) ≤ cost F ∧
    (cost F = (weight (profile false ((rectangleLengths m n).map odd))) ↔
      Sparse F ∧ ∀ i < cutLength m n,
        (extractEdge F (cutBase n + (i:Int))).isSome = forcedAt m n i) := by
  obtain ⟨es,hM,hC,hL,hS⟩ := saturated_iff_forced m n hn hm F
  rw [cost_eq_count hC hM]
  exact ⟨hL,hS⟩

theorem square_lower_and_exact_iff (n : Nat) (hn : 0<n)
    (F : BoardMatching ((2*n : Nat) : Int) ((2*n : Nat) : Int)) :
    2*n ≤ cost F ∧
    (cost F = 2*n ↔ Sparse F ∧ ∀ i < cutLength n n,
      (extractEdge F (cutBase n + (i:Int))).isSome = forcedAt n n i) := by
  simpa only [actual_square_cut_weight n hn] using lower_and_exact_iff n n hn (Nat.le_refl n) F

end DimerCost
