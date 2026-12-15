import DimerCuts
import DimerProfile
namespace DimerGeometry

open DimerCore DimerBridge DimerCuts DimerProfile

theorem nodup_ofFn {α : Type} {n : Nat} {f : Fin n → α}
    (inj : ∀ {a b : Fin n}, f a = f b → a=b) :
    (List.ofFn f).Nodup := by
  unfold List.Nodup
  rw [List.pairwise_iff_getElem]
  intro i j hi hj hij
  simp only [List.getElem_ofFn]
  intro h
  exact (Nat.ne_of_lt hij) (congrArg Fin.val (inj h))

theorem perm_of_nodup_mem {α : Type} (a b : List α)
    (na : a.Nodup) (nb : b.Nodup) (mem : ∀ x, x ∈ a ↔ x ∈ b) : a.Perm b := by
  classical
  induction a generalizing b with
  | nil =>
    cases b with
    | nil => exact .nil
    | cons h t => have hh := (mem h).mpr (by simp); simp at hh
  | cons ah atail ih =>
    obtain ⟨hnm,hn⟩ := List.nodup_cons.mp na
    have hab : ah ∈ b := (mem ah).mp (by simp)
    have hp := List.perm_cons_erase hab
    have hb : ∀ x, x ∈ atail ↔ x ∈ b.erase ah := by
      intro x
      rw [nb.mem_erase_iff, ← mem x,List.mem_cons]
      constructor
      · intro hx
        refine ⟨?_,Or.inr hx⟩
        rintro rfl
        exact hnm hx
      · rintro ⟨hne,hx|hx⟩
        · exact False.elim (hne hx)
        · exact hx
    exact ((ih _ hn (nb.erase ah) hb).cons ah).trans hp.symm

def diagSize (H W d : Int) : Nat := (high H W d-low d).toNat
def diagCells (H W d : Int) : List Cell :=
  List.ofFn fun i : Fin (diagSize H W d) => placed d (low d + (i.val : Int))

theorem diagLength (H W d : Int) : (diagCells H W d).length = diagSize H W d := by
  simp [diagCells]

theorem mem_diagCells (H W d : Int) (v : Cell) :
    v ∈ diagCells H W d ↔ onBoard H W v ∧ level v = d := by
  rw [diagCells,List.mem_ofFn]
  constructor
  · rintro ⟨i,rfl⟩
    refine ⟨(board_segment H W d _).mpr ?_,level_placed ..⟩
    have hi := i.isLt
    change i.val < (high H W d-low d).toNat at hi
    constructor <;> omega
  · rintro ⟨hv,hd⟩
    have he : placed d v.1 = v := by rw [← hd,level_position]
    have hv' : onBoard H W (placed d v.1) := by rw [he]; exact hv
    have hB := (board_segment H W d _).mp hv'
    let i := (v.1-low d).toNat
    have hL : i < diagSize H W d := by
      obtain ⟨h₁,h₂⟩ := hB
      unfold diagSize
      dsimp [i]
      omega
    refine ⟨⟨i,hL⟩,?_⟩
    have hJ : low d + (i : Int) = v.1 := by
      obtain ⟨h₁,h₂⟩ := hB
      dsimp [i]
      omega
    rw [hJ,he]

theorem diagNodup (H W d : Int) : (diagCells H W d).Nodup := by
  apply nodup_ofFn
  intro a b h
  have h' := congrArg Prod.fst h
  change low d + (a.val : Int) = low d + (b.val : Int) at h'
  apply Fin.ext
  omega

def cutBase (n : Nat) : Int := 1 - 2*(n : Int)
def cutLength (m n : Nat) : Nat := 2*n + 2*m-1
def rectangleCuts (m n : Nat) : List Int :=
  List.ofFn fun i : Fin (cutLength m n) => cutBase n + (i.val : Int)

theorem cutNodup (m n : Nat) : (rectangleCuts m n).Nodup := by
  apply nodup_ofFn
  intro a b hb
  apply Fin.ext
  omega

theorem mem_rectangleCuts {n m : Nat} (hn : n > 0) (hm : m > 0) (d : Int) :
    d ∈ rectangleCuts m n ↔ cutBase n ≤ d ∧ d < 2*(m : Int) := by
  rw [rectangleCuts,List.mem_ofFn]
  constructor
  · rintro ⟨i,rfl⟩
    have hi := i.isLt
    unfold cutLength at hi
    unfold cutBase
    omega
  · rintro ⟨h₁,h₂⟩
    let i := (d-cutBase n).toNat
    have hI : i < cutLength m n := by
      dsimp [i,cutLength,cutBase] at *
      omega
    exact ⟨⟨i,hI⟩,by dsimp [i]; omega⟩

theorem complete_rectangleCuts {n m : Nat} (hn : n > 0) (hm : m > 0)
    {v : Cell} (hv : onBoard (2*(n : Int)) (2*(m : Int)) v) :
    level v ∈ rectangleCuts m n := by
  apply (mem_rectangleCuts hn hm _).mpr
  obtain ⟨h₁,h₂,h₃,h₄⟩ := hv
  unfold level cutBase
  omega

theorem shape_nodup (H W : Int) (ds : List Int) (hn : ds.Nodup) :
    (ds.flatMap (diagCells H W)).Nodup := by
  induction ds with
  | nil => exact List.Pairwise.nil
  | cons d tail ih =>
    obtain ⟨hD,hnd⟩ := List.nodup_cons.mp hn
    rw [List.flatMap_cons]
    apply List.pairwise_append.mpr
    refine ⟨diagNodup ..,ih hnd,?_⟩
    intro a ha b hb he
    subst b
    obtain ⟨d',hd',hA⟩ := List.mem_flatMap.mp hb
    have h := ((mem_diagCells ..).mp ha).2
    have h' := ((mem_diagCells ..).mp hA).2
    exact hD ((h.symm.trans h') ▸ hd')

theorem boardCells_nodup (H W : Nat) : (boardCells H W).Nodup := by
  unfold boardCells List.Nodup
  apply (boardEnum_nodup H W).map Subtype.val
  intro a b h he
  exact h (Subtype.ext he)

theorem mem_boardCells (H W : Nat) (v : Cell) :
    v ∈ boardCells H W ↔ onBoard (H : Int) (W : Int) v := by
  unfold boardCells
  constructor
  · intro h
    obtain ⟨b,_,rfl⟩ := List.mem_map.mp h
    exact b.property
  · intro h
    exact List.mem_map.mpr ⟨⟨v,h⟩,mem_boardEnum ..,rfl⟩

theorem boardCells_diagonals_perm {n m : Nat} (hn : 0 < n) (hm : 0 < m) :
    (boardCells (2*n) (2*m)).Perm
      ((rectangleCuts m n).flatMap (diagCells (2*(n : Int)) (2*(m : Int)))) := by
  apply perm_of_nodup_mem _ _ (boardCells_nodup ..) (shape_nodup _ _ _ (cutNodup ..))
  intro v
  simp only [mem_boardCells,List.mem_flatMap,mem_diagCells,Int.natCast_mul]
  constructor
  · intro h
    exact ⟨level v,complete_rectangleCuts hn hm h,h,rfl⟩
  · rintro ⟨d,_,h,_⟩
    exact h

theorem rectangleCuts_as_range (m n : Nat) :
    rectangleCuts m n = (List.range (cutLength m n)).map (fun (i : Nat) => cutBase n + (i : Int)) := by
  unfold rectangleCuts
  apply List.ext_getElem (by simp)
  intros
  simp only [List.getElem_ofFn,List.getElem_map,List.getElem_range]

theorem range_filter_le (N i : Nat) :
    (List.range N).filter (fun j => decide (j ≤ i)) = (List.range N).take (i+1) := by
  rw [List.take_range]
  induction N with
  | zero => simp
  | succ N ih =>
    rw [List.range_succ,List.filter_append,ih]
    by_cases h : N ≤ i
    · have h₁ : min (i+1) N = N := by omega
      have h₂ : min (i+1) (N+1) = N+1 := by omega
      simp [h,h₁,h₂,List.range_succ]
    · have h₁ : min (i+1) N = i+1 := by omega
      have h₂ : min (i+1) (N+1) = i+1 := by omega
      simp [h,h₁,h₂]

theorem map_take_eq {α β : Type} (f : α → β) (l : List α) (i : Nat) :
    (l.take i).map f = (l.map f).take i := by
  apply List.ext_getElem (by simp [List.length_take])
  intros
  simp only [List.getElem_map,List.getElem_take]

theorem cuts_filter_eq_take (m n i : Nat) :
    (rectangleCuts m n).filter (fun d => decide (d ≤ cutBase n+(i : Int))) =
      (rectangleCuts m n).take (i+1) := by
  rw [rectangleCuts_as_range,List.filter_map]
  have h : (fun (x : Nat) => decide (cutBase n + (x : Int) ≤ cutBase n + (i : Int))) =
      (fun x => decide (x ≤ i)) := by
    funext j
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    omega
  change ((List.range (cutLength m n)).filter
    (fun (x : Nat) => decide (cutBase n + (x : Int) ≤ cutBase n + (i : Int)))).map
    (fun (x : Nat) => cutBase n + (x : Int)) = _
  rw [h,range_filter_le,map_take_eq]

theorem filter_diags_by_level (H W cut : Int) (ds : List Int) :
    ((ds.flatMap (diagCells H W)).filter (side cut)) =
      (ds.filter (fun d => decide (d ≤ cut))).flatMap (diagCells H W) := by
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    rw [List.flatMap_cons,List.filter_append,ih,List.filter_cons]
    by_cases hd : d ≤ cut
    · simp only [hd,decide_true,if_true,List.flatMap_cons, List.append_cancel_right_eq]
      apply List.filter_eq_self.mpr
      intro a ha
      have hL := ((mem_diagCells ..).mp ha).2
      unfold side
      simp [hL,hd]
    · simp only [hd,decide_false,Bool.false_eq_true,if_false]
      have he : (List.filter (side cut) (diagCells H W d)) = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro a ha
        have hL := ((mem_diagCells ..).mp ha).2
        simp [side,hL,hd]
      rw [he,List.nil_append]

theorem prefix_count_diagonal_sizes {n m : Nat} (hn : n>0) (hm : m>0) (i : Nat) :
    ((boardCells (2*n) (2*m)).filter (side (cutBase n+(i : Int)))).length =
      (((rectangleCuts m n).map (diagSize (2*(n : Int)) (2*(m : Int)))).take (i+1)).sum := by
  rw [((boardCells_diagonals_perm hn hm).filter _).length_eq,filter_diags_by_level,
    cuts_filter_eq_take,List.length_flatMap,← map_take_eq]
  congr 1
  apply List.map_congr_left
  intro _ _
  exact diagLength ..

theorem rectangle_diag_sizes (m n : Nat) (hn : 0<n) (hm : n≤m) :
    (rectangleCuts m n).map (diagSize (2*(n : Int)) (2*(m : Int))) =
      rectangleLengths m n := by
  unfold rectangleCuts rectangleLengths
  apply List.ext_getElem
  · simp [cutLength]; omega
  · intro i hi hj
    rw [List.getElem_map,List.getElem_ofFn]
    simp only [Fin.val_mk]
    have hh : i < cutLength m n := by simpa only [List.length_map,List.length_ofFn] using hi
    let L := List.range' 1 (2*n-1)
    let P := List.replicate (2*(m-n)+1) (2*n)
    let R := L.reverse
    change diagSize (2*(n : Int)) (2*(m : Int)) (cutBase n+(i : Int)) = (L ++ P ++ R)[i]
    simp only [List.append_assoc]
    by_cases hleft : i < 2*n-1
    · have hLi : i < L.length := by simpa [L] using hleft
      rw [List.getElem_append_left hLi]
      simp only [L,List.getElem_range',Nat.one_mul]
      unfold diagSize
      rw [left_ramp_length _ _ _ (by omega) (by unfold cutBase; omega)]
      unfold cutBase
      omega
    · have hLi : L.length ≤ i := by simp [L]; omega
      rw [List.getElem_append_right hLi]
      by_cases hmid : i < 2*m
      · have hPi : i-L.length < P.length := by simp [L,P]; omega
        rw [List.getElem_append_left hPi]
        simp only [P,List.getElem_replicate]
        unfold diagSize
        rw [plateau_length _ _ _ (by unfold cutBase; omega) (by unfold cutBase; omega)]
        omega
      · have hPi : P.length ≤ i-L.length := by simp [L,P]; omega
        rw [List.getElem_append_right hPi]
        simp only [R,List.getElem_reverse,L,List.getElem_range',Nat.one_mul,List.length_range',P,List.length_replicate]
        unfold diagSize
        rw [right_ramp_length _ _ _ (by omega) (by unfold cutBase; omega)]
        unfold cutBase cutLength at *
        omega

theorem actual_prefix_count_eq (m n i : Nat) (hn : 0<n) (hm : n≤m) :
    ((boardCells (2*n) (2*m)).filter (side (cutBase n+(i : Int)))).length =
      ((rectangleLengths m n).take (i+1)).sum := by
  rw [prefix_count_diagonal_sizes hn (by omega),rectangle_diag_sizes m n hn hm]

theorem rectangle_mandatory_counts (m n : Nat) (hn : 0<n) (hm : n≤m) :
    (prefixLoads (2*n) (2*m) (rectangleCuts m n)).map (· % 2) =
      (profile false ((rectangleLengths m n).map odd)).map (fun b => if b then 1 else 0) := by
  have hLen : (rectangleLengths m n).length = cutLength m n := by
    simp [rectangleLengths,cutLength]
    omega
  apply List.ext_getElem
  · simp [prefixLoads,rectangleCuts,profile_length,hLen]
  · intro i hi hj
    have hI : i < (rectangleLengths m n).length := by
      simp [prefixLoads, rectangleCuts, hLen] at *
      exact hi
    simp only [prefixLoads,List.getElem_map,rectangleCuts,List.getElem_ofFn]
    rw [actual_prefix_count_eq m n i hn hm, rectangle_profile_prefix m n i hI]
    unfold odd
    by_cases ho : ((rectangleLengths m n).take (i+1)).sum % 2 = 1 <;> simp [ho] <;> omega

theorem sum_bits_eq_weight (l : List Bool) :
    (l.map (fun b => if b then 1 else 0)).sum = weight l := by
  induction l with
  | nil => rfl
  | cons b bs ih => cases b <;> simp [weight,ih] at * <;> omega

theorem cut_profile_lower_and_saturation (m n : Nat) (hn : 0<n) (hm : n≤m)
    (F : BoardMatching ((2*n : Nat) : Int) ((2*m : Nat) : Int)) :
    ∃ es : List (Board ((2*n : Nat) : Int) ((2*m : Nat) : Int) ×
      Board ((2*n : Nat) : Int) ((2*m : Nat) : Int)),
      (∀ e ∈ es, F.mate e.1 = e.2) ∧
      (endpoints (es.map orientToCells)).Perm (boardCells (2*n) (2*m)) ∧
      (weight (profile false ((rectangleLengths m n).map odd))) ≤ nStraight (es.map orientToCells) ∧
      (nStraight (es.map orientToCells) = (weight (profile false ((rectangleLengths m n).map odd))) →
        (rectangleCuts m n).map (fun d => crossings d (es.map orientToCells)) =
          (profile false ((rectangleLengths m n).map odd)).map (fun b => if b then 1 else 0)) := by
  obtain ⟨es,hM,hC,hL,hS⟩ := actual_straight_lower_and_saturation F
    (rectangleCuts m n) (cutNodup ..)
  have hEq := rectangle_mandatory_counts m n hn hm
  have hWt : cutWeight (prefixLoads (2*n) (2*m) (rectangleCuts m n)) =
      (weight (profile false ((rectangleLengths m n).map odd))) := by
    rw [cutWeight,hEq,sum_bits_eq_weight]
  rw [hWt] at hL hS
  exact ⟨es,hM,hC,hL,fun h => (hS h).trans hEq⟩

#print axioms rectangle_diag_sizes
#print axioms boardCells_diagonals_perm
#print axioms actual_prefix_count_eq
#print axioms cut_profile_lower_and_saturation

end DimerGeometry

