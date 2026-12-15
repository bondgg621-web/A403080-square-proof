import Std

namespace DimerProfile

-- A one toggles the cut state; a zero preserves it.
def advance (state bit : Bool) : Bool := xor state bit

def profile (state : Bool) : List Bool → List Bool
  | [] => []
  | bit :: bits => advance state bit :: profile (advance state bit) bits

def terminal (state : Bool) : List Bool → Bool
  | [] => state
  | bit :: bits => terminal (advance state bit) bits

def weight (l : List Bool) : Nat := (l.filter id).length

def pairs : Nat → List Bool
  | 0 => []
  | k + 1 => true :: false :: pairs k

-- The ramp [1,...,2n-1] has no final even-length diagonal.
def ramp : Nat → List Bool
  | 0 => []
  | 1 => [true]
  | k + 2 => true :: false :: ramp (k+1)

def rectangleBits (m n : Nat) : List Bool :=
  pairs n ++ List.replicate (2 * (m-n)) false ++ ramp n

theorem profile_append (s : Bool) (a b : List Bool) :
    profile s (a ++ b) = profile s a ++ profile (terminal s a) b := by
  induction a generalizing s with
  | nil => rfl
  | cons hd tl ih => simp [profile, terminal, ih]

theorem terminal_append (s : Bool) (a b : List Bool) :
    terminal s (a ++ b) = terminal (terminal s a) b := by
  induction a generalizing s with
  | nil => rfl
  | cons hd tl ih => simp [terminal, ih]

theorem weight_append (a b : List Bool) : weight (a++b) = weight a + weight b := by
  simp [weight,List.filter_append]

theorem pairs_eq_ramp_append (n : Nat) (h : 0 < n) :
    pairs n = ramp n ++ [false] := by
  induction n with
  | zero => omega
  | succ n ih =>
    cases n with
    | zero => rfl
    | succ k =>
      change true :: false :: pairs (k+1) = true :: false :: (ramp (k+1) ++ [false])
      rw [ih (by omega)]

theorem terminal_false_list (s : Bool) (l : Nat) :
    terminal s (List.replicate l false) = s := by
  induction l with
  | zero => rfl
  | succ n ih => cases s <;> simp [List.replicate_succ,terminal,advance,ih]

theorem profile_false_list (s : Bool) (l : Nat) :
    profile s (List.replicate l false) = List.replicate l s := by
  induction l with
  | zero => rfl
  | succ n ih => cases s <;> simp [List.replicate_succ,profile,advance,ih]

theorem weight_constant (s : Bool) (l : Nat) :
    weight (List.replicate l s) = if s then l else 0 := by
  induction l with
  | zero => cases s <;> rfl
  | succ n ih =>
    cases s <;> simp [List.replicate_succ,weight] at * <;> omega

def odd (n : Nat) : Bool := decide (n % 2 = 1)

theorem odd_toggle (n : Nat) : odd (n+1) = !odd n := by
  unfold odd
  by_cases h : n%2=1 <;> simp [h] <;> omega

theorem terminal_pairs (s : Bool) (n : Nat) :
    terminal s (pairs n) = xor s (odd n) := by
  induction n generalizing s with
  | zero => cases s <;> rfl
  | succ n ih =>
    rw [odd_toggle]
    cases s <;> simp [pairs,terminal,advance,ih] <;> cases h : odd n <;> rfl

theorem weight_pairs (s : Bool) (n : Nat) :
    weight (profile s (pairs n)) =
      if odd n then (if s then n-1 else n+1) else n := by
  induction n generalizing s with
  | zero => cases s <;> rfl
  | succ n ih =>
    rw [odd_toggle]
    have hp : odd n = true → n ≥ 1 := by
      unfold odd
      simp only [decide_eq_true_eq]
      omega
    cases s <;> cases h : odd n <;> simp [pairs,profile,advance,weight,ih,h] at * <;> omega

theorem final_rectangle_cut_zero (m n : Nat) (hn : 0 < n) :
    terminal false (rectangleBits m n) = false := by
  have h : terminal (odd n) (pairs n) = false := by
    rw [terminal_pairs]
    cases odd n <;> rfl
  rw [pairs_eq_ramp_append n hn, terminal_append] at h
  have hr : terminal (odd n) (ramp n) = false := by
    rw [show ∀ s, terminal s [false] = s by intro s; cases s <;> rfl] at h
    exact h
  simpa [rectangleBits,terminal_append,terminal_false_list,terminal_pairs] using hr

theorem square_cut_weight (n : Nat) (hn : 0 < n) :
    weight (profile false (rectangleBits n n)) = 2*n := by
  have h : terminal (odd n) (pairs n) = false := by
    rw [terminal_pairs]
    cases odd n <;> rfl
  rw [pairs_eq_ramp_append n hn,terminal_append] at h
  have hr : terminal (odd n) (ramp n) = false := by
    rw [show ∀ s, terminal s [false] = s by intro s; cases s <;> rfl] at h
    exact h
  have hw := weight_pairs (odd n) n
  rw [pairs_eq_ramp_append n hn,profile_append,weight_append,hr] at hw
  have hw' : weight (profile (odd n) (ramp n)) =
      if odd n then n-1 else n := by
    cases hO : odd n <;> simp [hO,profile,advance,weight] at hw ⊢ <;> exact hw
  unfold rectangleBits
  simp only [profile_append,weight_append,terminal_append,terminal_pairs,terminal_false_list,
    profile_false_list,weight_constant,weight_pairs, Bool.false_xor, hw']
  cases hO : odd n <;> simp [hO] <;> omega


def rectangleLengths (m n : Nat) : List Nat :=
  List.range' 1 (2*n-1) ++ List.replicate (2*(m-n)+1) (2*n) ++
  (List.range' 1 (2*n-1)).reverse

theorem pair_range (n s : Nat) (h : odd s = true) :
    (List.range' s (2*n)).map odd = pairs n := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    rw [show 2*(n+1) = 2*n+1+1 by omega]
    rw [List.range'_succ]
    simp only [List.map_cons]
    rw [List.range'_succ]
    simp only [List.map_cons]
    rw [h, odd_toggle s, h]
    have hn : odd (s+1+1) = true := by rw [odd_toggle,odd_toggle,h]; rfl
    rw [ih _ hn]
    rfl

theorem ascending_ramp_bits (n : Nat) (hn : 0 < n) :
    (List.range' 1 (2*n-1)).map odd = ramp n := by
  have h := pair_range n 1 rfl
  have hRange : List.range' 1 (2*n) = List.range' 1 (2*n-1) ++ [2*n] := by
    calc
      _ = List.range' 1 ((2*n-1)+1) := by rw [show (2*n-1)+1 = 2*n by omega]
      _ = _ := by rw [List.range'_concat]; simp; omega
  have hOdd : odd (2*n) = false := by unfold odd; simp
  rw [hRange,List.map_append,pairs_eq_ramp_append n hn] at h
  simp only [List.map_cons,List.map_nil,hOdd] at h
  exact List.append_cancel_right h

theorem descending_ramp_bits (n : Nat) (hn : 0 < n) :
    ((List.range' 1 (2*n-1)).reverse).map odd = ramp n := by
  rw [← ascending_ramp_bits n hn]
  apply List.ext_getElem (by simp)
  intro i h₁ h₂
  simp only [List.length_map,List.length_reverse,List.length_range'] at h₁ h₂
  rw [List.getElem_map,List.getElem_map,List.getElem_reverse,List.getElem_range',List.getElem_range']
  unfold odd
  congr 1
  apply propext
  simp only [List.length_range',Nat.one_mul]
  omega

theorem rectangle_lengths_bits (m n : Nat) (hn : 0 < n) :
    (rectangleLengths m n).map odd = rectangleBits m n := by
  have hOdd : odd (2*n) = false := by unfold odd; simp
  simp only [rectangleLengths,List.map_append,List.map_replicate,hOdd,ascending_ramp_bits n hn,
    descending_ramp_bits n hn,rectangleBits,pairs_eq_ramp_append n hn,List.replicate_succ]
  simp [List.append_assoc,hOdd]

theorem actual_square_cut_weight (n : Nat) (hn : 0 < n) :
    weight (profile false ((rectangleLengths n n).map odd)) =
      2*n := by
  rw [rectangle_lengths_bits n n hn, square_cut_weight n hn]


theorem profile_length (s : Bool) (l : List Bool) : (profile s l).length = l.length := by
  induction l generalizing s with
  | nil => rfl
  | cons hd tl ih => simp [profile,ih]

theorem pairs_length (n : Nat) : (pairs n).length = 2*n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [pairs,ih]; omega

theorem ramp_length (n : Nat) (hn : 0 < n) : (ramp n).length = 2*n-1 := by
  have h := pairs_length n
  rw [pairs_eq_ramp_append n hn,List.length_append] at h
  simp at h
  omega

theorem paired_profile_value (s : Bool) (n i r : Nat) (hi : i < n) (hr : r < 2) :
    (profile s (pairs n))[2*i+r]'(by rw [profile_length,pairs_length]; omega) =
      xor s (odd (i+1)) := by
  induction i generalizing n s with
  | zero =>
    cases n with
    | zero => omega
    | succ n =>
      have h : r = 0 ∨ r = 1 := by omega
      rcases h with rfl | rfl <;> cases s <;> rfl
  | succ i ih =>
    cases n with
    | zero => omega
    | succ n =>
      have hi' : i < n := by omega
      have hidx : 2*(i+1)+r = (2*i+r)+1+1 := by omega
      have hval := ih (!s) n hi'
      simp only [hidx,pairs,profile,List.getElem_cons_succ]
      rw [odd_toggle (i+1)]
      cases s <;> cases hs : odd (i+1) <;>
        simpa [advance,hs] using hval

theorem ramp_profile_value (s : Bool) (n i r : Nat) (hi : i < n) (hr : r < 2)
    (hcut : 2*i+r < 2*n-1) :
    (profile s (ramp n))[2*i+r]'(by rw [profile_length,ramp_length n (by omega)]; exact hcut) =
      xor s (odd (i+1)) := by
  have h := paired_profile_value s n i r hi hr
  have hb : 2*i+r < (profile s (ramp n)).length := by
    rw [profile_length,ramp_length n (by omega)]; exact hcut
  simpa only [pairs_eq_ramp_append n (by omega),profile_append,List.getElem_append_left hb] using h


theorem rectangle_profile_decompose (m n : Nat) (hn : 0 < n) :
    profile false ((rectangleLengths m n).map odd) =
      profile false (pairs n) ++ List.replicate (2*(m-n)) (odd n) ++
      profile (odd n) (ramp n) := by
  rw [rectangle_lengths_bits m n hn]
  simp [rectangleBits,profile_append,terminal_append,terminal_pairs,
    terminal_false_list,profile_false_list]

theorem rectangle_profile_plateau_value (m n i : Nat) (hn : 0 < n)
    (hi : i < 2*(m-n)) :
    (profile false ((rectangleLengths m n).map odd))[2*n+i]'(by
      simp only [rectangle_profile_decompose m n hn, List.length_append,
        profile_length,pairs_length,List.length_replicate]
      omega) = odd n := by
  have h : (profile false (pairs n)).length ≤ 2*n+i := by
    rw [profile_length,pairs_length]; omega
  have h₁ : 2*n+i < ((profile false (pairs n)) ++ List.replicate (2*(m-n)) (odd n)).length := by
    simp [profile_length,pairs_length]
    omega
  simp only [rectangle_profile_decompose m n hn,List.getElem_append_left h₁,
    List.getElem_append_right h,List.getElem_replicate]


theorem odd_sum (a b : Nat) : odd (a+b) = xor (odd a) (odd b) := by
  unfold odd
  by_cases ha : a%2=1 <;> by_cases hb : b%2=1 <;> simp [ha,hb] <;> omega

theorem terminal_is_sum (s : Bool) (l : List Nat) :
    terminal s (l.map odd) = xor s (odd l.sum) := by
  induction l generalizing s with
  | nil => cases s <;> rfl
  | cons a as ih =>
    simp only [List.map_cons,terminal,List.sum_cons,odd_sum,ih,advance]
    cases s <;> cases odd a <;> cases odd as.sum <;> rfl

theorem profile_at_index (s : Bool) (l : List Bool) (i : Nat) (hi : i < l.length) :
    (profile s l)[i]'(by exact (profile_length s l).symm ▸ hi) =
      terminal s (l.take (i+1)) := by
  induction l generalizing s i with
  | nil => simp at hi
  | cons hd tl ih =>
    cases i with
    | zero => rfl
    | succ i =>
      simp only [profile, List.getElem_cons_succ, List.take_succ_cons, terminal]
      exact ih _ _ (by simpa using hi)

theorem rectangle_profile_prefix (m n : Nat) (i : Nat)
    (hi : i < (rectangleLengths m n).length) :
    (profile false ((rectangleLengths m n).map odd))[i]'(by
      simpa [profile_length] using hi) =
    odd (((rectangleLengths m n).take (i+1)).sum) := by
  have h := profile_at_index false ((rectangleLengths m n).map odd) i (by simpa using hi)
  simpa only [← List.map_take, terminal_is_sum, Bool.false_xor] using h


theorem rectangle_lengths_length (m n : Nat) (hn : 0 < n) (hm : n ≤ m) :
    (rectangleLengths m n).length = 2*m + (2*n-1) := by
  simp [rectangleLengths]
  omega

theorem rectangle_profile_point (m n i : Nat) (hn : 0 < n) (hm : n ≤ m)
    (hi : i < (rectangleLengths m n).length) :
    (profile false ((rectangleLengths m n).map odd))[i]'(by simpa [profile_length] using hi) =
    if i < 2*n then odd (i/2+1)
    else if i < 2*m then odd n
    else xor (odd n) (odd ((i-2*m)/2+1)) := by
  have hir : i < 2*m + (2*n-1) := by simpa [rectangle_lengths_length m n hn hm] using hi
  have baseLen : (profile false (pairs n)).length = 2*n := by rw [profile_length,pairs_length]
  have sumLen : ((profile false (pairs n)) ++ List.replicate (2*(m-n)) (odd n)).length = 2*m := by
    simp [baseLen]; omega
  by_cases hleft : i < 2*n
  · have htl : i < ((profile false (pairs n)) ++ List.replicate (2*(m-n)) (odd n)).length :=
      by rw [sumLen]; omega
    have hbl : i < (profile false (pairs n)).length := by rw [baseLen]; exact hleft
    have h := paired_profile_value false n (i/2) (i%2) (by omega) (by omega)
    have hmod : 2*(i/2)+(i%2)=i := by omega
    simpa only [rectangle_profile_decompose m n hn,List.getElem_append_left htl,
      List.getElem_append_left hbl, if_pos hleft, Bool.false_xor, hmod] using h
  · by_cases hmid : i < 2*m
    · have he : 2*n+(i-2*n)=i := by omega
      have h := rectangle_profile_plateau_value m n (i-2*n) hn (by omega)
      simpa only [if_neg hleft,if_pos hmid,he] using h
    · have hab : ((profile false (pairs n)) ++ List.replicate (2*(m-n)) (odd n)).length ≤ i :=
        by rw [sumLen]; omega
      have h := ramp_profile_value (odd n) n ((i-2*m)/2) ((i-2*m)%2)
        (by omega) (by omega) (by omega)
      have hmod : 2*((i-2*m)/2)+((i-2*m)%2)=i-2*m := by omega
      simpa only [rectangle_profile_decompose m n hn,List.getElem_append_right hab,sumLen,
        if_neg hleft,if_neg hmid,hmod] using h


theorem rectangle_lengths_at_index (m n i : Nat) (hn : 0 < n) (hm : n ≤ m)
    (hi : i < (rectangleLengths m n).length) :
    (rectangleLengths m n)[i] =
      if i < 2*n-1 then i+1 else if i < 2*m then 2*n else 2*m+2*n-1-i := by
  have hpre : (List.range' 1 (2*n-1) ++ List.replicate (2*(m-n)+1) (2*n)).length = 2*m := by
    simp; omega
  have hra : (List.range' 1 (2*n-1)).length = 2*n-1 := List.length_range'
  by_cases hl : i < 2*n-1
  · have h : i < (List.range' 1 (2*n-1)).length := by rwa [hra]
    have h' : i < (List.range' 1 (2*n-1) ++ List.replicate (2*(m-n)+1) (2*n)).length := by
      rw [hpre]; omega
    simp only [rectangleLengths,List.getElem_append_left h',List.getElem_append_left h,
      List.getElem_range',Nat.one_mul,if_pos hl]
    omega
  · by_cases hp : i < 2*m
    · have h : (List.range' 1 (2*n-1)).length ≤ i := by rw [hra]; omega
      have h' : i < (List.range' 1 (2*n-1) ++ List.replicate (2*(m-n)+1) (2*n)).length := by rwa [hpre]
      simp only [rectangleLengths,List.getElem_append_left h',List.getElem_append_right h,
        List.getElem_replicate,if_neg hl,if_pos hp]
    · have h : (List.range' 1 (2*n-1) ++ List.replicate (2*(m-n)+1) (2*n)).length ≤ i := by
        rw [hpre]; omega
      simp only [rectangleLengths,List.getElem_append_right h,hpre,List.getElem_reverse,
        List.getElem_range',hra,Nat.one_mul,if_neg hl,if_neg hp]
      rw [rectangle_lengths_length m n hn hm] at hi
      omega

def LeftBlockCut (n i : Nat) : Prop :=
  ∃ k : Nat, k < n/2 ∧ (i = 4*k ∨ i = 4*k+1)

def BridgeCut (m n i : Nat) : Prop :=
  odd n = true ∧ 2*n-2 ≤ i ∧ i < 2*m

def RightBlockCut (m n i : Nat) : Prop :=
  ∃ k : Nat, k < n/2 ∧
    (i = 2*m+4*k+(if odd n then 2 else 0) ∨
     i = 2*m+4*k+(if odd n then 2 else 0)+1)

theorem parity_block (i : Nat) : odd (i/2+1) = true ↔ i%4 < 2 := by
  unfold odd
  simp only [decide_eq_true_eq]
  omega

theorem parity_block_false (i : Nat) : odd (i/2+1) = false ↔ 2 ≤ i%4 := by
  have h := parity_block i
  cases hx : odd (i/2+1) <;> simp [hx] at h ⊢ <;> omega

theorem active_cut_partition (m n i : Nat) (hn : 0 < n) (hm : n ≤ m)
    (hi : i < (rectangleLengths m n).length) :
    (profile false ((rectangleLengths m n).map odd))[i]'(by simpa [profile_length] using hi) = true ↔
      LeftBlockCut n i ∨ BridgeCut m n i ∨ RightBlockCut m n i := by
  rw [rectangle_profile_point m n i hn hm hi]
  rw [rectangle_lengths_length m n hn hm] at hi
  have hp : odd n = true ↔ n%2=1 := by simp [odd]
  have hq : odd n = false ↔ n%2=0 := by
    unfold odd
    simp only [decide_eq_false_iff_not]
    omega
  by_cases hl : i < 2*n
  · rw [if_pos hl,parity_block]
    by_cases ho : odd n = true
    · have h := hp.mp ho
      simp only [LeftBlockCut,BridgeCut,RightBlockCut,ho,if_true,true_and]
      constructor
      · intro ha
        by_cases hbefore : i < 2*n-2
        · left
          refine ⟨i/4, by omega, ?_⟩
          omega
        · exact Or.inr (Or.inl ⟨by omega,by omega⟩)
      · rintro (⟨k,hk,hk'⟩ | ⟨hlow,hhi⟩ | ⟨k,hk,hk'⟩) <;> omega
    · have hfalse : odd n = false := by cases h : odd n <;> simp_all
      have h := hq.mp hfalse
      simp only [LeftBlockCut,BridgeCut,RightBlockCut,hfalse,Bool.false_eq_true,false_and,
        false_or,if_false,Nat.add_zero]
      constructor
      · intro ha
        left
        refine ⟨i/4, by omega, ?_⟩
        omega
      · rintro (⟨k,hk,hk'⟩ | ⟨k,hk,hk'⟩) <;> omega
  · rw [if_neg hl]
    by_cases hm' : i < 2*m
    · rw [if_pos hm']
      by_cases ho : odd n = true
      · simp only [LeftBlockCut,BridgeCut,RightBlockCut,ho,if_true,true_and,true_iff]
        exact Or.inr (Or.inl ⟨by omega,hm'⟩)
      · have hfalse : odd n = false := by cases h : odd n <;> simp_all
        have he := hq.mp hfalse
        simp only [LeftBlockCut,BridgeCut,RightBlockCut,hfalse,Bool.false_eq_true,false_and,
          false_or,if_false,Nat.add_zero,false_iff]
        rintro (⟨k,hk,hk'⟩ | ⟨k,hk,hk'⟩) <;> omega
    · rw [if_neg hm']
      by_cases ho : odd n = true
      · have h := hp.mp ho
        rw [ho]
        have hOpp : xor true (odd ((i-2*m)/2+1)) = true ↔ odd ((i-2*m)/2+1)=false := by
          cases odd ((i-2*m)/2+1) <;> decide
        rw [hOpp,parity_block_false]
        simp only [LeftBlockCut,BridgeCut,RightBlockCut,ho,if_true,true_and]
        constructor
        · intro ha
          right; right
          refine ⟨(i-2*m)/4, by omega, ?_⟩
          omega
        · rintro (⟨k,hk,hk'⟩ | ⟨hlow,hhi⟩ | ⟨k,hk,hk'⟩) <;> omega
      · have hfalse : odd n = false := by cases h : odd n <;> simp_all
        have h := hq.mp hfalse
        rw [hfalse,Bool.false_xor,parity_block]
        simp only [LeftBlockCut,BridgeCut,RightBlockCut,hfalse,Bool.false_eq_true,false_and,
          false_or,if_false,Nat.add_zero]
        constructor
        · intro ha
          right
          refine ⟨(i-2*m)/4, by omega, ?_⟩
          omega
        · rintro (⟨k,hk,hk'⟩ | ⟨k,hk,hk'⟩) <;> omega


theorem rectangle_length_of_physical_cut (m n i : Nat) (d : Int)
    (hn : 0 < n) (hm : n ≤ m) (hi : i < (rectangleLengths m n).length)
    (hd : d = (i : Int) + 1 - 2*(n : Int)) :
    ((rectangleLengths m n)[i] : Int) =
      if d < 0 then 2*(n : Int)+d
      else if d ≤ 2*((m : Int)-n) then 2*(n : Int) else 2*(m : Int)-d := by
  rw [rectangle_lengths_at_index m n i hn hm hi]
  rw [rectangle_lengths_length m n hn hm] at hi
  by_cases hleft : i < 2*n-1
  · rw [if_pos hleft,if_pos (by omega : d < 0)]
    omega
  · rw [if_neg hleft,if_neg (by omega : ¬ d < 0)]
    by_cases hmid : i < 2*m
    · rw [if_pos hmid,if_pos (by omega : d ≤ 2*((m : Int)-n))]
      omega
    · rw [if_neg hmid,if_neg (by omega : ¬ d ≤ 2*((m : Int)-n))]
      omega

theorem left_block_cut_lt (n i : Nat) (h : LeftBlockCut n i) :
    i < 2*n - (if odd n then 2 else 0) := by
  obtain ⟨k,hk,hk'⟩ := h
  cases ho : odd n <;> simp [ho] <;> unfold odd at ho <;>
    simp only [decide_eq_false_iff_not,decide_eq_true_eq] at ho <;> omega

theorem right_block_cut_ge (m n i : Nat) (h : RightBlockCut m n i) :
    2*m ≤ i := by
  obtain ⟨k,_,hk⟩ := h
  omega

theorem active_cut_blocks_disjoint (m n i : Nat) (hm : n ≤ m) :
    (LeftBlockCut n i → ¬ BridgeCut m n i ∧ ¬ RightBlockCut m n i) ∧
    (BridgeCut m n i → ¬ RightBlockCut m n i) := by
  constructor
  · intro hl
    have h := left_block_cut_lt n i hl
    constructor
    · intro hb
      obtain ⟨ho,hlo,hhi⟩ := hb
      simp [ho] at h
      omega
    · intro hr
      have h' := right_block_cut_ge m n i hr
      omega
  · intro hb hr
    have h := right_block_cut_ge m n i hr
    exact (Nat.not_lt_of_ge h) hb.2.2


def leftStart (k : Nat) : Nat := 4*k
def rightStart (m n k : Nat) : Nat := 2*m+4*k+(if odd n then 2 else 0)

theorem left_block_lengths (m n k j : Nat) (hn : 0 < n) (hm : n ≤ m) (hk : k < n/2)
    (hj : j < 3) :
    ∃ hi : leftStart k+j < (rectangleLengths m n).length,
    (rectangleLengths m n)[leftStart k+j]'hi = 4*k+j+1 := by
  have hi : leftStart k+j < (rectangleLengths m n).length := by
    rw [rectangle_lengths_length m n hn hm]
    unfold leftStart; omega
  refine ⟨hi,?_⟩
  rw [rectangle_lengths_at_index m n _ hn hm hi]
  by_cases h : leftStart k+j < 2*n-1
  · rw [if_pos h]
    rfl
  · rw [if_neg h,if_pos (by unfold leftStart at *; omega : leftStart k+j < 2*m)]
    unfold leftStart at *
    omega

theorem right_block_lengths (m n k j : Nat) (hn : 0 < n) (hm : n ≤ m) (hk : k < n/2)
    (hj : j < 3) :
    ∃ hi : rightStart m n k+j < (rectangleLengths m n).length,
    (rectangleLengths m n)[rightStart m n k+j]'hi =
      4*(n/2-1-k)+3-j := by
  have hp : odd n = true ↔ n%2=1 := by simp [odd]
  have hq : odd n = false ↔ n%2=0 := by
    unfold odd
    simp only [decide_eq_false_iff_not]
    omega
  have hi : rightStart m n k+j < (rectangleLengths m n).length := by
    rw [rectangle_lengths_length m n hn hm]
    unfold rightStart
    cases h : odd n
    · have hN := hq.mp h; simp; omega
    · have hN := hp.mp h; simp; omega
  refine ⟨hi,?_⟩
  rw [rectangle_lengths_at_index m n _ hn hm hi]
  have h' : 2*m ≤ rightStart m n k+j := by unfold rightStart; omega
  rw [if_neg (by omega : ¬ rightStart m n k+j < 2*n-1),
      if_neg (by omega : ¬ rightStart m n k+j < 2*m)]
  unfold rightStart
  cases h : odd n
  · have hN := hq.mp h; simp; omega
  · have hN := hp.mp h; simp; omega

theorem bridge_lengths (m n j : Nat) (hn : 0 < n) (hm : n ≤ m) (_ho : odd n = true)
    (hj : j ≤ 2*(m-n)+2) :
    ∃ hi : 2*n-2+j < (rectangleLengths m n).length,
    (rectangleLengths m n)[2*n-2+j]'hi =
      if j=0 ∨ j=2*(m-n)+2 then 2*n-1 else 2*n := by
  have hi : 2*n-2+j < (rectangleLengths m n).length := by
    rw [rectangle_lengths_length m n hn hm]
    omega
  refine ⟨hi,?_⟩
  rw [rectangle_lengths_at_index m n _ hn hm hi]
  by_cases h₀ : j=0
  · subst j
    simp only [Nat.add_zero,true_or,if_true]
    rw [if_pos (by omega : 2*n-2 < 2*n-1)]
    omega
  · by_cases h' : j=2*(m-n)+2
    · rw [if_pos (Or.inr h')]
      rw [if_neg (by omega : ¬ 2*n-2+j < 2*n-1),if_neg (by omega : ¬ 2*n-2+j < 2*m)]
      omega
    · simp only [h₀,h',or_self,if_false]
      rw [if_neg (by omega : ¬ 2*n-2+j < 2*n-1),if_pos (by omega : 2*n-2+j < 2*m)]


abbrev Active (m n i : Nat) : Prop := LeftBlockCut n i ∨ BridgeCut m n i ∨ RightBlockCut m n i
abbrev InActive (m n i : Nat) : Prop := 0 < i ∧ Active m n (i-1)

theorem left_incidence (m n k j : Nat) (hm : n ≤ m) (hk : k < n/2) (hj : j < 3) :
    (Active m n (leftStart k+j) ↔ j<2) ∧
    (InActive m n (leftStart k+j) ↔ 0<j) := by
  have hp : odd n = true ↔ n%2=1 := by simp [odd]
  have hq : odd n = false ↔ n%2=0 := by
    unfold odd
    simp only [decide_eq_false_iff_not]
    omega
  unfold InActive Active LeftBlockCut BridgeCut RightBlockCut leftStart
  cases ho : odd n <;> simp only [ho,Bool.false_eq_true,false_and,false_or,true_and,
    if_false,if_true,Nat.add_zero,Nat.zero_add]
  · have hN := hq.mp ho
    constructor
    · constructor
      · rintro (⟨u,hu,he⟩ | ⟨u,hu,he⟩) <;> omega
      · intro h; left; refine ⟨k,hk,?_⟩; omega
    · constructor
      · rintro ⟨hi, ⟨u,hu,he⟩ | ⟨u,hu,he⟩⟩ <;> omega
      · intro h; refine ⟨by omega, Or.inl ⟨k,hk,?_⟩⟩; omega
  · have hN := hp.mp ho
    constructor
    · constructor
      · rintro (⟨u,hu,he⟩ | ⟨hx,hy⟩ | ⟨u,hu,he⟩) <;> omega
      · intro h; left; refine ⟨k,hk,?_⟩; omega
    · constructor
      · rintro ⟨hi, ⟨u,hu,he⟩ | ⟨hx,hy⟩ | ⟨u,hu,he⟩⟩ <;> omega
      · intro h; refine ⟨by omega, Or.inl ⟨k,hk,?_⟩⟩; omega

theorem right_incidence (m n k j : Nat) (hm : n ≤ m) (hk : k < n/2) (hj : j < 3) :
    (Active m n (rightStart m n k+j) ↔ j<2) ∧
    (InActive m n (rightStart m n k+j) ↔ 0<j) := by
  have hp : odd n = true ↔ n%2=1 := by simp [odd]
  have hq : odd n = false ↔ n%2=0 := by
    unfold odd
    simp only [decide_eq_false_iff_not]
    omega
  unfold InActive Active LeftBlockCut BridgeCut RightBlockCut rightStart
  cases ho : odd n <;> simp only [ho,Bool.false_eq_true,false_and,false_or,true_and,
    if_false,if_true,Nat.add_zero,Nat.zero_add]
  · have hN := hq.mp ho
    constructor
    · constructor
      · rintro (⟨u,hu,he⟩ | ⟨u,hu,he⟩) <;> omega
      · intro h; right; refine ⟨k,hk,?_⟩; omega
    · constructor
      · rintro ⟨hi, ⟨u,hu,he⟩ | ⟨u,hu,he⟩⟩ <;> omega
      · intro h; refine ⟨by omega, Or.inr ⟨k,hk,?_⟩⟩; omega
  · have hN := hp.mp ho
    constructor
    · constructor
      · rintro (⟨u,hu,he⟩ | ⟨hx,hy⟩ | ⟨u,hu,he⟩) <;> omega
      · intro h; right; right; refine ⟨k,hk,?_⟩; omega
    · constructor
      · rintro ⟨hi, ⟨u,hu,he⟩ | ⟨hx,hy⟩ | ⟨u,hu,he⟩⟩ <;> omega
      · intro h; refine ⟨by omega, Or.inr (Or.inr ⟨k,hk,?_⟩)⟩; omega

theorem bridge_incidence (m n j : Nat) (hm : n ≤ m) (ho : odd n = true)
    (hj : j ≤ 2*(m-n)+2) :
    (Active m n (2*n-2+j) ↔ j<2*(m-n)+2) ∧
    (InActive m n (2*n-2+j) ↔ 0<j) := by
  have hN : n%2=1 := by simpa [odd] using ho
  unfold InActive Active LeftBlockCut BridgeCut RightBlockCut
  simp only [ho,true_and,if_true]
  constructor
  · constructor
    · rintro (⟨u,hu,he⟩ | ⟨hx,hy⟩ | ⟨u,hu,he⟩) <;> omega
    · intro h; right; left; constructor <;> omega
  · constructor
    · rintro ⟨hi, ⟨u,hu,he⟩ | ⟨hx,hy⟩ | ⟨u,hu,he⟩⟩ <;> omega
    · intro h; refine ⟨by omega, Or.inr (Or.inl ⟨by omega,by omega⟩)⟩


theorem profile_after_prev (s : Bool) (l : List Bool) (i : Nat) (hi : i+1 < l.length) :
    (profile s l)[i+1]'(by rwa [profile_length]) =
    advance ((profile s l)[i]'(by rw [profile_length]; omega)) l[i+1] := by
  induction l generalizing i s with
  | nil => simp at hi
  | cons p l ih =>
    cases i with
    | zero => cases l with
      | nil => simp at hi
      | cons q ls => rfl
    | succ i =>
      simp only [profile,List.getElem_cons_succ]
      apply ih

theorem first_profile (s : Bool) (l : List Bool) (h : 0 < l.length) :
    (profile s l)[0]'(by rwa [profile_length]) = advance s l[0] := by
  cases l with
  | nil => simp at h
  | cons x xs => rfl

theorem inactive_chain_even (m n i : Nat) (hn : 0 < n) (hm : n ≤ m)
    (hi : i < (rectangleLengths m n).length)
    (ho : ¬ Active m n i) (hin : ¬ InActive m n i) :
    (rectangleLengths m n)[i] % 2 = 0 := by
  let L := (rectangleLengths m n).map odd
  have hhere : i < L.length := by simpa [L] using hi
  have h0 : (profile false L)[i]'(by rwa [profile_length]) = false := by
    cases hh : (profile false L)[i]'(by rwa [profile_length])
    · rfl
    · exact False.elim (ho ((active_cut_partition m n i hn hm hi).mp hh))
  have hb : L[i] = false := by
    cases i with
    | zero =>
      have hE := first_profile false L hhere
      exact (by simpa [h0,advance] using hE.symm)
    | succ i =>
      have hprev : i < (rectangleLengths m n).length := by omega
      have h1 : (profile false L)[i]'(by rw [profile_length]; omega) = false := by
        cases hh : (profile false L)[i]'(by rw [profile_length]; omega)
        · rfl
        · exact False.elim (hin ⟨by omega,(active_cut_partition m n i hn hm hprev).mp hh⟩)
      have hrec := profile_after_prev false L i hhere
      simpa [h0,h1,advance] using hrec.symm
  have hbo : odd (rectangleLengths m n)[i] = false := by simpa [L] using hb
  unfold odd at hbo
  simp only [decide_eq_false_iff_not] at hbo
  omega


theorem left_block_index_unique (k a j b : Nat) (hj : j < 3) (hb : b < 3)
    (h : leftStart k+j = leftStart a+b) : k=a ∧ j=b := by
  unfold leftStart at h
  omega

theorem right_block_index_unique (m n k a j b : Nat) (hj : j < 3) (hb : b < 3)
    (h : rightStart m n k+j = rightStart m n a+b) : k=a ∧ j=b := by
  unfold rightStart at h
  omega

theorem diagonal_regions_disjoint (m n : Nat) (hm : n ≤ m) :
    (∀ k j q h : Nat, k<n/2 → j<3 → h<3 →
      leftStart k+j ≠ rightStart m n q+h) ∧
    (odd n=true → ∀ k j t : Nat, k<n/2 → j<3 → t≤2*(m-n)+2 →
      leftStart k+j ≠ 2*n-2+t ∧ rightStart m n k+j ≠ 2*n-2+t) := by
  constructor
  · intro k j q h hk hj hh he
    unfold leftStart rightStart at he
    omega
  · intro ho k j t hk hj ht
    have hN : n%2=1 := by simpa [odd] using ho
    unfold leftStart rightStart
    simp only [ho,if_true]
    constructor <;> omega

theorem active_cut_has_adjacent_diagonals (m n i : Nat) (hm : n ≤ m)
    (h : Active m n i) :
    i+1 < 2*m+(2*n-1) := by
  rcases h with ⟨k,hk,hk'⟩ | ⟨ho,hl,hu⟩ | ⟨k,hk,hk'⟩
  · omega
  · have hN : n%2=1 := by simpa [odd] using ho
    omega
  · have hp : odd n = true ↔ n%2=1 := by simp [odd]
    have hq : odd n = false ↔ n%2=0 := by
      unfold odd
      simp only [decide_eq_false_iff_not]
      omega
    cases ho : odd n
    · have hN := hq.mp ho
      simp [ho] at hk'
      omega
    · have hN := hp.mp ho
      simp [ho] at hk'
      omega

#print axioms left_block_index_unique
#print axioms right_block_index_unique
#print axioms diagonal_regions_disjoint
#print axioms active_cut_has_adjacent_diagonals
#print axioms inactive_chain_even
#print axioms left_incidence
#print axioms right_incidence
#print axioms bridge_incidence
#print axioms left_block_lengths
#print axioms right_block_lengths
#print axioms bridge_lengths
#print axioms rectangle_length_of_physical_cut
#print axioms active_cut_blocks_disjoint
#print axioms rectangle_lengths_at_index
#print axioms active_cut_partition
#print axioms rectangle_profile_point
#print axioms terminal_is_sum
#print axioms rectangle_profile_prefix
#print axioms rectangle_profile_decompose
#print axioms rectangle_profile_plateau_value
#print axioms paired_profile_value
#print axioms ramp_profile_value
#print axioms ascending_ramp_bits
#print axioms descending_ramp_bits
#print axioms rectangle_lengths_bits
#print axioms actual_square_cut_weight
#print axioms square_cut_weight
#print axioms final_rectangle_cut_zero
end DimerProfile
