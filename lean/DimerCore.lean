import Std

namespace DimerCore

abbrev Cell := Int × Int

def level (x : Cell) : Int := x.2 - x.1

def Straight (a b : Cell) : Prop :=
  (a.1 = b.1 ∧ (a.2 + 1 = b.2 ∨ b.2 + 1 = a.2)) ∨
  (a.2 = b.2 ∧ (a.1 + 1 = b.1 ∨ b.1 + 1 = a.1))

def Diagonal (a b : Cell) : Prop :=
  (a.1 + 1 = b.1 ∧ a.2 + 1 = b.2) ∨
  (b.1 + 1 = a.1 ∧ b.2 + 1 = a.2)

theorem straight_level {a b : Cell} (h : Straight a b) :
    level a + 1 = level b ∨ level b + 1 = level a := by
  rcases h with ⟨h, h' | h'⟩ | ⟨h, h' | h'⟩ <;> unfold level <;> omega

theorem diagonal_level {a b : Cell} (h : Diagonal a b) :
    level a = level b := by
  rcases h with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> unfold level <;> omega

def side (cut : Int) (p : Cell) : Bool := decide (level p ≤ cut)
def endpointCount (cut : Int) (e : Cell × Cell) : Nat :=
  (if side cut e.1 then 1 else 0) + (if side cut e.2 then 1 else 0)
def crosses (cut : Int) (e : Cell × Cell) : Bool :=
  side cut e.1 != side cut e.2

def tally (cut : Int) (es : List (Cell × Cell)) : Nat :=
  (es.map (endpointCount cut)).sum

def crossings (cut : Int) (es : List (Cell × Cell)) : Nat :=
  (es.filter (crosses cut)).length

theorem cut_parity (cut : Int) (es : List (Cell × Cell)) :
    tally cut es % 2 = crossings cut es % 2 := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    unfold tally at *
    unfold crossings at *
    simp only [List.map_cons, List.sum_cons]

    cases h₁ : side cut e.1 <;> cases h₂ : side cut e.2 <;>
      simp [endpointCount, List.filter_cons, crosses, h₁, h₂] at * <;> omega

theorem a_straight_edge_crosses_one_cut {a b : Cell} {c : Int}
    (h : Straight a b) :
    crosses c (a,b) = true ↔ c = min (level a) (level b) := by
  unfold crosses side
  rcases straight_level h with h' | h'
  · rw [Int.min_eq_left (by omega)]
    by_cases ha : level a ≤ c <;> by_cases hb : level b ≤ c <;>
      simp [ha, hb] <;> omega
  · rw [Int.min_eq_right (by omega)]
    by_cases ha : level a ≤ c <;> by_cases hb : level b ≤ c <;>
      simp [ha, hb] <;> omega

theorem a_diagonal_edge_crosses_no_cut {a b : Cell} (c : Int)
    (h : Diagonal a b) : crosses c (a,b) = false := by
  unfold crosses side
  rw [diagonal_level h]
  simp

def Adjacent (i j : Nat) : Prop := i + 1 = j ∨ j + 1 = i

def PathMate (n : Nat) (f : Nat → Nat) : Prop :=
  ∀ i, i < n → f i < n ∧ Adjacent i (f i) ∧ f (f i) = i

theorem first_pair {n : Nat} {f : Nat → Nat} (hf : PathMate (n+1) f) :
    f 0 = 1 ∧ f 1 = 0 := by
  obtain ⟨_, h, hi⟩ := hf 0 (by omega)
  have hz : f 0 = 1 := by
    unfold Adjacent at h
    omega
  exact ⟨hz, by simpa only [hz] using hi⟩

theorem after_first_pair {n : Nat} {f : Nat → Nat}
    (hf : PathMate (n+2) f) : PathMate n (fun i => f (i+2)-2) := by
  obtain ⟨h0,h1⟩ := first_pair (n:=n+1) hf
  intro i hi
  obtain ⟨hb,ha,hinv⟩ := hf (i+2) (by omega)
  have ht : 2 ≤ f (i+2) := by
    by_cases hp : 2 ≤ f (i+2)
    · exact hp
    · have hz : f (i+2) = 0 ∨ f (i+2) = 1 := by omega
      rcases hz with hz | hz
      · rw [hz,h0] at hinv
        omega
      · rw [hz,h1] at hinv
        omega
  have he : f (i+2) - 2 + 2 = f (i+2) := by omega
  simp only
  refine ⟨by omega, ?_, ?_⟩
  · unfold Adjacent at *
    omega
  · rw [he,hinv]
    omega

theorem path_has_even_length {n : Nat} {f : Nat → Nat} (hf : PathMate n f) :
    n % 2 = 0 := by
  induction n using Nat.strongRecOn generalizing f with
  | ind n ih =>
    match n with
    | 0 => rfl
    | 1 =>
        obtain ⟨hb, _, _⟩ := hf 0 (by omega)
        obtain ⟨he,_⟩ := first_pair (n:=0) hf
        omega
    | k+2 =>
        have h := ih k (by omega) (after_first_pair hf)
        omega

theorem path_mate_unique {n : Nat} {f g : Nat → Nat}
    (hf : PathMate n f) (hg : PathMate n g) (i : Nat) (hi : i < n) :
    f i = g i := by
  induction n using Nat.strongRecOn generalizing f g i with
  | ind n ih =>
    match n with
    | 0 => omega
    | 1 => have he := path_has_even_length hf; omega
    | k+2 =>
      obtain ⟨hf0,hf1⟩ := first_pair (n:=k+1) hf
      obtain ⟨hg0,hg1⟩ := first_pair (n:=k+1) hg
      match i with
      | 0 => exact hf0.trans hg0.symm
      | 1 => exact hf1.trans hg1.symm
      | j+2 =>
        have hf' := after_first_pair hf
        have hg' := after_first_pair hg
        have hj : j < k := by omega
        have he := ih k (by omega) hf' hg' j hj
        have hfadj := (hf (j+2) hi).2.1
        have hgadj := (hg (j+2) hi).2.1
        have hfge : 2 ≤ f (j+2) := by
          have h := (hf (j+2) hi).2.2
          by_cases h' : f (j+2) = 0
          · rw [h',hf0] at h
            omega
          · by_cases h'' : f (j+2) = 1
            · rw [h'',hf1] at h
              omega
            · omega
        have hgge : 2 ≤ g (j+2) := by
          have h := (hg (j+2) hi).2.2
          by_cases h' : g (j+2) = 0
          · rw [h',hg0] at h
            omega
          · by_cases h'' : g (j+2) = 1
            · rw [h'',hg1] at h
              omega
            · omega
        exact (by omega : f (j+2) = g (j+2))

def paired (i : Nat) : Nat := if i % 2 = 0 then i + 1 else i - 1

theorem path_even_exists (n : Nat) (hn : n % 2 = 0) : PathMate n paired := by
  intro i hi
  by_cases h : i % 2 = 0
  · have h' : (i+1) % 2 ≠ 0 := by omega
    simp [paired,h,h',Adjacent]
    omega
  · have h' : (i-1) % 2 = 0 := by omega
    simp [paired,h,h',Adjacent]
    omega

theorem path_mate_iff (n : Nat) : (∃ f, PathMate n f) ↔ n % 2 = 0 :=
  ⟨fun ⟨_,h⟩ => path_has_even_length h, fun h => ⟨paired,path_even_exists n h⟩⟩

#print axioms cut_parity
#print axioms a_straight_edge_crosses_one_cut
#print axioms a_diagonal_edge_crosses_no_cut
#print axioms path_mate_iff
#print axioms path_mate_unique


def endpoints (es : List (Cell × Cell)) : List Cell :=
  es.flatMap (fun e => [e.1,e.2])

theorem tally_endpoints (cut : Int) (es : List (Cell × Cell)) :
    tally cut es = ((endpoints es).filter (side cut)).length := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    unfold tally endpoints at *
    simp only [List.map_cons, List.sum_cons, List.flatMap_cons, List.filter_append,
      List.length_append]
    rw [ih]
    unfold endpointCount
    cases h₁ : side cut e.1 <;> cases h₂ : side cut e.2 <;> simp [h₁,h₂]

theorem crossing_lower_bound {board : List Cell} {es : List (Cell × Cell)}
    (hCover : (endpoints es).Perm board) (cut : Int) :
    (board.filter (side cut)).length % 2 ≤ crossings cut es := by
  have h := cut_parity cut es
  rw [tally_endpoints, (hCover.filter (side cut)).length_eq] at h
  omega

def cutWeight (p : List Nat) : Nat := (p.map (· % 2)).sum

inductive ParityAlign : List Nat → List Nat → Prop where
  | nil : ParityAlign [] []
  | cons {a b : Nat} {as bs : List Nat} : a % 2 = b % 2 → ParityAlign as bs → ParityAlign (a::as) (b::bs)

theorem bound_and_saturation (p h : List Nat)
    (align : ParityAlign p h) :
    cutWeight p ≤ h.sum ∧
    (h.sum = cutWeight p ↔ h = p.map (· % 2)) := by
  induction align with
  | nil => simp [cutWeight]
  | @cons a b as bs hab _ ih =>
    obtain ⟨hLe,hEq⟩ := ih
    unfold cutWeight at *
    simp only [List.sum_cons, List.map_cons, List.cons.injEq]
    constructor
    · omega
    · constructor
      · intro H
        have H₁ : b = a % 2 := by omega
        have H₂ : bs.sum = (as.map (· % 2)).sum := by omega
        exact ⟨H₁,hEq.mp H₂⟩
      · rintro ⟨H₁,H₂⟩
        have := hEq.mpr H₂
        omega

theorem two_removed_segments {n a b : Nat} (h : a < b) (hb : b < 2*n) :
    ((∃ f, PathMate a f) ∧ (∃ f, PathMate (b-a-1) f) ∧
      (∃ f, PathMate (2*n-b-1) f)) ↔ a % 2 = 0 ∧ b % 2 = 1 := by
  simp only [path_mate_iff]
  omega

def triangular : Nat → Nat
  | 0 => 0
  | n+1 => triangular n + (n+1)

theorem local_two_assignment_count (j : Nat) :
    2 * triangular j = j*(j+1) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    calc
      2 * triangular (j+1) = 2*triangular j + 2*(j+1) := by
        simp [triangular, Nat.mul_add]
      _ = (j+1)*(j+1+1) := by
        rw [ih]
        simp only [Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.one_mul]
        omega

#print axioms tally_endpoints
#print axioms crossing_lower_bound
#print axioms bound_and_saturation
#print axioms two_removed_segments
#print axioms local_two_assignment_count


def fac : Nat → Nat
  | 0 => 1
  | n+1 => fac n * (n+1)

def ramp : Nat → Nat
  | 0 => 1
  | n+1 => ramp n * ((2*n+1)*(2*n+2))

theorem ramp_factorial (s : Nat) : ramp s = fac (2*s) := by
  induction s with
  | zero => rfl
  | succ s ih =>
    rw [show 2 * (s+1) = 2*s+1+1 by omega]
    simp only [ramp,ih,fac,Nat.mul_assoc]

theorem odd_square_product (s : Nat) :
    (ramp s)^2 * (2*s+1) * (2*s+2) = fac (2*s) * fac (2*s+2) := by
  rw [ramp_factorial,show 2*s+2 = 2*s+1+1 by omega,fac,fac]
  simp only [Nat.pow_succ,Nat.pow_zero,Nat.one_mul,Nat.mul_assoc]

theorem even_square_product (s : Nat) :
    (ramp s)^2 = (fac (2*s))^2 := by rw [ramp_factorial]

#print axioms ramp_factorial
#print axioms odd_square_product
#print axioms even_square_product


def placed (d r : Int) : Cell := (r,r+d)

theorem next_diagonal_neighbors (d r s : Int) :
    Straight (placed d r) (placed (d+1) s) ↔ s = r ∨ s+1 = r := by
  unfold Straight placed
  omega

theorem prev_diagonal_neighbors (d r s : Int) :
    Straight (placed d r) (placed (d-1) s) ↔ s = r ∨ s = r+1 := by
  unfold Straight placed
  omega

theorem short_neighbor_exists_unique (j r : Nat) (hr : r < 2*j) :
    (∃ s : Nat, s < 2*j-1 ∧ s%2=0 ∧ (s=r ∨ s+1=r)) ∧
    (∀ s t : Nat, s%2=0 → (s=r ∨ s+1=r) →
      t%2=0 → (t=r ∨ t+1=r) → s=t) := by
  constructor
  · refine ⟨r-r%2, ?_, ?_, ?_⟩ <;> omega
  · intro s t hs hs' ht ht'
    omega

theorem long_neighbor_exists_unique (j r : Nat) (hr : r < 2*j) :
    (∃ s : Nat, s < 2*j+1 ∧ s%2=0 ∧ (s=r ∨ s=r+1)) ∧
    (∀ s t : Nat, s%2=0 → (s=r ∨ s=r+1) →
      t%2=0 → (t=r ∨ t=r+1) → s=t) := by
  constructor
  · refine ⟨r+r%2, ?_, ?_, ?_⟩ <;> omega
  · intro s t hs hs' ht ht'
    omega

#print axioms next_diagonal_neighbors
#print axioms prev_diagonal_neighbors
#print axioms short_neighbor_exists_unique
#print axioms long_neighbor_exists_unique

end DimerCore
