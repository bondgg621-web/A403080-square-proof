import DimerProfile

namespace DimerBlocks
open DimerProfile

inductive BlockKey where
  | left (k : Nat)
  | bridge
  | right (k : Nat)
  deriving DecidableEq, Repr

def Valid (n : Nat) : BlockKey → Prop
  | .left k | .right k => k < n/2
  | .bridge => odd n=true

def start (m n : Nat) : BlockKey → Nat
  | .left k => leftStart k
  | .bridge => 2*n-2
  | .right k => rightStart m n k

def stop (m n : Nat) : BlockKey → Nat
  | .left k => leftStart k+2
  | .bridge => 2*m
  | .right k => rightStart m n k+2

def Chain (m n : Nat) (b : BlockKey) (i : Nat) : Prop :=
  start m n b ≤ i ∧ i ≤ stop m n b

def Cut (m n : Nat) (b : BlockKey) (i : Nat) : Prop :=
  start m n b ≤ i ∧ i < stop m n b

def keys (n : Nat) : List BlockKey :=
  (List.range (n/2)).map BlockKey.left ++
  (if odd n then [BlockKey.bridge] else []) ++
  (List.range (n/2)).map BlockKey.right

@[simp] theorem mem_keys (n : Nat) (b : BlockKey) : b ∈ keys n ↔ Valid n b := by
  cases b <;> cases ho : odd n <;> simp [keys,Valid,ho]

theorem active_iff (m n i : Nat) :
    Active m n i ↔ ∃ b, Valid n b ∧ Cut m n b i := by
  constructor
  · rintro (⟨k,hk,h⟩ | ⟨ho,hl,hu⟩ | ⟨k,hk,h⟩)
    · refine ⟨.left k,hk,?_⟩
      simp only [Cut,start,stop,leftStart]
      omega
    · exact ⟨.bridge,ho,hl,hu⟩
    · refine ⟨.right k,hk,?_⟩
      simp only [Cut,start,stop,rightStart]
      omega
  · rintro ⟨b,hb,h⟩
    cases b with
    | left k =>
      refine Or.inl ⟨k,hb,?_⟩
      simp only [Cut,start,stop,leftStart] at h
      omega
    | bridge => exact Or.inr (Or.inl ⟨hb,h.1,h.2⟩)
    | right k =>
      refine Or.inr (Or.inr ⟨k,hb,?_⟩)
      simp only [Cut,start,stop,rightStart] at h
      omega

theorem chain_key_unique (m n i : Nat) (hm : n≤m) (a b : BlockKey)
    (ha : Valid n a) (hb : Valid n b) (ia : Chain m n a i) (ib : Chain m n b i) :
    a=b := by
  cases a <;> cases b <;> simp [Valid,Chain,start,stop,leftStart,rightStart] at *
  all_goals
    have hp : odd n=true ↔ n%2=1 := by simp [odd]
    by_cases h : odd n=true
    · have ht := hp.mp h
      try simp [h] at *
      omega
    · try simp_all [h]
      try omega

theorem cut_chain (m n i : Nat) (b : BlockKey) (h : Cut m n b i) :
    Chain m n b i ∧ Chain m n b (i+1) := by
  unfold Cut at h
  unfold Chain
  omega

def coord (n i : Nat) : Int := (i : Int)+1-2*(n : Int)

theorem coord_mono (n i j : Nat) : coord n i ≤ coord n j ↔ i≤j := by
  unfold coord
  omega

theorem coord_strict (n i j : Nat) : coord n i < coord n j ↔ i<j := by
  unfold coord
  omega

theorem chain_coord (m n i : Nat) (b : BlockKey) :
    Chain m n b i ↔ coord n (start m n b) ≤ coord n i ∧
      coord n i ≤ coord n (stop m n b) := by
  simp [Chain,coord_mono]

theorem cut_coord (m n i : Nat) (b : BlockKey) :
    Cut m n b i ↔ coord n (start m n b) ≤ coord n i ∧
      coord n i < coord n (stop m n b) := by
  simp [Cut,coord_mono,coord_strict]

theorem keys_nodup (n : Nat) : (keys n).Nodup := by
  have h := @List.nodup_range (n/2)
  unfold List.Nodup at h ⊢
  unfold keys
  cases ho : odd n <;>
    simp [ho,List.pairwise_append,List.pairwise_map,h]

theorem chain_bounds (m n i : Nat) (hn : 0<n) (hm : n≤m) (b : BlockKey)
    (hb : Valid n b) (hi : Chain m n b i) :
    i < (rectangleLengths m n).length := by
  rw [rectangle_lengths_length m n hn hm]
  cases b with
  | left k =>
    simp [Valid,Chain,start,stop,leftStart] at hb hi
    omega
  | bridge =>
    simp [Valid,Chain,start,stop] at hb hi
    omega
  | right k =>
    simp [Valid,Chain,start,stop,rightStart] at hb hi
    have hp : odd n=true ↔ n%2=1 := by simp [odd]
    by_cases h : odd n=true
    · have ht := hp.mp h
      simp [h] at hi
      omega
    · simp [h] at hi
      omega

theorem chain_offset (m n i : Nat) (hm : n≤m) (b : BlockKey) :
    Chain m n b i ↔ ∃ j, j ≤ stop m n b - start m n b ∧ i=start m n b+j := by
  unfold Chain
  constructor
  · intro h
    refine ⟨i-start m n b,?_,?_⟩ <;> omega
  · rintro ⟨j,hj,rfl⟩
    by_cases h : stop m n b < start m n b
    · cases b with
      | left k => simp [start,stop] at h; omega
      | right k => simp [start,stop] at h; omega
      | bridge =>
        simp [start,stop] at *
        omega
    · omega

#print axioms keys_nodup
#print axioms chain_bounds
#print axioms chain_key_unique
#print axioms active_iff
#print axioms chain_coord
#print axioms cut_coord

end DimerBlocks
