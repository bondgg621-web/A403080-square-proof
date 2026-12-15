import DimerBridge

namespace DimerMasks

open DimerCore DimerBridge

inductive Marks where
  | nil
  | one (a : Int)
  | two (a b : Int)
  deriving DecidableEq

def Hits (M : Marks) (r : Int) : Prop :=
  match M with
  | .nil => False
  | .one a => r = a
  | .two a b => r = a ∨ r = b

def good (lo hi : Int) (M : Marks) : Prop :=
  match M with
  | .nil => (hi-lo).toNat % 2 = 0
  | .one a => lo ≤ a ∧ a < hi ∧ (a-lo).toNat % 2 = 0 ∧ (hi-a-1).toNat % 2 = 0
  | .two a b => lo ≤ a ∧ a < b ∧ b < hi ∧
      (a-lo).toNat % 2 = 0 ∧ (b-a-1).toNat % 2 = 0 ∧ (hi-b-1).toNat % 2 = 0

def seg (lo hi : Int) (M : Marks) (r : Int) : Int × Int :=
  match M with
  | .nil => (lo, hi)
  | .one a => if r < a then (lo, a) else (a+1, hi)
  | .two a b => if r < a then (lo,a) else if r < b then (a+1,b) else (b+1,hi)

theorem seg_contains {lo hi r : Int} {M : Marks}
    (h : good lo hi M) (hl : lo ≤ r) (hu : r < hi) (ho : ¬ Hits M r) :
    (seg lo hi M r).1 ≤ r ∧ r < (seg lo hi M r).2 := by
  cases M <;> simp [good,Hits,seg] at *
  · omega
  · split <;> simp_all <;> omega
  · split <;> simp_all <;> (try split) <;> simp_all <;> omega

theorem seg_even {lo hi r : Int} {M : Marks} (h : good lo hi M) :
    ((seg lo hi M r).2 - (seg lo hi M r).1).toNat % 2 = 0 := by
  cases M <;> simp [good,seg] at *
  · omega
  · split <;> simp_all <;> omega
  · split <;> simp_all <;> (try split) <;> simp_all <;> omega

theorem seg_within {lo hi r t : Int} {M : Marks}
    (h : good lo hi M) (hl : (seg lo hi M r).1 ≤ t) (hu : t < (seg lo hi M r).2) :
    lo ≤ t ∧ t < hi ∧ ¬ Hits M t ∧ seg lo hi M t = seg lo hi M r := by
  cases M with
  | nil =>
    simpa [seg,Hits] using And.intro hl hu
  | one a =>
    simp only [good] at h
    simp only [seg] at hl hu ⊢
    by_cases H : r < a
    · have hh : t < a := by simpa [H] using hu
      simp only [H, if_true, if_false, Prod.fst, Prod.snd] at hl hu
      simp [H,hh,Hits]
      omega
    · have hh : ¬ t < a := by simp [H] at hl; omega
      simp only [H, if_true, if_false, Prod.fst, Prod.snd] at hl hu
      simp [H,hh,Hits]
      omega
  | two a b =>
    simp only [good] at h
    simp only [seg] at hl hu ⊢
    by_cases H₁ : r < a
    · have hh : t < a := by simpa [H₁] using hu
      simp only [H₁, if_true, Prod.fst, Prod.snd] at hl hu
      simp [H₁,hh,Hits]
      omega
    · by_cases H₂ : r < b
      · have htt : ¬ t < a := by simp [H₁,H₂] at hl; omega
        have htb : t < b := by simpa [H₁,H₂] using hu
        simp only [H₁,H₂,if_true,if_false,Prod.fst,Prod.snd] at hl hu
        simp [H₁,H₂,htt,htb,Hits]
        omega
      · have htt : ¬ t < a := by simp [H₁,H₂] at hl; omega
        have htb : ¬ t < b := by simp [H₁,H₂] at hl; omega
        simp only [H₁,H₂,if_true,if_false,Prod.fst,Prod.snd] at hl hu
        simp [H₁,H₂,htt,htb,Hits]
        omega

structure Layout {H W : Int} (S : StraightSkeleton H W) where
  marks : Int → Marks
  goodEvery : ∀ d, good (low d) (high H W d) (marks d)
  describes : ∀ v, S.mate v = none ↔ ¬ Hits (marks (level v.val)) v.val.1

def runOf {H W : Int} {S : StraightSkeleton H W} (A : Layout S) (v : Board H W) :
    DiagonalRun :=
  let d := level v.val
  let segment := seg (low d) (high H W d) (A.marks d) v.val.1
  ⟨d,segment.1,(segment.2-segment.1).toNat,seg_even (A.goodEvery d)⟩

theorem runOf_bounds {H W : Int} {S : StraightSkeleton H W} (A : Layout S)
    (v : Board H W) (hv : S.mate v = none) :
    level v.val = (runOf A v).d ∧ (runOf A v).start ≤ v.val.1 ∧
      v.val.1 < (runOf A v).start + ((runOf A v).length : Int) := by
  have hvB : onBoard H W (placed (level v.val) v.val.1) := by
    rw [level_position]; exact v.property
  obtain ⟨hL,hU⟩ := (board_segment H W _ _).1 hvB
  have hu := (A.describes v).1 hv
  obtain ⟨ha,hb⟩ := seg_contains (A.goodEvery _) hL hU hu
  dsimp [runOf]
  exact ⟨rfl,ha,by omega⟩

theorem runOf_consistent {H W : Int} {S : StraightSkeleton H W} (A : Layout S)
    (v : Board H W) (_hv : S.mate v = none) (i : Nat) (hi : i < (runOf A v).length) :
    ∃ w : Board H W, w.val = placed (runOf A v).d ((runOf A v).start+(i:Int)) ∧
      S.mate w = none ∧ runOf A w = runOf A v := by
  let d := level v.val
  let g := seg (low d) (high H W d) (A.marks d) v.val.1
  let t := g.1 + (i : Int)
  have hi' : i < (g.2-g.1).toNat := hi
  have hLt : g.1 ≤ t := by dsimp [t]; omega
  have hUt : t < g.2 := by dsimp [t]; omega
  obtain ⟨hL,hU,hFree,hSame⟩ := seg_within (A.goodEvery d) hLt hUt
  let w : Board H W := ⟨placed d t, (board_segment H W _ _).2 ⟨hL,hU⟩⟩
  have hwD : level w.val = d := level_placed _ _
  have hwR : w.val.1 = t := rfl
  refine ⟨w,rfl,?_,?_⟩
  · apply (A.describes w).2
    rw [hwD,hwR]
    exact hFree
  · have eqRun (a b : DiagonalRun) (h₁ : a.d = b.d)
        (h₂ : a.start = b.start) (h₃ : a.length = b.length) : a = b := by
        cases a
        cases b
        simp_all
    apply eqRun
    · exact hwD
    · change (seg (low (level w.val)) (high H W (level w.val))
        (A.marks (level w.val)) w.val.1).1 = g.1
      rw [hwD,hwR,hSame]
    · change ((seg (low (level w.val)) (high H W (level w.val))
        (A.marks (level w.val)) w.val.1).2 -
        (seg (low (level w.val)) (high H W (level w.val))
        (A.marks (level w.val)) w.val.1).1).toNat = (g.2-g.1).toNat
      rw [hwD,hwR,hSame]

def layoutCover {H W : Int} {S : StraightSkeleton H W} (A : Layout S) : RunCover S :=
  ⟨runOf A,runOf_bounds A,runOf_consistent A⟩

noncomputable def complete {H W : Int} {S : StraightSkeleton H W} (A : Layout S) :
    BoardMatching H W := reconstructed S (layoutCover A)

theorem complete_has_exactly_given_straights {H W : Int} {S : StraightSkeleton H W}
    (A : Layout S) : skeleton (complete A) = S.mate :=
  reconstructed_has_skeleton S (layoutCover A)

#print axioms seg_contains
#print axioms seg_within
#print axioms seg_even
#print axioms runOf_consistent
#print axioms complete_has_exactly_given_straights

end DimerMasks
