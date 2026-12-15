import DimerLocal
import DimerSystem

namespace DimerRampEmbed
open DimerCore DimerBridge DimerSystem DimerLocal

-- Flip the sign of the level and exchange board dimensions for the negative ramp.
def flip (p : Cell) : Cell := (p.2,p.1)
theorem level_flip (p : Cell) : level (flip p) = -level p := by
  simp [level,flip]; omega
theorem straight_flip (p q : Cell) : Straight (flip p) (flip q) ↔ Straight p q := by
  unfold Straight flip
  simp only [or_comm]
theorem onBoard_flip (H W : Int) (p : Cell) : onBoard H W (flip p) ↔ onBoard W H p := by
  unfold onBoard flip
  simp only [Prod.fst, Prod.snd]
  omega
theorem straight_swap (p q : Cell) : Straight p q ↔ Straight q p := by
  unfold Straight
  omega

-- W-d is the middle length; the longer line still fits in the row dimension.
def RampBounds (H W d : Int) (j : Nat) : Prop :=
  1 ≤ d ∧ W-d = 2*(j:Int) ∧ 2*(j:Int)+1 ≤ H

theorem three_bounds {H W d : Int} {j : Nat} (h : RampBounds H W d j) :
    ∀ delta : Int, -1 ≤ delta → delta ≤ 1 → ∀ i : Nat,
      onBoard H W (placed (d+delta) i) ↔ (i:Int) < 2*(j:Int)-delta := by
  intro delta hlo hhi i
  unfold RampBounds at h
  unfold onBoard placed
  omega

theorem localBounds {j : Nat} {p : BlockPlacement} (hp : PlacementValid j p) :
    p.shortMid < 2*j ∧ p.longMid < 2*j ∧
    p.shortOuter < 2*j-1 ∧ p.longOuter < 2*j+1 ∧ p.shortMid ≠ p.longMid := by
  simp only [PlacementValid] at hp
  rcases hp with ⟨_,_,hmin,hmax,hs,_,_,hl,_,_⟩
  refine ⟨Nat.lt_of_le_of_lt (Nat.le_max_left ..) hmax,
    Nat.lt_of_le_of_lt (Nat.le_max_right ..) hmax,hs,hl,?_⟩
  intro e
  simp [e] at hmin

def positiveTriple {H W d : Int} {j : Nat} (h : RampBounds H W d j)
    (p : BlockPlacement) (hp : PlacementValid j p) :
    (Board H W × Board H W) × (Board H W × Board H W) := by
  have sm := (localBounds hp).1
  have lm := (localBounds hp).2.1
  have so := (localBounds hp).2.2.1
  have lo := (localBounds hp).2.2.2.1
  exact
    ((⟨placed (d-1) p.longOuter, (three_bounds h (-1) (by omega) (by omega) _).mpr (by omega)⟩,
      ⟨placed d p.longMid, by simpa using (three_bounds h 0 (by omega) (by omega) p.longMid).mpr (by omega)⟩),
     (⟨placed d p.shortMid, by simpa using (three_bounds h 0 (by omega) (by omega) p.shortMid).mpr (by omega)⟩,
      ⟨placed (d+1) p.shortOuter, (three_bounds h 1 (by omega) (by omega) _).mpr (by omega)⟩))

def flipBoard {H W : Int} (p : Board H W) : Board W H :=
  ⟨flip p.val,(onBoard_flip W H p.val).2 p.property⟩

def negativeTriple {H W d : Int} {j : Nat} (h : RampBounds W H d j)
    (p : BlockPlacement) (hp : PlacementValid j p) :
    (Board H W × Board H W) × (Board H W × Board H W) :=
  let t := positiveTriple h p hp
  ((flipBoard t.2.2,flipBoard t.2.1),(flipBoard t.1.2,flipBoard t.1.1))

def pairLegal {H W : Int} (d : Int) (t : Board H W × Board H W) : Prop :=
  level t.1.val = d ∧ level t.2.val = d+1 ∧ Straight t.1.val t.2.val

theorem positiveLegal {H W d : Int} {j : Nat} (h : RampBounds H W d j)
    (p : BlockPlacement) (hp : PlacementValid j p) :
    let t := positiveTriple h p hp
    pairLegal (d-1) t.1 ∧ pairLegal d t.2 ∧ t.1.2 ≠ t.2.1 := by
  have g := (placement_geometry j d p).2 hp
  simp only [GeometricAndFillable] at g
  rcases g with ⟨_,_,_,_,hs,hl,_⟩
  have hm := (localBounds hp).2.2.2.2
  dsimp [positiveTriple,pairLegal]
  refine ⟨⟨level_placed ..,by rw [level_placed]; omega,(straight_swap ..).1 hl⟩,
    ⟨level_placed ..,level_placed ..,hs⟩,?_⟩
  intro e
  have eq := congrArg (fun a : Board H W => a.val.1) e
  simp only [placed] at eq
  omega

def reverseFlipPair {H W : Int} (p : Board H W × Board H W) : Board W H × Board W H :=
  (flipBoard p.2,flipBoard p.1)

theorem reverseFlipPair_legal {H W d : Int} {p : Board H W × Board H W}
    (h : pairLegal d p) : pairLegal (-d-1) (reverseFlipPair p) := by
  rcases h with ⟨h₁,h₂,h₃⟩
  simp only [pairLegal,reverseFlipPair,flipBoard,level_flip,h₁,h₂]
  refine ⟨by omega,by omega,(straight_flip ..).2 ((straight_swap ..).1 h₃)⟩

theorem flipBoard_flip {H W : Int} (p : Board H W) : flipBoard (flipBoard p) = p := by
  apply Subtype.ext
  rfl

theorem negativeLegal {H W d : Int} {j : Nat} (h : RampBounds W H d j)
    (p : BlockPlacement) (hp : PlacementValid j p) :
    let t := negativeTriple h p hp
    pairLegal (-d-1) t.1 ∧ pairLegal (-d) t.2 ∧ t.1.2 ≠ t.2.1 := by
  obtain ⟨ha,hb,hne⟩ := positiveLegal h p hp
  exact ⟨reverseFlipPair_legal hb,
    (show - (d-1)-1 = -d by omega) ▸ reverseFlipPair_legal ha, fun eq =>
      by
      apply hne
      have ee := congrArg flipBoard eq
      change flipBoard (flipBoard (positiveTriple h p hp).2.1) =
        flipBoard (flipBoard (positiveTriple h p hp).1.2) at ee
      simpa only [flipBoard_flip] using ee.symm⟩

abbrev Triple (H W : Int) := (Board H W × Board H W) × (Board H W × Board H W)

def positiveDecode {H W : Int} (t : Triple H W) : BlockPlacement :=
  ⟨t.2.1.val.1.toNat, t.1.2.val.1.toNat, t.2.2.val.1.toNat, t.1.1.val.1.toNat⟩

-- Reading columns on the negative ramp is precisely the shifted row index:
-- its physical coordinate is (i+d,i) at level -d.
def negativeDecode {H W : Int} (t : Triple H W) : BlockPlacement :=
  ⟨t.1.2.val.2.toNat, t.2.1.val.2.toNat, t.1.1.val.2.toNat, t.2.2.val.2.toNat⟩

theorem positive_decode_encode {H W d : Int} {j : Nat} (h : RampBounds H W d j)
    (p : BlockPlacement) (hp : PlacementValid j p) :
    positiveDecode (positiveTriple h p hp) = p := by
  cases p
  simp [positiveDecode,positiveTriple,placed]

theorem negative_decode_encode {H W d : Int} {j : Nat} (h : RampBounds W H d j)
    (p : BlockPlacement) (hp : PlacementValid j p) :
    negativeDecode (negativeTriple h p hp) = p := by
  cases p
  simp [negativeDecode,negativeTriple,flipBoard,flip,positiveTriple,placed]

theorem row_index {H W d : Int} (v : Board H W) (hd : level v.val = d) :
    placed d v.val.1.toNat = v.val := by
  have hv := v.property.1
  rw [Int.toNat_of_nonneg hv, ← hd, level_position]

theorem positive_encode_decode {H W d : Int} {j : Nat} (h : RampBounds H W d j)
    (t : Triple H W) (hl : pairLegal (d-1) t.1) (hr : pairLegal d t.2)
    (hv : PlacementValid j (positiveDecode t)) :
    positiveTriple h (positiveDecode t) hv = t := by
  rcases t with ⟨⟨a,b⟩,⟨c,e⟩⟩
  have hb : level b.val = d := by have := hl.2.1; dsimp at this; omega
  apply Prod.ext
  · apply Prod.ext
    · apply Subtype.ext
      exact row_index a hl.1
    · apply Subtype.ext
      exact row_index b hb
  · apply Prod.ext
    · apply Subtype.ext
      exact row_index c hr.1
    · apply Subtype.ext
      exact row_index e hr.2.1

def flipTriple {H W : Int} (t : Triple H W) : Triple W H :=
  (reverseFlipPair t.2, reverseFlipPair t.1)

theorem flipTriple_flip {H W : Int} (t : Triple H W) : flipTriple (flipTriple t) = t := by
  rcases t with ⟨⟨a,b⟩,⟨c,d⟩⟩
  simp [flipTriple,reverseFlipPair,flipBoard_flip]

theorem negative_encode_decode {H W d : Int} {j : Nat} (h : RampBounds W H d j)
    (t : Triple H W) (hl : pairLegal (-d-1) t.1) (hr : pairLegal (-d) t.2)
    (hv : PlacementValid j (negativeDecode t)) :
    negativeTriple h (negativeDecode t) hv = t := by
  have h₁ := reverseFlipPair_legal hr
  have h₂ := reverseFlipPair_legal hl
  change pairLegal (- -d - 1) (flipTriple t).1 at h₁
  change pairLegal (- (-d-1) - 1) (flipTriple t).2 at h₂
  rw [show - -d-1 = d-1 by omega] at h₁
  rw [show - (-d-1)-1 = d by omega] at h₂
  have q := positive_encode_decode h (flipTriple t) h₁ h₂ hv
  change flipTriple (positiveTriple h (positiveDecode (flipTriple t)) hv) = t
  rw [q, flipTriple_flip]

#print axioms positiveLegal
#print axioms negativeLegal
#print axioms positive_encode_decode
#print axioms negative_encode_decode

-- The standalone two-cut assignment; single-triple wrapper for composition.
def cutFromTriple {H W : Int} (d : Int) (t : Triple H W)
    (hl : pairLegal (d-1) t.1) (hr : pairLegal d t.2) (hne : t.1.2 ≠ t.2.1) :
    CutAssignment H W where
  edge k := if k = d-1 then some t.1 else if k = d then some t.2 else none
  legal := by
    intro k v w h
    split at h
    · rename_i hk
      subst k
      have hh := Option.some.inj h
      simpa [pairLegal,hh] using hl
    · split at h
      · rename_i hk
        subst k
        have hh := Option.some.inj h
        simpa [hh] using hr
      · contradiction
  disjoint := by
    intro k a v w h₁ h₂
    split at h₁
    · rename_i hk
      have hkd : k=d := by omega
      subst k
      simp only [show d ≠ d-1 by omega, ↓reduceIte] at h₂
      exact hne ((congrArg Prod.snd (Option.some.inj h₁)).trans
        (congrArg Prod.fst (Option.some.inj h₂)).symm)
    · split at h₁
      · rename_i hk
        have ha : k ≠ d-1 := by omega
        have hb : k ≠ d := by omega
        simp [ha,hb] at h₂
      · contradiction

def positiveCuts {H W d : Int} {j : Nat} (h : RampBounds H W d j)
    (p : BlockPlacement) (hp : PlacementValid j p) : CutAssignment H W :=
  cutFromTriple d (positiveTriple h p hp) (positiveLegal h p hp).1
    (positiveLegal h p hp).2.1 (positiveLegal h p hp).2.2

def negativeCuts {H W d : Int} {j : Nat} (h : RampBounds W H d j)
    (p : BlockPlacement) (hp : PlacementValid j p) : CutAssignment H W :=
  cutFromTriple (-d) (negativeTriple h p hp) (negativeLegal h p hp).1
    (negativeLegal h p hp).2.1 (negativeLegal h p hp).2.2

theorem cutFromTriple_values {H W : Int} (d : Int) (t : Triple H W)
    (hl : pairLegal (d-1) t.1) (hr : pairLegal d t.2) (hn : t.1.2 ≠ t.2.1) :
    let A := cutFromTriple d t hl hr hn
    A.edge (d-1) = some t.1 ∧ A.edge d = some t.2 ∧
      ∀ k, k ≠ d-1 → k ≠ d → A.edge k = none := by
  simp [cutFromTriple,show d ≠ d-1 by omega]
  intro k h₁ h₂
  simp [h₁,h₂]

#print axioms positiveCuts
#print axioms negativeCuts


def FillParity (p : BlockPlacement) : Prop :=
  min p.shortMid p.longMid % 2 = 0 ∧ max p.shortMid p.longMid % 2 = 1 ∧
    p.shortOuter % 2 = 0 ∧ p.longOuter % 2 = 0

theorem positive_valid_iff_parity {H W d : Int} {j : Nat} (h : RampBounds H W d j)
    (t : Triple H W) (hl : pairLegal (d-1) t.1) (hr : pairLegal d t.2) :
    PlacementValid j (positiveDecode t) ↔ FillParity (positiveDecode t) := by
  constructor
  · intro hv
    exact ⟨hv.1,hv.2.1,hv.2.2.2.2.2.1,hv.2.2.2.2.2.2.2.2.1⟩
  · intro hf
    rcases t with ⟨⟨a,b⟩,⟨c,e⟩⟩
    let p := positiveDecode ((a,b),(c,e))
    have hb : level b.val = d := by have := hl.2.1; dsimp at this; omega
    have pa : placed (d-1) p.longOuter = a.val := row_index a hl.1
    have pb : placed d p.longMid = b.val := row_index b hb
    have pc : placed d p.shortMid = c.val := row_index c hr.1
    have pe : placed (d+1) p.shortOuter = e.val := row_index e hr.2.1
    have bnd (i : Nat) (delta : Int) (hp : -1 ≤ delta) (hq : delta ≤ 1)
        (v : Board H W) (he : placed (d+delta) i = v.val) :
        (i:Int) < 2*(j:Int)-delta :=
      (three_bounds h delta hp hq i).1 (he.symm ▸ v.property)
    have haB := bnd p.longOuter (-1) (by omega) (by omega) a (by simpa using pa)
    have hbB := bnd p.longMid 0 (by omega) (by omega) b (by simpa using pb)
    have hcB := bnd p.shortMid 0 (by omega) (by omega) c (by simpa using pc)
    have heB := bnd p.shortOuter 1 (by omega) (by omega) e pe
    have hs := hr.2.2
    have ht := (straight_swap a.val b.val).1 hl.2.2
    change Straight c.val e.val at hs
    rw [← pc, ← pe, next_diagonal_neighbors] at hs
    rw [← pa, ← pb, prev_diagonal_neighbors] at ht
    change FillParity p at hf
    rcases hf with ⟨h₁,h₂,h₃,h₄⟩
    change PlacementValid j p
    refine ⟨h₁,h₂,?_ ,?_,by omega,h₃,?_,by omega,h₄,?_⟩
    · omega
    · have hm : max p.shortMid p.longMid = p.shortMid ∨
                  max p.shortMid p.longMid = p.longMid := by omega
      rcases hm with hm | hm <;> omega
    · rcases hs with hs | hs <;> omega
    · rcases ht with ht | ht <;> omega

theorem negative_valid_iff_parity {H W d : Int} {j : Nat} (h : RampBounds W H d j)
    (t : Triple H W) (hl : pairLegal (-d-1) t.1) (hr : pairLegal (-d) t.2) :
    PlacementValid j (negativeDecode t) ↔ FillParity (negativeDecode t) := by
  have h₁ := reverseFlipPair_legal hr
  have h₂ := reverseFlipPair_legal hl
  change pairLegal (- -d - 1) (flipTriple t).1 at h₁
  change pairLegal (- (-d-1) - 1) (flipTriple t).2 at h₂
  rw [show - -d-1 = d-1 by omega] at h₁
  rw [show - (-d-1)-1 = d by omega] at h₂
  exact positive_valid_iff_parity h (flipTriple t) h₁ h₂

#print axioms positive_valid_iff_parity
#print axioms negative_valid_iff_parity

end DimerRampEmbed
