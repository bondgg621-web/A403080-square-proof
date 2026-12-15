import DimerGlue
import DimerRampEmbed

namespace DimerRampPatch

open DimerCore DimerBridge DimerMasks DimerLocal DimerSystem DimerRows DimerGlue DimerRampEmbed

theorem support_values (d : Int) (R : Int → Option (Int × Int))
    (a b c e : Int) (ha : R (d-1) = some (a,b)) (hb : R d = some (c,e))
    (hn : ∀ k, k ≠ d-1 → k ≠ d → R k = none) :
    (∀ k, touches R k ↔ k=d-1 ∨ k=d ∨ k=d+1) ∧
      marksOf R (d-1) = .one a ∧
      marksOf R d = orderMarks (some b) (some c) ∧
      marksOf R (d+1) = .one e := by
  have hn₁ := hn (d-1-1) (by omega) (by omega)
  have hn₂ := hn (d+1) (by omega) (by omega)
  refine ⟨?_,?_,by simp [marksOf,ha,hb],?_⟩
  · intro k
    constructor
    · rintro (h | h)
      · by_cases he : k-1=d-1
        · right; left; omega
        · by_cases he' : k-1=d
          · right; right; omega
          · exact False.elim (h (hn _ he he'))
      · by_cases he : k=d-1
        · exact Or.inl he
        · by_cases he' : k=d
          · exact Or.inr (Or.inl he')
          · exact False.elim (h (hn _ he he'))
    · rintro (rfl | rfl | hk)
      · exact Or.inr (by simp [ha])
      · exact Or.inr (by simp [hb])
      · subst k
        exact Or.inl (by simpa [show d+1-1=d by omega] using
          (show R d ≠ none by simp [hb]))
  · simp [marksOf,hn₁,ha,orderMarks]
  · simp [marksOf,hn₂,hb,orderMarks,show d+1-1=d by omega]

theorem good_one (lo n : Int) (a : Nat) (hb : (a:Int)<n) (hodd : n%2=1) :
    good lo (lo+n) (.one (lo+a)) ↔ a%2=0 := by
  simp only [good]
  omega

theorem good_two (lo n : Int) (b c : Nat) (hb : (b:Int)<n) (hc : (c:Int)<n) (heven : n%2=0) :
    good lo (lo+n) (orderMarks (some (lo+b)) (some (lo+c))) ↔
      min b c % 2 = 0 ∧ max b c % 2 = 1 := by
  simp only [orderMarks]
  by_cases hh : b ≤ c
  · rw [if_pos (by omega),Nat.min_eq_left hh,Nat.max_eq_right hh]
    simp only [good]; omega
  · have hc' : c ≤ b := by omega
    rw [if_neg (by omega),Nat.min_eq_right hc',Nat.max_eq_left hc']
    simp only [good]; omega

theorem positiveLevels {H W d : Int} {j : Nat} (h : RampBounds H W d j)
    (k : Int) (h₁ : -1 ≤ k) (h₂ : k ≤ 1) :
    low (d+k) = 0 ∧ high H W (d+k) = 2*(j:Int)-k := by
  unfold RampBounds at h
  unfold low high
  split <;> split <;> omega

theorem negativeLevels {H W d : Int} {j : Nat} (h : RampBounds W H d j)
    (k : Int) (h₁ : -1 ≤ k) (h₂ : k ≤ 1) :
    low (-d+k) = d-k ∧ high H W (-d+k) = (d-k)+(2*(j:Int)+k) := by
  unfold RampBounds at h
  unfold low high
  split <;> split <;> omega

theorem positiveRows {H W d : Int} {j : Nat} (h : RampBounds H W d j)
    (p : BlockPlacement) (hp : PlacementValid j p) :
    let R := rowsOf (positiveCuts h p hp)
    R (d-1) = some ((p.longOuter:Int),(p.longMid:Int)) ∧ R d = some ((p.shortMid:Int),(p.shortOuter:Int)) ∧
      ∀ k, k ≠ d-1 → k ≠ d → R k = none := by
  have ⟨ha,hb,hn⟩ := cutFromTriple_values d (positiveTriple h p hp) (positiveLegal h p hp).1
    (positiveLegal h p hp).2.1 (positiveLegal h p hp).2.2
  refine ⟨?_,?_,?_⟩
  · rw [rowsOf,positiveCuts,ha]; rfl
  · rw [rowsOf,positiveCuts,hb]; rfl
  · intro k hk hk'
    simp [rowsOf,positiveCuts,hn k hk hk']

theorem negativeRows {H W d : Int} {j : Nat} (h : RampBounds W H d j)
    (p : BlockPlacement) (hp : PlacementValid j p) :
    let R := rowsOf (negativeCuts h p hp)
    R (-d-1) = some (p.shortOuter+d+1,p.shortMid+d) ∧
    R (-d) = some (p.longMid+d,p.longOuter+d-1) ∧
      ∀ k, k ≠ -d-1 → k ≠ -d → R k = none := by
  have ⟨ha,hb,hn⟩ := cutFromTriple_values (-d) (negativeTriple h p hp) (negativeLegal h p hp).1
    (negativeLegal h p hp).2.1 (negativeLegal h p hp).2.2
  refine ⟨?_,?_,?_⟩
  · rw [rowsOf,negativeCuts,ha]
    change some ((p.shortOuter:Int)+(d+1),(p.shortMid:Int)+d) = _
    congr 2 <;> omega
  · rw [rowsOf,negativeCuts,hb]
    change some ((p.longMid:Int)+d,(p.longOuter:Int)+(d-1)) = _
    congr 2 <;> omega
  · intro k hk hk'
    simp [rowsOf,negativeCuts,hn k hk hk']

theorem positiveGood {H W d : Int} {j : Nat} (h : RampBounds H W d j)
    (p : BlockPlacement) (hp : PlacementValid j p) :
    ∀ k, touches (rowsOf (positiveCuts h p hp)) k →
      good (low k) (high H W k) (marksOf (rowsOf (positiveCuts h p hp)) k) := by
  obtain ⟨hA,hB,hN⟩ := positiveRows h p hp
  obtain ⟨ht,hma,hmb,hmc⟩ := support_values d _ _ _ _ _ hA hB hN
  obtain ⟨sb,lb,so,lo,_⟩ := localBounds hp
  intro k hk
  rcases (ht k).1 hk with rfl | rfl | rfl
  · have ⟨hlo,hhi⟩ := positiveLevels h (-1) (by omega) (by omega)
    rw [show d-1=d+(-1) by omega,hlo,hhi,show d+(-1)=d-1 by omega,hma]
    rw [show 2*(j:Int)-(-1)=2*(j:Int)+1 by omega]
    simpa only [Int.zero_add] using (good_one 0 (2*(j:Int)+1) p.longOuter (by omega) (by omega)).2 hp.2.2.2.2.2.2.2.2.1
  · have ⟨hlo,hhi⟩ := positiveLevels h 0 (by omega) (by omega)
    simp only [Int.add_zero,Int.sub_zero] at hlo hhi
    rw [hlo,hhi,hmb]
    have hpa : min p.longMid p.shortMid % 2 = 0 ∧ max p.longMid p.shortMid % 2 = 1 := by
      simpa only [Nat.min_comm,Nat.max_comm] using (show min p.shortMid p.longMid % 2 = 0 ∧
        max p.shortMid p.longMid % 2 = 1 from ⟨hp.1,hp.2.1⟩)
    simpa only [Int.zero_add] using (good_two 0 (2*(j:Int)) p.longMid p.shortMid (by omega) (by omega) (by omega)).2 hpa
  · have ⟨hlo,hhi⟩ := positiveLevels h 1 (by omega) (by omega)
    rw [hlo,hhi,hmc]
    simpa only [Int.zero_add] using (good_one 0 (2*(j:Int)-1) p.shortOuter (by omega) (by omega)).2 hp.2.2.2.2.2.1

theorem negativeGood {H W d : Int} {j : Nat} (h : RampBounds W H d j)
    (p : BlockPlacement) (hp : PlacementValid j p) :
    ∀ k, touches (rowsOf (negativeCuts h p hp)) k →
      good (low k) (high H W k) (marksOf (rowsOf (negativeCuts h p hp)) k) := by
  obtain ⟨hA,hB,hN⟩ := negativeRows h p hp
  obtain ⟨ht,hma,hmb,hmc⟩ := support_values (-d) _ _ _ _ _ hA hB hN
  obtain ⟨sb,lb,so,lo,_⟩ := localBounds hp
  intro k hk
  rcases (ht k).1 hk with rfl | rfl | rfl
  · have ⟨hlo,hhi⟩ := negativeLevels h (-1) (by omega) (by omega)
    rw [show -d-1= -d+(-1) by omega,hlo,hhi,show -d+(-1)= -d-1 by omega,hma,
      show (p.shortOuter:Int)+d+1=d-(-1)+p.shortOuter by omega]
    exact (good_one (d-(-1)) _ p.shortOuter (by omega) (by omega)).2 hp.2.2.2.2.2.1
  · have ⟨hlo,hhi⟩ := negativeLevels h 0 (by omega) (by omega)
    simp only [Int.add_zero,Int.sub_zero] at hlo hhi
    rw [hlo,hhi,hmb,show (p.shortMid:Int)+d=d+p.shortMid by omega,
      show (p.longMid:Int)+d=d+p.longMid by omega]
    exact (good_two d _ p.shortMid p.longMid (by omega) (by omega) (by omega)).2 ⟨hp.1,hp.2.1⟩
  · have ⟨hlo,hhi⟩ := negativeLevels h 1 (by omega) (by omega)
    rw [hlo,hhi,hmc,show (p.longOuter:Int)+d-1=d-1+p.longOuter by omega]
    exact (good_one (d-1) _ p.longOuter (by omega) (by omega)).2 hp.2.2.2.2.2.2.2.2.1

def positivePatch {H W d : Int} {j : Nat} (h : RampBounds H W d j)
    (p : BlockPlacement) (hp : PlacementValid j p) : Patch H W :=
  ⟨fromCut (positiveCuts h p hp),positiveGood h p hp⟩

def negativePatch {H W d : Int} {j : Nat} (h : RampBounds W H d j)
    (p : BlockPlacement) (hp : PlacementValid j p) : Patch H W :=
  ⟨fromCut (negativeCuts h p hp),negativeGood h p hp⟩

theorem positivePatch_support {H W d : Int} {j : Nat} (h : RampBounds H W d j)
    (p : BlockPlacement) (hp : PlacementValid j p) (k : Int) :
    touches (positivePatch h p hp).data.rows k ↔ k=d-1 ∨ k=d ∨ k=d+1 := by
  obtain ⟨ha,hb,hn⟩ := positiveRows h p hp
  exact (support_values _ _ _ _ _ _ ha hb hn).1 k

theorem negativePatch_support {H W d : Int} {j : Nat} (h : RampBounds W H d j)
    (p : BlockPlacement) (hp : PlacementValid j p) (k : Int) :
    touches (negativePatch h p hp).data.rows k ↔ k= -d-1 ∨ k= -d ∨ k= -d+1 := by
  obtain ⟨ha,hb,hn⟩ := negativeRows h p hp
  exact (support_values _ _ _ _ _ _ ha hb hn).1 k

#print axioms positivePatch
#print axioms negativePatch


theorem good_one_parity {lo hi : Int} {a : Nat}
    (hg : good lo hi (.one (lo+a))) : a%2=0 := by
  simp only [good] at hg
  rw [show lo+(a:Int)-lo = (a:Int) by omega] at hg
  simpa using hg.2.2.1

theorem good_two_parity {lo hi : Int} {b c : Nat}
    (hg : good lo hi (orderMarks (some (lo+b)) (some (lo+c)))) :
    min b c % 2 = 0 ∧ max b c % 2 = 1 := by
  simp only [orderMarks] at hg
  by_cases hc : b ≤ c
  · rw [if_pos (by omega)] at hg
    rw [Nat.min_eq_left hc, Nat.max_eq_right hc]
    simp only [good] at hg
    omega
  · rw [if_neg (by omega)] at hg
    rw [Nat.min_eq_right (by omega), Nat.max_eq_left (by omega)]
    simp only [good] at hg
    omega

theorem local_marks_good {H W m : Int} (A : CutAssignment H W)
    (a b c e : Board H W)
    (hx : A.edge (m-2) = none) (ha : A.edge (m-1) = some (a,b))
    (hb : A.edge m = some (c,e)) (hy : A.edge (m+1) = none)
    (hg : ∀ k, k=m-1 ∨ k=m ∨ k=m+1 → good (low k) (high H W k) (marksOf (rowsOf A) k)) :
    good (low (m-1)) (high H W (m-1)) (.one a.val.1) ∧
    good (low m) (high H W m) (orderMarks (some b.val.1) (some c.val.1)) ∧
    good (low (m+1)) (high H W (m+1)) (.one e.val.1) := by
  refine ⟨?_,?_,?_⟩
  · simpa [marksOf,rowsOf,orderMarks,show m-1-1=m-2 by omega,hx,ha] using hg (m-1) (Or.inl rfl)
  · have q := hg m (Or.inr (Or.inl rfl))
    rwa [show marksOf (rowsOf A) m = orderMarks (some b.val.1) (some c.val.1) by
      simp only [marksOf,rowsOf,ha,hb,Option.map,Prod.fst,Prod.snd]] at q
  · simpa [marksOf,rowsOf,orderMarks,show m+1-1=m by omega,hb,hy] using hg (m+1) (Or.inr (Or.inr rfl))

theorem positiveRecover {H W d : Int} {j : Nat} (h : RampBounds H W d j)
    (A : CutAssignment H W) (a b c e : Board H W)
    (hx : A.edge (d-2) = none) (ha : A.edge (d-1) = some (a,b))
    (hb : A.edge d = some (c,e)) (hy : A.edge (d+1) = none)
    (hg : ∀ k, k=d-1 ∨ k=d ∨ k=d+1 → good (low k) (high H W k) (marksOf (rowsOf A) k)) :
    let p := positiveDecode ((a,b),(c,e))
    ∃ hp : PlacementValid j p, positiveTriple h p hp = ((a,b),(c,e)) := by
  obtain ⟨ga,gm,ge⟩ := local_marks_good A a b c e hx ha hb hy hg
  have la := (positiveLevels h (-1) (by omega) (by omega)).1
  have lm := (positiveLevels h 0 (by omega) (by omega)).1
  have le := (positiveLevels h 1 (by omega) (by omega)).1
  simp only [Int.add_zero] at lm
  rw [show d-1=d+(-1) by omega,la] at ga
  rw [lm] at gm
  rw [le] at ge
  let p := positiveDecode ((a,b),(c,e))
  have aI : a.val.1 = 0+(p.longOuter:Int) := by
    simp [p,positiveDecode,Int.toNat_of_nonneg a.property.1]
  have bI : b.val.1 = 0+(p.longMid:Int) := by
    simp [p,positiveDecode,Int.toNat_of_nonneg b.property.1]
  have cI : c.val.1 = 0+(p.shortMid:Int) := by
    simp [p,positiveDecode,Int.toNat_of_nonneg c.property.1]
  have eI : e.val.1 = 0+(p.shortOuter:Int) := by
    simp [p,positiveDecode,Int.toNat_of_nonneg e.property.1]
  rw [aI] at ga
  rw [bI,cI] at gm
  rw [eI] at ge
  have hpair := good_two_parity gm
  have hf : FillParity p := by
    refine ⟨?_,?_,good_one_parity ge,good_one_parity ga⟩
    · simpa only [Nat.min_comm] using hpair.1
    · simpa only [Nat.max_comm] using hpair.2
  have hal : pairLegal (d-1) (a,b) := A.legal ha
  have hbl : pairLegal d (c,e) := A.legal hb
  have hv := (positive_valid_iff_parity h ((a,b),(c,e)) hal hbl).2 hf
  exact ⟨hv,positive_encode_decode h ((a,b),(c,e)) hal hbl hv⟩

theorem negativeRecover {H W d : Int} {j : Nat} (h : RampBounds W H d j)
    (A : CutAssignment H W) (a b c e : Board H W)
    (hx : A.edge (-d-2) = none) (ha : A.edge (-d-1) = some (a,b))
    (hb : A.edge (-d) = some (c,e)) (hy : A.edge (-d+1) = none)
    (hg : ∀ k, k= -d-1 ∨ k= -d ∨ k= -d+1 → good (low k) (high H W k) (marksOf (rowsOf A) k)) :
    let p := negativeDecode ((a,b),(c,e))
    ∃ hp : PlacementValid j p, negativeTriple h p hp = ((a,b),(c,e)) := by
  obtain ⟨ga,gm,ge⟩ := local_marks_good A a b c e hx ha hb hy hg
  have la := (negativeLevels h (-1) (by omega) (by omega)).1
  have lm := (negativeLevels h 0 (by omega) (by omega)).1
  have le := (negativeLevels h 1 (by omega) (by omega)).1
  simp only [Int.add_zero,Int.sub_zero] at lm
  rw [show -d-1= -d+(-1) by omega,la] at ga
  rw [lm] at gm
  rw [le] at ge
  let p := negativeDecode ((a,b),(c,e))
  have hal : pairLegal (-d-1) (a,b) := A.legal ha
  have hbl : pairLegal (-d) (c,e) := A.legal hb
  have aI : a.val.1 = d-(-1)+(p.shortOuter:Int) := by
    have q := hal.1
    simp only [pairLegal,level] at q
    simp only [p,negativeDecode,Int.toNat_of_nonneg a.property.2.2.1]
    omega
  have bI : b.val.1 = d+(p.shortMid:Int) := by
    have q := hal.2.1
    simp only [pairLegal,level] at q
    simp only [p,negativeDecode,Int.toNat_of_nonneg b.property.2.2.1]
    omega
  have cI : c.val.1 = d+(p.longMid:Int) := by
    have q := hbl.1
    simp only [pairLegal,level] at q
    simp only [p,negativeDecode,Int.toNat_of_nonneg c.property.2.2.1]
    omega
  have eI : e.val.1 = d-1+(p.longOuter:Int) := by
    have q := hbl.2.1
    simp only [pairLegal,level] at q
    simp only [p,negativeDecode,Int.toNat_of_nonneg e.property.2.2.1]
    omega
  rw [aI] at ga
  rw [bI,cI] at gm
  rw [eI] at ge
  have hpair := good_two_parity gm
  have hf : FillParity p := ⟨hpair.1,hpair.2,good_one_parity ga,good_one_parity ge⟩
  have hv := (negative_valid_iff_parity h ((a,b),(c,e)) hal hbl).2 hf
  exact ⟨hv,negative_encode_decode h ((a,b),(c,e)) hal hbl hv⟩

#print axioms positiveRecover
#print axioms negativeRecover

end DimerRampPatch
