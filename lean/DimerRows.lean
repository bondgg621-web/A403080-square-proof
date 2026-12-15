import DimerEquiv

namespace DimerRows
open DimerCore DimerBridge DimerMasks DimerSystem DimerEquiv DimerNecessity

def rowsOf {H W : Int} (A : CutAssignment H W) (d : Int) : Option (Int × Int) :=
  (A.edge d).map (fun e => (e.1.val.1,e.2.val.1))

def marksOf (R : Int → Option (Int × Int)) (d : Int) : Marks :=
  orderMarks ((R (d-1)).map Prod.snd) ((R d).map Prod.fst)

structure RowAssignment (H W : Int) where
  rows : Int → Option (Int × Int)
  allowed : ∀ {d r s}, rows d = some (r,s) →
    (low d ≤ r ∧ r < high H W d) ∧
    (low (d+1) ≤ s ∧ s < high H W (d+1)) ∧ (s=r ∨ s+1=r)
  disjoint : ∀ {d a b c}, rows (d-1) = some (a,b) → rows d ≠ some (b,c)

def rowEdge {H W : Int} (R : RowAssignment H W) (d : Int) :
    Option (Board H W × Board H W) :=
  match hr : R.rows d with
  | none => none
  | some (r,s) => some (⟨placed d r,(board_segment H W d r).2 (R.allowed hr).1⟩,
      ⟨placed (d+1) s,(board_segment H W (d+1) s).2 (R.allowed hr).2.1⟩)

theorem rowEdge_concrete {H W : Int} (R : RowAssignment H W) {d r s : Int}
    (h : R.rows d = some (r,s)) :
    rowEdge R d =
      some (⟨placed d r,(board_segment H W d r).2 (R.allowed h).1⟩,
      ⟨placed (d+1) s,(board_segment H W (d+1) s).2 (R.allowed h).2.1⟩) := by
  unfold rowEdge
  split
  · rename_i hn
    rw [h] at hn
    cases hn
  · rename_i a b hs
    rw [h] at hs
    cases hs
    rfl

theorem rowEdge_none {H W : Int} (R : RowAssignment H W) {d : Int}
    (h : R.rows d = none) : rowEdge R d = none := by
  unfold rowEdge
  split
  · rfl
  · rename_i a b hs
    rw [h] at hs
    cases hs

theorem rowEdge_values {H W : Int} (R : RowAssignment H W) {d : Int}
    {v w : Board H W} (h : rowEdge R d = some (v,w)) :
    R.rows d = some (v.val.1,w.val.1) ∧
      v.val = placed d v.val.1 ∧ w.val = placed (d+1) w.val.1 := by
  cases hr : R.rows d with
  | none =>
    rw [rowEdge_none R hr] at h
    cases h
  | some e =>
    obtain ⟨r,s⟩ := e
    rw [rowEdge_concrete R hr] at h
    cases h
    exact ⟨rfl,rfl,rfl⟩

def toCut {H W : Int} (R : RowAssignment H W) : CutAssignment H W where
  edge := rowEdge R
  legal := by
    intro d v w h
    obtain ⟨hr,hv,hw⟩ := rowEdge_values R h
    have hl := (R.allowed hr).2.2
    refine ⟨?_,?_,?_⟩
    · exact (congrArg level hv).trans (level_placed _ _)
    · exact (congrArg level hw).trans (level_placed _ _)
    · exact hv ▸ hw ▸ (next_diagonal_neighbors _ _ _).2 hl
  disjoint := by
    intro d a v w h₁ h₂
    exact R.disjoint (rowEdge_values R h₁).1 (rowEdge_values R h₂).1

theorem rowsOf_toCut {H W : Int} (R : RowAssignment H W) :
    rowsOf (toCut R) = R.rows := by
  funext d
  cases h : R.rows d with
  | none => simp [rowsOf,toCut,rowEdge_none R h]
  | some x =>
    obtain ⟨r,s⟩ := x
    simp [rowsOf,toCut,rowEdge_concrete R h,placed]

theorem rowsOf_sound {H W : Int} (A : CutAssignment H W) {d r s : Int}
    (h : rowsOf A d = some (r,s)) :
    ∃ v w, A.edge d = some (v,w) ∧ v.val.1 = r ∧ w.val.1 = s := by
  unfold rowsOf at h
  cases hr : A.edge d with
  | none => simp [hr] at h
  | some e =>
    obtain ⟨v,w⟩ := e
    simp [hr] at h
    exact ⟨v,w,rfl,h.1,h.2⟩

theorem row_on_diagonal {H W : Int} (d : Int) (v : Board H W)
    (hv : level v.val = d) : low d ≤ v.val.1 ∧ v.val.1 < high H W d := by
  apply (board_segment H W _ _).1
  rw [← hv,level_position]
  exact v.property

def fromCut {H W : Int} (A : CutAssignment H W) : RowAssignment H W where
  rows := rowsOf A
  allowed := by
    intro d r s h
    obtain ⟨v,w,he,hr,hs⟩ := rowsOf_sound A h
    obtain ⟨hv,hw,heS⟩ := A.legal he
    have h1 := row_on_diagonal d v hv
    have h2 := row_on_diagonal (d+1) w hw
    have h3 : Straight (placed d v.val.1) (placed (d+1) w.val.1) := by
      have hV : placed d v.val.1 = v.val := hv ▸ level_position v.val
      have hW : placed (d+1) w.val.1 = w.val := hw ▸ level_position w.val
      rwa [hV,hW]
    have hp := (next_diagonal_neighbors _ _ _).1 h3
    exact ⟨hr ▸ h1, hs ▸ h2, by simpa [hr,hs] using hp⟩
  disjoint := by
    intro d a b c h₁ h₂
    obtain ⟨u,v,hIn,_,hv⟩ := rowsOf_sound A h₁
    obtain ⟨w,z,hOut,hw,_⟩ := rowsOf_sound A h₂
    have hdV : level v.val = d := by have h := (A.legal hIn).2.1; omega
    have hdW : level w.val = d := (A.legal hOut).1
    have e : v=w := cell_identified (hdV.trans hdW.symm) (hv.trans hw.symm)
    subst w
    exact A.disjoint hIn hOut

theorem marks_rowsOf {H W : Int} (A : CutAssignment H W) (d : Int) :
    marksOf (rowsOf A) d = marksAt A d := by
  unfold marksOf rowsOf marksAt endpointsAt
  cases A.edge (d-1) <;> cases A.edge d <;> rfl

theorem cuts_determined_by_rows {H W : Int} (A B : CutAssignment H W)
    (h : rowsOf A = rowsOf B) : A.edge = B.edge := by
  funext d
  cases h₁ : A.edge d with
  | none =>
    have he := congrFun h d
    unfold rowsOf at he
    cases h₂ : B.edge d <;> simp_all
  | some e =>
    obtain ⟨v,w⟩ := e
    have hr : rowsOf B d = some (v.val.1,w.val.1) := by rw [← h]; simp [rowsOf,h₁]
    obtain ⟨u,z,h₂,hU,hZ⟩ := rowsOf_sound B hr
    have he₁ := A.legal h₁
    have he₂ := B.legal h₂
    have ewu : v=u := cell_identified (he₁.1.trans he₂.1.symm) hU.symm
    have ewz : w=z := cell_identified (he₁.2.1.trans he₂.2.1.symm) hZ.symm
    rw [h₂,ewu,ewz]

theorem row_marks_well_formed {H W : Int} (R : RowAssignment H W) (d : Int) :
    Located (low d) (high H W d) (marksOf R.rows d) := by
  rw [← rowsOf_toCut R, marks_rowsOf]
  exact every_marks_located _ _

noncomputable def build {H W : Int} (R : RowAssignment H W)
    (g : ∀ d, good (low d) (high H W d) (marksOf R.rows d)) : BoardMatching H W :=
  fromCuts (toCut R) (fun d => by rw [← marks_rowsOf,rowsOf_toCut]; exact g d)

theorem build_sparse {H W : Int} (R : RowAssignment H W)
    (g : ∀ d, good (low d) (high H W d) (marksOf R.rows d)) : Sparse (build R g) :=
  fromCuts_sparse _ _

theorem extract_build_rows {H W : Int} (R : RowAssignment H W)
    (g : ∀ d, good (low d) (high H W d) (marksOf R.rows d)) :
    rowsOf (extract (build R g)) = R.rows := by
  unfold build
  rw [← rowsOf_toCut R]
  funext d
  unfold rowsOf
  rw [show (extract _).edge d = (toCut R).edge d from congrFun (extract_fromCuts _ _) d]

#print axioms toCut
#print axioms fromCut
#print axioms cuts_determined_by_rows
#print axioms extract_build_rows
end DimerRows
