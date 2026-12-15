import DimerRows

namespace DimerGlue
open DimerCore DimerBridge DimerMasks DimerRows DimerSystem

def touches (R : Int → Option (Int × Int)) (d : Int) : Prop :=
  R (d-1) ≠ none ∨ R d ≠ none

def separated (R S : Int → Option (Int × Int)) : Prop :=
  ∀ d, touches R d → ¬ touches S d

def overlay (R S : Int → Option (Int × Int)) (d : Int) : Option (Int × Int) :=
  (R d).or (S d)

theorem no_touch_eq {R : Int → Option (Int × Int)} {d : Int}
    (h : ¬ touches R d) : R (d-1) = none ∧ R d = none := by
  unfold touches at h
  constructor
  · by_cases hx : R (d-1) = none
    · exact hx
    · exact False.elim (h (Or.inl hx))
  · by_cases hx : R d = none
    · exact hx
    · exact False.elim (h (Or.inr hx))

theorem touches_overlay (R S : Int → Option (Int × Int)) (d : Int) :
    touches (overlay R S) d ↔ touches R d ∨ touches S d := by
  unfold touches overlay
  cases h₁ : R (d-1) <;> cases h₂ : R d <;>
    cases h₃ : S (d-1) <;> cases h₄ : S d <;>
    simp [h₁,h₂,h₃,h₄,Option.or]

theorem separated_symm {R S : Int → Option (Int × Int)} (h : separated R S) :
    separated S R := by
  intro d hd he
  exact h d he hd

theorem marks_overlay_left {R S : Int → Option (Int × Int)} {d : Int}
    (h : ¬ touches S d) : marksOf (overlay R S) d = marksOf R d := by
  obtain ⟨h₁,h₂⟩ := no_touch_eq h
  unfold marksOf overlay
  simp only [h₁,h₂]
  cases R (d-1) <;> cases R d <;> rfl

theorem marks_overlay_right {R S : Int → Option (Int × Int)} {d : Int}
    (h : ¬ touches R d) : marksOf (overlay R S) d = marksOf S d := by
  obtain ⟨h₁,h₂⟩ := no_touch_eq h
  simp [marksOf,overlay,h₁,h₂,Option.or]

theorem marks_untouched {R : Int → Option (Int × Int)} {d : Int}
    (h : ¬ touches R d) : marksOf R d = Marks.nil := by
  obtain ⟨h₁,h₂⟩ := no_touch_eq h
  simp [marksOf,orderMarks,h₁,h₂]

def gluedRows {H W : Int} (R S : RowAssignment H W)
    (hSep : separated R.rows S.rows) : RowAssignment H W where
  rows := overlay R.rows S.rows
  allowed := by
    intro d r s he
    unfold overlay at he
    cases hR : R.rows d with
    | none => exact S.allowed (by simpa [hR,Option.or] using he)
    | some z => exact R.allowed (by simpa [hR,Option.or] using he)
  disjoint := by
    intro d a b c hp hn
    unfold overlay at hp hn
    cases hrp : R.rows (d-1) with
    | none =>
      have hsp : S.rows (d-1) = some (a,b) := by simpa [hrp,Option.or] using hp
      have hsd : touches S.rows d := Or.inl (by rw [hsp]; simp)
      have hrn := (no_touch_eq (separated_symm hSep d hsd)).2
      have hsn : S.rows d = some (b,c) := by simpa [hrn,Option.or] using hn
      exact S.disjoint hsp hsn
    | some e =>
      have hrp' : R.rows (d-1) = some (a,b) := by simpa [hrp,Option.or] using hp
      have hrd : touches R.rows d := Or.inl (by rw [hrp']; simp)
      have hsn := (no_touch_eq (hSep d hrd)).2
      have hrn : R.rows d = some (b,c) := by
        cases hR : R.rows d with
        | none => simp [hR,hsn,Option.or] at hn
        | some e => simpa [hR,Option.or] using hn
      exact R.disjoint hrp' hrn

structure Patch (H W : Int) where
  data : RowAssignment H W
  goodOn : ∀ d, touches data.rows d → good (low d) (high H W d) (marksOf data.rows d)

def glue {H W : Int} (R S : Patch H W)
    (hSep : separated R.data.rows S.data.rows) : Patch H W where
  data := gluedRows R.data S.data hSep
  goodOn := by
    intro d h
    rcases (touches_overlay _ _ d).1 h with hr | hs
    · change good (low d) (high H W d) (marksOf (overlay R.data.rows S.data.rows) d)
      rw [marks_overlay_left (hSep d hr)]
      exact R.goodOn d hr
    · change good (low d) (high H W d) (marksOf (overlay R.data.rows S.data.rows) d)
      rw [marks_overlay_right (separated_symm hSep d hs)]
      exact S.goodOn d hs

theorem patch_complete {H W : Int} (P : Patch H W)
    (quietEven : ∀ d, ¬ touches P.data.rows d → (high H W d-low d).toNat%2=0) :
    ∀ d, good (low d) (high H W d) (marksOf P.data.rows d) := by
  intro d
  by_cases h : touches P.data.rows d
  · exact P.goodOn d h
  · rw [marks_untouched h]
    exact quietEven d h

def emptyPatch (H W : Int) : Patch H W where
  data := ⟨fun _ => none, by simp, by simp⟩
  goodOn := by simp [touches]

def overlayList (L : List (Int → Option (Int × Int))) (d : Int) :
    Option (Int × Int) :=
  match L with
  | [] => none
  | R::Rs => overlay R (overlayList Rs) d

theorem touches_overlayList (L : List (Int → Option (Int × Int))) (d : Int) :
    touches (overlayList L) d ↔ ∃ R ∈ L, touches R d := by
  induction L with
  | nil => simp [overlayList,touches]
  | cons R L ih =>
    have hh := touches_overlay R (overlayList L) d
    change touches (overlayList (R::L)) d ↔ _
    rw [show overlayList (R::L) = overlay R (overlayList L) from rfl, hh, ih]
    constructor
    · rintro (h | ⟨S,hS,hT⟩)
      · exact ⟨R,by simp,h⟩
      · exact ⟨S,by simp [hS],hT⟩
    · rintro ⟨S,hS,ht⟩
      rcases List.mem_cons.mp hS with hS | hS
      · exact Or.inl (hS ▸ ht)
      · exact Or.inr ⟨S,hS,ht⟩

def merge {H W : Int} (L : List (Patch H W))
    (hs : L.Pairwise (fun R S => separated R.data.rows S.data.rows)) :
    {P : Patch H W // P.data.rows = overlayList (L.map (fun R => R.data.rows))} :=
  match L with
  | [] => ⟨emptyPatch H W,rfl⟩
  | R::Rs => by
    obtain ⟨Hhead,Hrest⟩ := List.pairwise_cons.mp hs
    let tail := merge Rs Hrest
    have hh : separated R.data.rows tail.val.data.rows := by
      rw [tail.property]
      intro d hr ht
      obtain ⟨row,hm,hT⟩ := (touches_overlayList _ _).1 ht
      obtain ⟨S,hS,rfl⟩ := List.mem_map.mp hm
      exact Hhead S hS d hr hT
    refine ⟨glue R tail.val hh, ?_⟩
    change overlay R.data.rows tail.val.data.rows =
      overlay R.data.rows (overlayList (Rs.map (fun R => R.data.rows)))
    rw [tail.property]
termination_by L.length

#print axioms gluedRows
#print axioms glue
#print axioms patch_complete
#print axioms merge
end DimerGlue
