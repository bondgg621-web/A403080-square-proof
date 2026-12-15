import DimerGlue

namespace DimerPartition
open DimerCore DimerBridge DimerMasks DimerRows DimerGlue

def restrict (R : Int → Option (Int × Int)) (keep : Int → Bool) (d : Int) :
    Option (Int × Int) := if keep d then R d else none

theorem restrict_some {R : Int → Option (Int × Int)} {keep : Int → Bool} {d : Int}
    {a b : Int} (h : restrict R keep d = some (a,b)) :
    keep d = true ∧ R d = some (a,b) := by
  cases hk : keep d <;> simp [restrict,hk] at h ⊢
  exact h

theorem restrict_touch {R : Int → Option (Int × Int)} {keep : Int → Bool} {d : Int}
    (h : touches (restrict R keep) d) :
    (keep (d-1) = true ∧ R (d-1) ≠ none) ∨ (keep d = true ∧ R d ≠ none) := by
  rcases h with h | h
  · left
    cases hk : keep (d-1) <;> simp [restrict,hk] at h ⊢
    exact h
  · right
    cases hk : keep d <;> simp [restrict,hk] at h ⊢
    exact h

theorem split_overlay (R : Int → Option (Int × Int)) (keep : Int → Bool) :
    overlay (restrict R keep) (restrict R (fun d => !(keep d))) = R := by
  funext d
  cases hk : keep d <;> cases hd : R d <;> simp [overlay,restrict,hk,hd,Option.or]

theorem restriction_separated {R S : Int → Option (Int × Int)}
    (a b : Int → Bool) (h : ∀ d i j : Int,
      (i=d-1 ∨ i=d) → (j=d-1 ∨ j=d) → a i = true → b j = true → R i ≠ none → S j ≠ none → False) :
    separated (restrict R a) (restrict S b) := by
  intro d ha hb
  rcases restrict_touch ha with ha | ha <;> rcases restrict_touch hb with hb | hb
  · exact h d (d-1) (d-1) (Or.inl rfl) (Or.inl rfl) ha.1 hb.1 ha.2 hb.2
  · exact h d (d-1) d (Or.inl rfl) (Or.inr rfl) ha.1 hb.1 ha.2 hb.2
  · exact h d d (d-1) (Or.inr rfl) (Or.inl rfl) ha.1 hb.1 ha.2 hb.2
  · exact h d d d (Or.inr rfl) (Or.inr rfl) ha.1 hb.1 ha.2 hb.2

def restrictRows {H W : Int} (R : RowAssignment H W)
    (keep : Int → Bool) : RowAssignment H W where
  rows := restrict R.rows keep
  allowed h := R.allowed (restrict_some h).2
  disjoint h₁ h₂ := R.disjoint (restrict_some h₁).2 (restrict_some h₂).2

def restrictGoodAsPatch {H W : Int} (R : RowAssignment H W)
    (g : ∀ d, good (low d) (high H W d) (marksOf R.rows d)) (keep : Int → Bool)
    (hs : separated (restrict R.rows keep) (restrict R.rows (fun d => !(keep d)))) :
    Patch H W where
  data := restrictRows R keep
  goodOn := by
    intro d h
    have hNot := hs d h
    change good (low d) (high H W d) (marksOf (restrict R.rows keep) d)
    rw [← marks_overlay_left hNot,split_overlay]
    exact g d

theorem overlayList_restrict_subset (R : Int → Option (Int × Int))
    (K : List (Int → Bool)) (d : Int) :
    overlayList (K.map (restrict R)) d = none ∨ overlayList (K.map (restrict R)) d = R d := by
  induction K with
  | nil => exact Or.inl rfl
  | cons k K ih =>
    change overlay (restrict R k) (overlayList (K.map (restrict R))) d = none ∨
      overlay (restrict R k) (overlayList (K.map (restrict R))) d = R d
    cases hk : k d <;> cases hr : R d <;> simp [overlay,restrict,hk,hr,Option.or] at ih ⊢ <;>
      assumption

theorem overlayList_restrict_cover (R : Int → Option (Int × Int))
    (K : List (Int → Bool)) (d : Int)
    (cover : R d ≠ none → ∃ k ∈ K, k d = true) :
    overlayList (K.map (restrict R)) d = R d := by
  induction K with
  | nil =>
    by_cases h : R d = none
    · simpa [overlayList] using h.symm
    · obtain ⟨k,hk,_⟩ := cover h
      cases hk
  | cons k K ih =>
    change overlay (restrict R k) (overlayList (K.map (restrict R))) d = R d
    by_cases hR : R d = none
    · rcases overlayList_restrict_subset R K d with h | h <;>
        simp [overlay,restrict,hR,h,Option.or]
    · cases hk : k d
      · have tailCover : R d ≠ none → ∃ a ∈ K, a d = true := by
          intro hn
          obtain ⟨a,hA,ht⟩ := cover hn
          rcases List.mem_cons.mp hA with hA | hA
          · subst a
            rw [hk] at ht
            cases ht
          · exact ⟨a,hA,ht⟩
        simpa [overlay,restrict,hk,Option.or] using ih tailCover
      · cases hh : R d <;> simp [overlay,restrict,hk,hh,Option.or] at hR ⊢

theorem overlayList_restrict_partition
    (R : Int → Option (Int × Int)) (K : List (Int → Bool))
    (cover : ∀ d, R d ≠ none → ∃ k ∈ K, k d = true) :
    overlayList (K.map (restrict R)) = R :=
  funext (fun d => overlayList_restrict_cover R K d (cover d))

#print axioms restriction_separated
#print axioms restrictGoodAsPatch
#print axioms overlayList_restrict_partition
end DimerPartition
