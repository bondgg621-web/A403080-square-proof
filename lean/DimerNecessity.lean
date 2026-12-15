import DimerSystem

namespace DimerNecessity
open DimerCore DimerBridge DimerMasks DimerSystem

theorem skeleton_none_iff_diagonal {H W : Int} (F : BoardMatching H W)
    (v : Board H W) : skeleton F v = none ↔ Diagonal v.val (F.mate v).val := by
  classical
  unfold skeleton
  by_cases h : Straight v.val (F.mate v).val
  · have hn := straight_not_diagonal h
    simp [h,hn]
  · simp [h,(F.edge v).resolve_left h]

theorem no_escape_interval {H W d a b : Int} (F : BoardMatching H W)
    (ha : low d ≤ a) (hb : b ≤ high H W d) (hab : a ≤ b)
    (hInterior : ∀ v : Board H W, level v.val = d → a ≤ v.val.1 → v.val.1 < b →
      skeleton F v = none)
    (hLower : a = low d ∨ ∀ v : Board H W, level v.val = d → v.val.1 = a-1 →
      skeleton F v ≠ none)
    (hUpper : b = high H W d ∨ ∀ v : Board H W, level v.val = d → v.val.1 = b →
      skeleton F v ≠ none) : (b-a).toNat % 2 = 0 := by
  apply remaining_run_even (d:=d) (start:=a) (F:=F)
  · intro i hi
    apply (board_segment H W _ _).2
    constructor <;> omega
  · intro v hv hL hU
    have hU' : v.val.1 < b := by omega
    have hd := (skeleton_none_iff_diagonal F v).1 (hInterior v hv hL hU')
    let w := F.mate v
    have hwd : level w.val = d := (diagonal_level hd).symm.trans hv
    have hwb : low d ≤ w.val.1 ∧ w.val.1 < high H W d := by
      apply (board_segment H W _ _).1
      rw [← hwd,level_position]
      exact w.property
    have hwdg : Diagonal w.val (F.mate w).val := by
      rw [show F.mate w = v from F.inv v]
      rcases hd with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
      · exact Or.inr ⟨h₁,h₂⟩
      · exact Or.inl ⟨h₁,h₂⟩
    have hwNone := (skeleton_none_iff_diagonal F w).2 hwdg
    have hStep : v.val.1+1 = w.val.1 ∨ w.val.1+1 = v.val.1 :=
      hd.elim (fun h => Or.inl h.1) (fun h => Or.inr h.1)
    have hLow : a ≤ w.val.1 := by
      by_cases h : a ≤ w.val.1
      · exact h
      · have he : w.val.1 = a-1 := by omega
        rcases hLower with hB | hM
        · omega
        · exact False.elim (hM w hwd he hwNone)
    have hHigh : w.val.1 < b := by
      by_cases h : w.val.1 < b
      · exact h
      · have he : w.val.1 = b := by omega
        rcases hUpper with hB | hM
        · omega
        · exact False.elim (hM w hwd he hwNone)
    refine ⟨hd,hLow,?_⟩
    change w.val.1 < a + ((b-a).toNat : Int)
    omega

-- A line can have zero, one or two marked straight endpoints. Requiring the
-- marks to be exactly the used straight endpoints and correctly ordered is
-- enough to prove all the residual intervals even, from the physical matching.
def Located (lo hi : Int) : Marks → Prop
  | .nil => True
  | .one a => lo ≤ a ∧ a < hi
  | .two a b => lo ≤ a ∧ a < b ∧ b < hi

theorem physical_matching_requires_good {H W d : Int} (F : BoardMatching H W)
    (M : Marks) (loc : Located (low d) (high H W d) M)
    (descr : ∀ v : Board H W, level v.val = d →
      (skeleton F v = none ↔ ¬ Hits M v.val.1)) :
    good (low d) (high H W d) M := by
  let lo := low d
  let hi := high H W d
  have get (a b : Int) (ha : lo≤a) (hb : b≤hi) (hab : a≤b)
      (hf : ∀ t, a ≤ t → t < b → ¬ Hits M t)
      (hL : a=lo ∨ Hits M (a-1)) (hU : b=hi ∨ Hits M b) :
      (b-a).toNat%2=0 := by
    apply no_escape_interval (d:=d) F ha hb hab
    · intro v hd h₁ h₂
      exact (descr v hd).2 (hf _ h₁ h₂)
    · rcases hL with hL | hL
      · exact Or.inl hL
      · right
        intro v hv hR hNone
        exact ((descr v hv).mp hNone) (hR ▸ hL)
    · rcases hU with hU | hU
      · exact Or.inl hU
      · right
        intro v hv hR hNone
        exact ((descr v hv).mp hNone) (hR ▸ hU)
  cases M with
  | nil =>
    by_cases h : lo ≤ hi
    · exact get lo hi (by omega) (by omega) h (fun _ _ _ => id) (Or.inl rfl) (Or.inl rfl)
    · change (hi-lo).toNat % 2 = 0
      omega
  | one a =>
    obtain ⟨hl,hu⟩ := loc
    change lo ≤ a ∧ a < hi ∧ (a-lo).toNat % 2 = 0 ∧ (hi-a-1).toNat % 2 = 0
    refine ⟨hl,hu,?_,?_⟩
    · apply get lo a (by omega) (by omega) hl _ (Or.inl rfl) (Or.inr rfl)
      simp [Hits]
      omega
    · rw [show hi-a-1 = hi-(a+1) by omega]
      apply get (a+1) hi (by omega) (by omega) (by omega)
        _ (Or.inr (show a+1-1=a by omega)) (Or.inl rfl)
      simp [Hits]
      omega
  | two a b =>
    obtain ⟨hl,hm,hu⟩ := loc
    change lo ≤ a ∧ a < b ∧ b < hi ∧ (a-lo).toNat % 2 = 0 ∧
      (b-a-1).toNat % 2 = 0 ∧ (hi-b-1).toNat % 2 = 0
    refine ⟨hl,hm,hu,?_,?_,?_⟩
    · apply get lo a (by omega) (by omega) hl _ (Or.inl rfl) (Or.inr (Or.inl rfl))
      simp [Hits]
      omega
    · rw [show b-a-1 = b-(a+1) by omega]
      apply get (a+1) b (by omega) (by omega) (by omega)
        _ (Or.inr (Or.inl (show a+1-1=a by omega))) (Or.inr (Or.inr rfl))
      simp [Hits]
      omega
    · rw [show hi-b-1 = hi-(b+1) by omega]
      apply get (b+1) hi (by omega) (by omega) (by omega)
        _ (Or.inr (Or.inr (show b+1-1=b by omega))) (Or.inl rfl)
      simp [Hits]
      omega

#print axioms no_escape_interval
#print axioms physical_matching_requires_good

end DimerNecessity
