import DimerPartition
import DimerLocal

namespace DimerProduct
set_option linter.unnecessarySimpa false

open DimerCore DimerBridge DimerMasks DimerRows DimerGlue DimerPartition DimerLocal

structure Block (H W : Int) where
  cut : Int → Bool
  options : List (Patch H W)
  noDup : options.Nodup
  exact : ∀ p ∈ options, ∀ d, p.data.rows d ≠ none ↔ cut d = true
  complete : ∀ p : Patch H W, (∀ d, p.data.rows d ≠ none ↔ cut d = true) → p ∈ options

def activeTouch {H W : Int} (B : Block H W) (d : Int) : Prop :=
  B.cut (d-1) = true ∨ B.cut d = true

def disjointBlocks {H W : Int} (A B : Block H W) : Prop :=
  ∀ d, activeTouch A d → ¬ activeTouch B d

def selected {H W : Int} (B : List (Block H W)) : List (List (Patch H W)) :=
  multiplyChoices (B.map Block.options)

def covers {H W : Int} (B : List (Block H W)) (d : Int) : Prop :=
  ∃ b ∈ B, b.cut d = true

theorem patch_same {H W : Int} (P Q : Patch H W)
    (h : P.data.rows = Q.data.rows) : P=Q := by
  cases P with
  | mk P hp =>
    cases Q with
    | mk Q hq =>
      cases P
      cases Q
      cases h
      rfl

theorem patch_active {H W : Int} {B : Block H W} {P : Patch H W}
    (h : P ∈ B.options) (d : Int) : touches P.data.rows d ↔ activeTouch B d := by
  unfold touches activeTouch
  rw [B.exact P h,B.exact P h]

theorem selected_has_owner {H W : Int} (B : List (Block H W))
    (L : List (Patch H W)) (h : L ∈ selected B) :
    ∀ P ∈ L, ∃ b ∈ B, P ∈ b.options := by
  have hh := (multiplyChoices_mem _ _).1 h
  induction B generalizing L with
  | nil =>
    cases L with
    | nil => simp
    | cons p ps => cases hh
  | cons b bs ih =>
    cases L with
    | nil => cases hh
    | cons p ps =>
      obtain ⟨hp,hs⟩ := hh
      intro P hP
      rcases List.mem_cons.mp hP with hP | hP
      · exact ⟨b,List.mem_cons_self,hP ▸ hp⟩
      · obtain ⟨a,ha,haP⟩ := ih _ ((multiplyChoices_mem _ _).2 hs) hs P hP
        exact ⟨a,List.mem_cons_of_mem b ha,haP⟩

theorem selected_pairwise {H W : Int} (B : List (Block H W))
    (hs : B.Pairwise disjointBlocks) (L : List (Patch H W)) (h : L ∈ selected B) :
    L.Pairwise (fun R S => separated R.data.rows S.data.rows) := by
  have hh := (multiplyChoices_mem _ _).1 h
  induction B generalizing L with
  | nil =>
    cases L with
    | nil => simp
    | cons hd tl => cases hh
  | cons b bs ih =>
    cases L with
    | nil => cases hh
    | cons P L =>
      obtain ⟨hp,ht⟩ := hh
      obtain ⟨hd,hp'⟩ := List.pairwise_cons.mp hs
      have hLT : L ∈ selected bs := (multiplyChoices_mem _ _).2 ht
      apply List.pairwise_cons.mpr
      refine ⟨?_,ih hp' _ hLT ht⟩
      intro Q hQ d h₁ h₂
      obtain ⟨c,hc,hQc⟩ := selected_has_owner bs L hLT Q hQ
      exact hd c hc d ((patch_active hp d).1 h₁) ((patch_active hQc d).1 h₂)

theorem selected_cut_support {H W : Int} (B : List (Block H W))
    (L : List (Patch H W)) (h : L ∈ selected B) (d : Int) :
    overlayList (L.map (fun P => P.data.rows)) d ≠ none ↔ covers B d := by
  have hh := (multiplyChoices_mem _ _).1 h
  induction B generalizing L with
  | nil => cases L with
    | nil => simp [overlayList,covers]
    | cons p ps => cases hh
  | cons b bs ih =>
    cases L with
    | nil => cases hh
    | cons P L =>
      obtain ⟨hp,ht⟩ := hh
      have hLt : L ∈ selected bs := (multiplyChoices_mem _ _).2 ht
      have hTail := ih L hLt ht
      have hn := b.exact P hp d
      change overlay P.data.rows (overlayList (L.map (fun P => P.data.rows))) d ≠ none ↔ _
      have shape : covers (b::bs) d ↔ b.cut d = true ∨ covers bs d := by
        unfold covers
        constructor
        · rintro ⟨a,ha,hF⟩
          rcases List.mem_cons.mp ha with ha | ha
          · exact Or.inl (ha ▸ hF)
          · exact Or.inr ⟨a,ha,hF⟩
        · rintro (hb | ⟨a,ha,hF⟩)
          · exact ⟨b,List.mem_cons_self,hb⟩
          · exact ⟨a,List.mem_cons_of_mem b ha,hF⟩
      rw [shape]
      constructor
      · intro he
        cases hP : P.data.rows d with
        | none =>
          right
          exact hTail.mp (by simpa [overlay,hP,Option.or] using he)
        | some z => exact Or.inl (hn.mp (by simp [hP]))
      · rintro (he | he)
        · have hn' := hn.mpr he
          cases hP : P.data.rows d <;> simp [hP,overlay,Option.or] at hn' ⊢
        · have ht' := hTail.mpr he
          cases hP : P.data.rows d <;> simp [hP,overlay,Option.or,ht']

theorem false_outside_selection {H W : Int} (B : List (Block H W))
    (L : List (Patch H W)) (h : L ∈ selected B) {d : Int} (hd : ¬ covers B d) :
    overlayList (L.map (fun P => P.data.rows)) d = none := by
  by_cases he : overlayList (L.map (fun P => P.data.rows)) d = none
  · exact he
  · exact False.elim (hd ((selected_cut_support B L h d).1 he))

theorem selected_rows_injective {H W : Int} (B : List (Block H W))
    (hs : B.Pairwise disjointBlocks) (L K : List (Patch H W))
    (hL : L ∈ selected B) (hK : K ∈ selected B)
    (h : overlayList (L.map (fun P => P.data.rows)) =
      overlayList (K.map (fun P => P.data.rows))) : L=K := by
  have hhL := (multiplyChoices_mem _ _).1 hL
  have hhK := (multiplyChoices_mem _ _).1 hK
  induction B generalizing L K with
  | nil =>
    cases L <;> cases K <;> simp_all [picksOneFromEach]
  | cons b bs ih =>
    cases L with
    | nil => cases hhL
    | cons P LP =>
      cases K with
      | nil => cases hhK
      | cons Q LQ =>
        obtain ⟨hP,hLP⟩ := hhL
        obtain ⟨hQ,hLQ⟩ := hhK
        obtain ⟨hSep,hBs⟩ := List.pairwise_cons.mp hs
        have hL' : LP ∈ selected bs := (multiplyChoices_mem _ _).2 hLP
        have hK' : LQ ∈ selected bs := (multiplyChoices_mem _ _).2 hLQ
        have hTailNo (d : Int) (hc : b.cut d = true) : ¬ covers bs d := by
          rintro ⟨a,ha,haC⟩
          exact hSep a ha d (Or.inr hc) (Or.inr haC)
        have hP_R : P.data.rows = Q.data.rows := by
          funext d
          have hEq := congrFun h d
          change overlay P.data.rows (overlayList (LP.map (fun p => p.data.rows))) d =
            overlay Q.data.rows (overlayList (LQ.map (fun p => p.data.rows))) d at hEq
          cases hc : b.cut d
          · have hPn : P.data.rows d = none := by
              by_cases hn : P.data.rows d = none
              · exact hn
              · simpa [hc] using (b.exact P hP d).1 hn
            have hQn : Q.data.rows d = none := by
              by_cases hn : Q.data.rows d = none
              · exact hn
              · simpa [hc] using (b.exact Q hQ d).1 hn
            rw [hPn,hQn]
          · have hLn := false_outside_selection bs LP hL' (hTailNo d hc)
            have hQn := false_outside_selection bs LQ hK' (hTailNo d hc)
            cases p : P.data.rows d <;> cases q : Q.data.rows d <;>
              simpa [overlay,p,q,hLn,hQn,Option.or] using hEq
        have hR : overlayList (LP.map (fun P => P.data.rows)) =
            overlayList (LQ.map (fun P => P.data.rows)) := by
          funext d
          cases hc : b.cut d with
          | true =>
            rw [false_outside_selection bs LP hL' (hTailNo d hc),
              false_outside_selection bs LQ hK' (hTailNo d hc)]
          | false =>
            have hPn : P.data.rows d = none := by
              by_cases hn : P.data.rows d = none
              · exact hn
              · simpa [hc] using (b.exact P hP d).1 hn
            have hQn : Q.data.rows d = none := by
              by_cases hn : Q.data.rows d = none
              · exact hn
              · simpa [hc] using (b.exact Q hQ d).1 hn
            have he := congrFun h d
            change overlay P.data.rows (overlayList (LP.map (fun p => p.data.rows))) d =
              overlay Q.data.rows (overlayList (LQ.map (fun p => p.data.rows))) d at he
            simpa [overlay,hPn,hQn,Option.or] using he
        rw [patch_same P Q hP_R, ih hBs LP LQ hL' hK' hR hLP hLQ]

#print axioms selected_has_owner
#print axioms selected_pairwise
#print axioms selected_cut_support
#print axioms selected_rows_injective
end DimerProduct
