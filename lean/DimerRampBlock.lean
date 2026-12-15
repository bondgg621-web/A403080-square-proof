import DimerRampPatch
import DimerProduct

namespace DimerRampBlock
open DimerCore DimerBridge DimerMasks DimerLocal DimerSystem DimerRows DimerGlue
  DimerRampEmbed DimerRampPatch DimerProduct

theorem attachNodup {α : Type} (l : List α) (h : l.Nodup) : l.attach.Nodup := by
  have ha : (l.attach.map Subtype.val) = l := by simp
  have hm : (l.attach.map Subtype.val).Nodup := by rw [ha]; exact h
  exact (List.pairwise_map.1 hm).imp (fun ne z => ne (congrArg Subtype.val z))

theorem edges_of_support {H W : Int} (P : Patch H W) (m : Int)
    (hs : ∀ k, P.data.rows k ≠ none ↔ k=m-1 ∨ k=m) :
    ∃ a b c e : Board H W,
    (toCut P.data).edge (m-2) = none ∧ (toCut P.data).edge (m-1) = some (a,b) ∧
    (toCut P.data).edge m = some (c,e) ∧ (toCut P.data).edge (m+1) = none := by
  let A := toCut P.data
  have he (k : Int) : A.edge k ≠ none ↔ k=m-1 ∨ k=m := by
    have hr : rowsOf A k = P.data.rows k := congrFun (rowsOf_toCut P.data) k
    rw [← hs k,← hr]
    cases hh : A.edge k <;> simp [rowsOf,hh]
  have hn (k : Int) : k≠m-1 → k≠m → A.edge k = none := by
    intro ha hb
    cases hk : A.edge k with
    | none => rfl
    | some r => exact False.elim ((he k).1 (by simp [hk]) |>.elim ha hb)
  have h₁ := (he (m-1)).2 (Or.inl rfl)
  have h₂ := (he m).2 (Or.inr rfl)
  cases hx : A.edge (m-1) with
  | none => exact False.elim (h₁ hx)
  | some ab =>
    cases hy : A.edge m with
    | none => exact False.elim (h₂ hy)
    | some ce => exact ⟨ab.1,ab.2,ce.1,ce.2,hn _ (by omega) (by omega),rfl,rfl,
                          hn _ (by omega) (by omega)⟩

theorem good_of_support {H W : Int} (P : Patch H W) (m : Int)
    (hs : ∀ k, P.data.rows k ≠ none ↔ k=m-1 ∨ k=m) :
    ∀ k, k=m-1 ∨ k=m ∨ k=m+1 →
      good (low k) (high H W k) (marksOf (rowsOf (toCut P.data)) k) := by
  intro k hk
  rw [rowsOf_toCut]
  apply P.goodOn
  rcases hk with rfl | rfl | rfl
  · exact Or.inr ((hs _).2 (Or.inl rfl))
  · exact Or.inr ((hs _).2 (Or.inr rfl))
  · exact Or.inl ((hs _).2 (Or.inr (by omega)))

theorem patch_recover_of_edges {H W : Int} (P : Patch H W) (m : Int)
    (hs : ∀ k, P.data.rows k ≠ none ↔ k=m-1 ∨ k=m)
    (t : Triple H W) (hl : pairLegal (m-1) t.1) (hr : pairLegal m t.2) (hn : t.1.2 ≠ t.2.1)
    (e₁ : (toCut P.data).edge (m-1) = some t.1)
    (e₂ : (toCut P.data).edge m = some t.2) :
    P.data.rows = rowsOf (cutFromTriple m t hl hr hn) := by
  obtain ⟨ha,hb,hNone⟩ := cutFromTriple_values m t hl hr hn
  rw [← rowsOf_toCut P.data]
  funext k
  by_cases h₁ : k=m-1
  · subst k
    simp only [rowsOf,e₁,ha]
  · by_cases h₂ : k=m
    · subst k
      simp only [rowsOf,e₂,hb]
    · have h := hNone k h₁ h₂
      have hr₀ : P.data.rows k = none := by
        cases hv : P.data.rows k with
        | none => rfl
        | some r => exact False.elim (((hs k).1 (by simp [hv])).elim h₁ h₂)
      rw [rowsOf_toCut,hr₀,rowsOf,h]
      rfl


theorem positivePatch_inj {H W d : Int} {j : Nat} (h : RampBounds H W d j)
    (p q : BlockPlacement) (hp : PlacementValid j p) (hq : PlacementValid j q)
    (he : positivePatch h p hp = positivePatch h q hq) : p=q := by
  have hr : rowsOf (positiveCuts h p hp) = rowsOf (positiveCuts h q hq) :=
    congrArg (fun P : Patch H W => P.data.rows) he
  have he := cuts_determined_by_rows _ _ hr
  have h₁ := congrFun he (d-1)
  have h₂ := congrFun he d
  have ⟨pa,pb,_⟩ := cutFromTriple_values d (positiveTriple h p hp)
    (positiveLegal h p hp).1 (positiveLegal h p hp).2.1 (positiveLegal h p hp).2.2
  have ⟨qa,qb,_⟩ := cutFromTriple_values d (positiveTriple h q hq)
    (positiveLegal h q hq).1 (positiveLegal h q hq).2.1 (positiveLegal h q hq).2.2
  change (cutFromTriple d (positiveTriple h p hp) _ _ _).edge (d-1) =
    (cutFromTriple d (positiveTriple h q hq) _ _ _).edge (d-1) at h₁
  change (cutFromTriple d (positiveTriple h p hp) _ _ _).edge d =
    (cutFromTriple d (positiveTriple h q hq) _ _ _).edge d at h₂
  rw [pa,qa] at h₁
  rw [pb,qb] at h₂
  have ht := Prod.ext (Option.some.inj h₁) (Option.some.inj h₂)
  rw [← positive_decode_encode h p hp, ← positive_decode_encode h q hq,ht]

theorem positivePatch_complete {H W d : Int} {j : Nat} (h : RampBounds H W d j)
    (P : Patch H W) (hs : ∀ k, P.data.rows k ≠ none ↔ k=d-1 ∨ k=d) :
    ∃ p, ∃ hp : PlacementValid j p, P = positivePatch h p hp := by
  obtain ⟨a,b,c,e,hx,ha,hb,hy⟩ := edges_of_support P d hs
  obtain ⟨hv,ht⟩ := positiveRecover h (toCut P.data) a b c e hx ha hb hy
    (good_of_support P d hs)
  refine ⟨positiveDecode ((a,b),(c,e)),hv,patch_same _ _ ?_⟩
  change P.data.rows = rowsOf (positiveCuts h _ hv)
  apply patch_recover_of_edges P d hs _ _ _ _
  · simpa only [ht] using ha
  · simpa only [ht] using hb

def positiveBlock {H W d : Int} {j : Nat} (h : RampBounds H W d j) : Block H W where
  cut k := decide (k=d-1 ∨ k=d)
  options := (rampPlacements j).attach.map fun p => positivePatch h p.val ((ramp_placement_enumerates j).2.2 _ |>.1 p.property)
  noDup := by
    apply nodup_map_of_inj_on _ _ (attachNodup _ (ramp_placement_enumerates j).1)
    intro p hp q hq he
    apply Subtype.ext
    exact positivePatch_inj h p.val q.val _ _ he
  exact := by
    intro P hP k
    obtain ⟨p,_,rfl⟩ := List.mem_map.mp hP
    have hv := ((ramp_placement_enumerates j).2.2 _).1 p.property
    obtain ⟨ha,hb,hn⟩ := positiveRows h p.val hv
    change rowsOf (positiveCuts h p.val hv) k ≠ none ↔ _ 
    simp only [decide_eq_true_eq]
    by_cases h₁ : k=d-1
    · subst k; simp only [ha,Option.some_ne_none,true_or]
      simp
    · by_cases h₂ : k=d
      · subst k; simp [hb]
      · simp [h₁,h₂,hn k h₁ h₂]
  complete := by
    intro P hs
    have hs' : ∀ k, P.data.rows k ≠ none ↔ k=d-1 ∨ k=d := by simpa using hs
    obtain ⟨p,hv,rfl⟩ := positivePatch_complete h P hs'
    have hm : p ∈ rampPlacements j := ((ramp_placement_enumerates j).2.2 p).2 hv
    exact List.mem_map.mpr ⟨⟨p,hm⟩,List.mem_attach _ _,rfl⟩

theorem positiveBlock_length {H W d : Int} {j : Nat} (h : RampBounds H W d j) :
    (positiveBlock h).options.length = j*(j+1) := by
  simpa [positiveBlock] using (ramp_placement_enumerates j).2.1

#print axioms positiveBlock
#print axioms positiveBlock_length


theorem negativePatch_inj {H W d : Int} {j : Nat} (h : RampBounds W H d j)
    (p q : BlockPlacement) (hp : PlacementValid j p) (hq : PlacementValid j q)
    (he : negativePatch h p hp = negativePatch h q hq) : p=q := by
  have hr : rowsOf (negativeCuts h p hp) = rowsOf (negativeCuts h q hq) :=
    congrArg (fun P : Patch H W => P.data.rows) he
  have he := cuts_determined_by_rows _ _ hr
  have h₁ := congrFun he ((-d)-1)
  have h₂ := congrFun he (-d)
  have ⟨pa,pb,_⟩ := cutFromTriple_values (-d) (negativeTriple h p hp)
    (negativeLegal h p hp).1 (negativeLegal h p hp).2.1 (negativeLegal h p hp).2.2
  have ⟨qa,qb,_⟩ := cutFromTriple_values (-d) (negativeTriple h q hq)
    (negativeLegal h q hq).1 (negativeLegal h q hq).2.1 (negativeLegal h q hq).2.2
  change (cutFromTriple (-d) (negativeTriple h p hp) _ _ _).edge ((-d)-1) =
    (cutFromTriple (-d) (negativeTriple h q hq) _ _ _).edge ((-d)-1) at h₁
  change (cutFromTriple (-d) (negativeTriple h p hp) _ _ _).edge (-d) =
    (cutFromTriple (-d) (negativeTriple h q hq) _ _ _).edge (-d) at h₂
  rw [pa,qa] at h₁
  rw [pb,qb] at h₂
  have ht := Prod.ext (Option.some.inj h₁) (Option.some.inj h₂)
  rw [← negative_decode_encode h p hp, ← negative_decode_encode h q hq,ht]

theorem negativePatch_complete {H W d : Int} {j : Nat} (h : RampBounds W H d j)
    (P : Patch H W) (hs : ∀ k, P.data.rows k ≠ none ↔ k=(-d)-1 ∨ k=(-d)) :
    ∃ p, ∃ hp : PlacementValid j p, P = negativePatch h p hp := by
  obtain ⟨a,b,c,e,hx,ha,hb,hy⟩ := edges_of_support P (-d) hs
  obtain ⟨hv,ht⟩ := negativeRecover h (toCut P.data) a b c e hx ha hb hy
    (good_of_support P (-d) hs)
  refine ⟨negativeDecode ((a,b),(c,e)),hv,patch_same _ _ ?_⟩
  change P.data.rows = rowsOf (negativeCuts h _ hv)
  apply patch_recover_of_edges P (-d) hs _ _ _ _
  · simpa only [ht] using ha
  · simpa only [ht] using hb

def negativeBlock {H W d : Int} {j : Nat} (h : RampBounds W H d j) : Block H W where
  cut k := decide (k=(-d)-1 ∨ k=(-d))
  options := (rampPlacements j).attach.map fun p => negativePatch h p.val ((ramp_placement_enumerates j).2.2 _ |>.1 p.property)
  noDup := by
    apply nodup_map_of_inj_on _ _ (attachNodup _ (ramp_placement_enumerates j).1)
    intro p hp q hq he
    apply Subtype.ext
    exact negativePatch_inj h p.val q.val _ _ he
  exact := by
    intro P hP k
    obtain ⟨p,_,rfl⟩ := List.mem_map.mp hP
    have hv := ((ramp_placement_enumerates j).2.2 _).1 p.property
    obtain ⟨ha,hb,hn⟩ := negativeRows h p.val hv
    change rowsOf (negativeCuts h p.val hv) k ≠ none ↔ _ 
    simp only [decide_eq_true_eq]
    by_cases h₁ : k=(-d)-1
    · subst k; simp only [ha,Option.some_ne_none,true_or]
      simp
    · by_cases h₂ : k=(-d)
      · subst k; simp [hb]
      · simp [h₁,h₂,hn k h₁ h₂]
  complete := by
    intro P hs
    have hs' : ∀ k, P.data.rows k ≠ none ↔ k=(-d)-1 ∨ k=(-d) := by simpa using hs
    obtain ⟨p,hv,rfl⟩ := negativePatch_complete h P hs'
    have hm : p ∈ rampPlacements j := ((ramp_placement_enumerates j).2.2 p).2 hv
    exact List.mem_map.mpr ⟨⟨p,hm⟩,List.mem_attach _ _,rfl⟩

theorem negativeBlock_length {H W d : Int} {j : Nat} (h : RampBounds W H d j) :
    (negativeBlock h).options.length = j*(j+1) := by
  simpa [negativeBlock] using (ramp_placement_enumerates j).2.1

#print axioms negativeBlock
#print axioms negativeBlock_length

end DimerRampBlock

