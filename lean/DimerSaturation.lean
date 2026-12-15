import DimerGeometry
import DimerEquiv
namespace DimerSaturation
open DimerCore DimerBridge DimerCuts DimerGeometry DimerProfile DimerEquiv

theorem cut_edge_mem {H W : Nat} {F : BoardMatching (H:Int) (W:Int)}
    {es : List (Board (H:Int) (W:Int) × Board (H:Int) (W:Int))}
    (hc : (endpoints (es.map orientToCells)).Perm (boardCells H W))
    (hm : ∀ a ∈ es, F.mate a.1 = a.2) {d : Int} {v w : Board (H:Int) (W:Int)}
    (he : AtCut F d (v,w)) :
    (v.val,w.val) ∈ (es.map orientToCells).filter (crosses d) ∨
    (w.val,v.val) ∈ (es.map orientToCells).filter (crosses d) := by
  rcases he with ⟨hl,hr,hs,hmate⟩
  simp only [Prod.fst,Prod.snd] at hl hr hs hmate
  have hv := hc.symm.mem_iff.mp ((mem_boardCells H W v.val).mpr v.property)
  rw [endpoints_cell_map] at hv
  obtain ⟨u,hu,eq⟩ := List.mem_map.mp hv
  have eu : u = v := Subtype.ext eq
  subst u
  unfold typedEndpoints at hu
  obtain ⟨a,ha,hv⟩ := List.mem_flatMap.mp hu
  have hma := hm a ha
  obtain ⟨a,b⟩ := a
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.fst,Prod.snd] at hv hma
  rcases hv with hv | hv
  · rw [← hv] at ha hma
    have eb : b = w := hma.symm.trans hmate
    rw [eb] at ha
    left
    apply List.mem_filter.mpr
    refine ⟨List.mem_map.mpr ⟨(v,w),ha,rfl⟩, (a_straight_edge_crosses_one_cut hs).mpr ?_⟩
    rw [hl,hr,Int.min_eq_left (by omega)]
  · have ha' : (a,v) ∈ es := hv.symm ▸ ha
    rw [← hv] at hma
    have ea : a = w := (F.inv a).symm.trans ((congrArg F.mate hma).trans hmate)
    rw [ea] at ha'
    right
    apply List.mem_filter.mpr
    refine ⟨List.mem_map.mpr ⟨(w,v),ha',rfl⟩,
      (a_straight_edge_crosses_one_cut (straight_symmetric hs)).mpr ?_⟩
    rw [hl,hr,Int.min_eq_right (by omega)]

theorem mem_cross_cut_edge {H W : Int} {F : BoardMatching H W}
    {es : List (Board H W × Board H W)}
    (hm : ∀ a ∈ es, F.mate a.1 = a.2) {d : Int} {a : Cell × Cell}
    (ha : a ∈ (es.map orientToCells).filter (crosses d)) : ∃ e, AtCut F d e := by
  obtain ⟨ha, hx⟩ := List.mem_filter.mp ha
  obtain ⟨⟨v,w⟩,hmemb,rfl⟩ := List.mem_map.mp ha
  have hmw : F.mate v = w := hm _ hmemb
  have hh := F.edge v
  rw [hmw] at hh
  rcases hh with hs | hh
  · have hmin := (a_straight_edge_crosses_one_cut hs).mp hx
    rcases straight_level hs with h | h
    · rw [Int.min_eq_left (by omega)] at hmin
      exact ⟨(v,w),hmin.symm,by change level w.val = d+1; omega,hs,hmw⟩
    · rw [Int.min_eq_right (by omega)] at hmin
      exact ⟨(w,v),hmin.symm,by change level v.val = d+1; omega,straight_symmetric hs,by rw [← hmw,F.inv]⟩
  · have hx' := a_diagonal_edge_crosses_no_cut d hh
    change crosses d (v.val,w.val) = true at hx
    rw [hx'] at hx
    cases hx

theorem cut_edges_identical {H W : Nat} {F : BoardMatching (H:Int) (W:Int)}
    {es : List (Board (H:Int) (W:Int) × Board (H:Int) (W:Int))}
    (hc : (endpoints (es.map orientToCells)).Perm (boardCells H W))
    (hm : ∀ a ∈ es, F.mate a.1 = a.2) {d : Int} {e f : Board (H:Int) (W:Int) × Board (H:Int) (W:Int)}
    (hb : crossings d (es.map orientToCells) ≤ 1)
    (he : AtCut F d e) (hf : AtCut F d f) : e = f := by
  obtain ⟨v,w⟩ := e
  obtain ⟨x,y⟩ := f
  have same {a b : Cell × Cell}
      (ha : a ∈ (es.map orientToCells).filter (crosses d))
      (hb' : b ∈ (es.map orientToCells).filter (crosses d)) : a = b := by
    unfold crossings at hb
    generalize (es.map orientToCells).filter (crosses d) = t at ha hb' hb
    cases t with
    | nil => simp at ha
    | cons c tl =>
      cases tl with
      | nil => simpa using (List.mem_singleton.mp ha).trans (List.mem_singleton.mp hb').symm
      | cons a tl => simp at hb
  rcases cut_edge_mem hc hm he with h | h <;>
    rcases cut_edge_mem hc hm hf with h' | h'
  · have hh := same h h'
    exact Prod.ext (Subtype.ext (congrArg Prod.fst hh)) (Subtype.ext (congrArg Prod.snd hh))
  · have hh := congrArg (fun a : Cell × Cell => level a.1) (same h h')
    have hl := he.1
    have hr := hf.2.1
    simp only [Prod.fst,Prod.snd] at hh hl hr
    omega
  · have hh := congrArg (fun a : Cell × Cell => level a.1) (same h h')
    have hl := he.2.1
    have hr := hf.1
    simp only [Prod.fst,Prod.snd] at hh hl hr
    omega
  · have hh := same h h'
    exact Prod.ext (Subtype.ext (congrArg Prod.snd hh)) (Subtype.ext (congrArg Prod.fst hh))
def forcedAt (m n i : Nat) : Bool :=
  (profile false ((rectangleLengths m n).map odd))[i]?.getD false

theorem cross_eq_forced (m n : Nat) (hn : 0<n) (hm : n≤m) {es : List (Cell × Cell)}
    (hvec : (rectangleCuts m n).map (fun d => crossings d es) =
      (profile false ((rectangleLengths m n).map odd)).map (fun b => if b then 1 else 0))
    {i : Nat} (hi : i < cutLength m n) :
    crossings (cutBase n + (i:Int)) es = (if forcedAt m n i then 1 else 0) := by
  have hp : i < (profile false ((rectangleLengths m n).map odd)).length := by
    rw [profile_length,List.length_map,rectangle_lengths_length m n hn hm]
    unfold cutLength at hi
    omega
  have hc : i < (rectangleCuts m n).length := by simpa [rectangleCuts] using hi
  have hh := congrArg (fun z : List Nat => z[i]?) hvec
  simp only [List.getElem?_map,List.getElem?_eq_getElem hc,List.getElem?_eq_getElem hp,
    Option.map_some,Option.some.injEq] at hh
  have he : (rectangleCuts m n)[i] = cutBase n + (i : Int) := by
    unfold rectangleCuts
    rw [List.getElem_ofFn]
  rw [he] at hh
  simpa [forcedAt,List.getElem?_eq_getElem hp] using hh

theorem sparse_of_saturation (m n : Nat) (hn : 0<n) (hm : n≤m)
    {F : BoardMatching ((2*n : Nat) : Int) ((2*m : Nat) : Int)}
    {es : List (Board ((2*n : Nat) : Int) ((2*m : Nat) : Int) ×
      Board ((2*n : Nat) : Int) ((2*m : Nat) : Int))}
    (hma : ∀ e ∈ es, F.mate e.1 = e.2)
    (hc : (endpoints (es.map orientToCells)).Perm (boardCells (2*n) (2*m)))
    (hvec : (rectangleCuts m n).map (fun d => crossings d (es.map orientToCells)) =
        (profile false ((rectangleLengths m n).map odd)).map (fun b => if b then 1 else 0)) :
    Sparse F := by
  intro d e f he hf
  have hd : d ∈ rectangleCuts m n := by
    rw [← he.1]
    apply complete_rectangleCuts hn (by omega)
    simpa [Int.natCast_mul] using e.1.property
  obtain ⟨i,hi,hd⟩ := List.mem_iff_getElem.mp hd
  have hi' : i < cutLength m n := by simpa [rectangleCuts] using hi
  have he' : (rectangleCuts m n)[i] = cutBase n + (i : Int) := by
    unfold rectangleCuts
    rw [List.getElem_ofFn]
  have hCount := cross_eq_forced m n hn hm hvec hi'
  rw [← he',hd] at hCount
  have hb : crossings d (es.map orientToCells) ≤ 1 := by
    rw [hCount]; split <;> omega
  exact cut_edges_identical hc hma hb he hf

theorem extractEdge_forced (m n : Nat) (hn : 0<n) (hm : n≤m)
    {F : BoardMatching ((2*n : Nat) : Int) ((2*m : Nat) : Int)}
    {es : List (Board ((2*n : Nat) : Int) ((2*m : Nat) : Int) ×
      Board ((2*n : Nat) : Int) ((2*m : Nat) : Int))}
    (hma : ∀ e ∈ es, F.mate e.1 = e.2)
    (hc : (endpoints (es.map orientToCells)).Perm (boardCells (2*n) (2*m)))
    (hvec : (rectangleCuts m n).map (fun d => crossings d (es.map orientToCells)) =
        (profile false ((rectangleLengths m n).map odd)).map (fun b => if b then 1 else 0))
    {i : Nat} (hi : i < cutLength m n) :
    (extractEdge F (cutBase n + (i:Int))).isSome = forcedAt m n i := by
  classical
  have h := cross_eq_forced m n hn hm hvec hi
  unfold extractEdge
  split
  · next ha =>
    obtain ⟨⟨v,w⟩,ha⟩ := ha
    have hp : 0 < crossings (cutBase n + (i:Int)) (es.map orientToCells) := by
      apply List.length_pos_iff_exists_mem.mpr
      rcases cut_edge_mem hc hma ha with hl | hr
      · exact ⟨_,hl⟩
      · exact ⟨_,hr⟩
    rw [h] at hp
    change true = forcedAt m n i
    split at hp
    · next he => exact he.symm
    · omega
  · next ha =>
    have hz : crossings (cutBase n + (i:Int)) (es.map orientToCells) = 0 := by
      apply Classical.byContradiction
      intro no
      have hh : 0 < ((es.map orientToCells).filter (crosses (cutBase n + (i:Int)))).length := by
        exact Nat.pos_of_ne_zero no
      obtain ⟨_,he⟩ := List.length_pos_iff_exists_mem.mp hh
      exact ha (mem_cross_cut_edge hma he)
    rw [h] at hz
    change false = forcedAt m n i
    cases hb : forcedAt m n i
    · rfl
    · simp [hb] at hz
theorem cross_normalized {H W : Int} {F : BoardMatching H W}
    {d : Int} {v w : Board H W} (hmw : F.mate v = w)
    (hx : crosses d (v.val,w.val)) : AtCut F d (v,w) ∨ AtCut F d (w,v) := by
  have hh := F.edge v
  rw [hmw] at hh
  rcases hh with hs | hh
  · have hmin := (a_straight_edge_crosses_one_cut hs).mp hx
    rcases straight_level hs with h | h
    · rw [Int.min_eq_left (by omega)] at hmin
      exact Or.inl ⟨hmin.symm,by change level w.val = d+1; omega,hs,hmw⟩
    · rw [Int.min_eq_right (by omega)] at hmin
      exact Or.inr ⟨hmin.symm,by change level v.val = d+1; omega,straight_symmetric hs,
        by rw [← hmw,F.inv]⟩
  · have hx' := a_diagonal_edge_crosses_no_cut d hh
    rw [hx'] at hx
    cases hx

theorem sublist_endpoints {l r : List (Cell × Cell)} (h : l.Sublist r) :
    (endpoints l).Sublist (endpoints r) := by
  induction h with
  | slnil => exact List.Sublist.slnil
  | cons e _ ih =>
    change (endpoints _).Sublist (e.1 :: e.2 :: endpoints _)
    exact ih.cons _ |>.cons _
  | cons₂ e _ ih =>
    change (e.1 :: e.2 :: endpoints _).Sublist (e.1 :: e.2 :: endpoints _)
    exact ih.cons₂ _ |>.cons₂ _

theorem crossings_eq_bit_of_sparse {H W : Nat} {F : BoardMatching (H:Int) (W:Int)}
    {es : List (Board (H:Int) (W:Int) × Board (H:Int) (W:Int))}
    (hc : (endpoints (es.map orientToCells)).Perm (boardCells H W))
    (hm : ∀ a ∈ es, F.mate a.1 = a.2) (hs : Sparse F) (d : Int) :
    crossings d (es.map orientToCells) = if (extractEdge F d).isSome then 1 else 0 := by
  classical
  have hnd := hc.symm.nodup (boardCells_nodup H W)
  have same {a b : Cell × Cell}
      (ha : a ∈ (es.map orientToCells).filter (crosses d))
      (hb : b ∈ (es.map orientToCells).filter (crosses d)) :
      a = b ∨ a = (b.2,b.1) := by
    obtain ⟨ha,haC⟩ := List.mem_filter.mp ha
    obtain ⟨⟨v,w⟩,hv,rfl⟩ := List.mem_map.mp ha
    obtain ⟨hb,hbC⟩ := List.mem_filter.mp hb
    obtain ⟨⟨x,y⟩,hy,rfl⟩ := List.mem_map.mp hb
    rcases cross_normalized (hm _ hv) haC with h | h <;>
      rcases cross_normalized (hm _ hy) hbC with h' | h'
    · have hh := hs h h'
      cases hh
      exact Or.inl rfl
    · have hh := hs h h'
      cases hh
      exact Or.inr rfl
    · have hh := hs h h'
      cases hh
      exact Or.inr rfl
    · have hh := hs h h'
      cases hh
      exact Or.inl rfl
  have hbound : crossings d (es.map orientToCells) ≤ 1 := by
    generalize hE : (es.map orientToCells).filter (crosses d) = t
    change ((es.map orientToCells).filter (crosses d)).length ≤ 1
    rw [hE]
    cases t with
    | nil => simp
    | cons a tl =>
      cases tl with
      | nil => simp
      | cons b tl =>
        have ha : a ∈ (es.map orientToCells).filter (crosses d) := by simp [hE]
        have hb : b ∈ (es.map orientToCells).filter (crosses d) := by simp [hE]
        have hp := same ha hb
        have hsub := (List.filter_sublist (p := crosses d) (l := es.map orientToCells))
        rw [hE] at hsub
        have hpHead : a.1 = b.1 ∨ a.1 = b.2 := by
          rcases hp with hp | hp
          · exact Or.inl (congrArg Prod.fst hp)
          · exact Or.inr (congrArg Prod.fst hp)
        have hsubE : (endpoints (a::b::tl)).Sublist (endpoints (es.map orientToCells)) := by
          exact sublist_endpoints hsub
        have hn := hsubE.nodup hnd
        change (a.1 :: a.2 :: b.1 :: b.2 :: endpoints tl).Nodup at hn
        rcases hpHead with he | he
        · exact False.elim ((List.nodup_cons.mp hn).1 (by simp [he]))
        · exact False.elim ((List.nodup_cons.mp hn).1 (by simp [he]))
  unfold extractEdge
  split
  · next ha =>
    obtain ⟨⟨v,w⟩,he⟩ := ha
    have hp : 0 < crossings d (es.map orientToCells) := by
      apply List.length_pos_iff_exists_mem.mpr
      rcases cut_edge_mem hc hm he with hl | hr
      · exact ⟨_,hl⟩
      · exact ⟨_,hr⟩
    simp; omega
  · next ha =>
    simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
    apply Classical.byContradiction
    intro no
    obtain ⟨_,he⟩ := List.length_pos_iff_exists_mem.mp (Nat.pos_of_ne_zero no)
    exact ha (mem_cross_cut_edge hm he)
theorem total_eq_straight {cuts : List Int} (hn : cuts.Nodup) {es : List (Cell × Cell)}
    (legal : ∀ e ∈ es, Straight e.1 e.2 ∨ Diagonal e.1 e.2)
    (cover : ∀ e ∈ es, min (level e.1) (level e.2) ∈ cuts) :
    totalCrossings cuts es = nStraight es := by
  induction es with
  | nil =>
    unfold nStraight
    simp only [List.countP_nil]
    induction cuts with
    | nil => rfl
    | cons d ds ih =>
      simp [totalCrossings,crossings] at *
      exact ih hn.2
  | cons e es ih =>
    rw [totalCrossings_cons,nStraight,List.countP_cons]
    have hI := ih (fun u hu => legal u (List.mem_cons_of_mem e hu))
      (fun u hu => cover u (List.mem_cons_of_mem e hu))
    unfold nStraight at hI
    rcases legal e (by simp) with hS | hD
    · rw [edge_crossed_cuts_straight hS cuts hn, if_pos (cover e (by simp))]
      simp [straightBool,hS,hI,Nat.add_comm]
    · rw [edge_crossed_cuts_diagonal hD]
      have hnS : ¬ Straight e.1 e.2 := fun he => straight_not_diagonal he hD
      simp [straightBool,hnS,hI]

theorem total_rectangle_eq_straight (m n : Nat) (hn : 0<n) (hm : n≤m)
    {F : BoardMatching ((2*n : Nat) : Int) ((2*m : Nat) : Int)}
    {es : List (Board ((2*n : Nat) : Int) ((2*m : Nat) : Int) ×
      Board ((2*n : Nat) : Int) ((2*m : Nat) : Int))}
    (hma : ∀ e ∈ es, F.mate e.1 = e.2) :
    totalCrossings (rectangleCuts m n) (es.map orientToCells) = nStraight (es.map orientToCells) := by
  have positive : 0<m := by omega
  apply total_eq_straight (cutNodup ..)
  · intro e he
    obtain ⟨⟨v,w⟩,h,rfl⟩ := List.mem_map.mp he
    have h' := F.edge v
    rw [hma _ h] at h'
    exact h'
  · intro e he
    obtain ⟨⟨v,w⟩,_,rfl⟩ := List.mem_map.mp he
    change min (level v.val) (level w.val) ∈ rectangleCuts m n
    have hv := complete_rectangleCuts hn positive (by simpa [Int.natCast_mul] using v.property)
    have hw := complete_rectangleCuts hn positive (by simpa [Int.natCast_mul] using w.property)
    by_cases h : level v.val ≤ level w.val
    · rwa [Int.min_eq_left h]
    · rwa [Int.min_eq_right (by omega)]

theorem saturated_iff_forced (m n : Nat) (hn : 0<n) (hm : n≤m)
    (F : BoardMatching ((2*n : Nat) : Int) ((2*m : Nat) : Int)) :
    ∃ es : List (Board ((2*n : Nat) : Int) ((2*m : Nat) : Int) ×
      Board ((2*n : Nat) : Int) ((2*m : Nat) : Int)),
      (∀ e ∈ es, F.mate e.1 = e.2) ∧
      (endpoints (es.map orientToCells)).Perm (boardCells (2*n) (2*m)) ∧
      (weight (profile false ((rectangleLengths m n).map odd))) ≤ nStraight (es.map orientToCells) ∧
      (nStraight (es.map orientToCells) = (weight (profile false ((rectangleLengths m n).map odd))) ↔
         Sparse F ∧ ∀ i < cutLength m n,
           (extractEdge F (cutBase n + (i:Int))).isSome = forcedAt m n i) := by
  obtain ⟨es,hM,hC,hL,hS⟩ := cut_profile_lower_and_saturation m n hn hm F
  refine ⟨es,hM,hC,hL,?_⟩
  constructor
  · intro hh
    exact ⟨sparse_of_saturation m n hn hm hM hC (hS hh),
      fun _ hi => extractEdge_forced m n hn hm hM hC (hS hh) hi⟩
  · rintro ⟨hs,hf⟩
    rw [← total_rectangle_eq_straight m n hn hm hM, totalCrossings]
    have hvec : (rectangleCuts m n).map (fun d => crossings d (es.map orientToCells)) =
        (profile false ((rectangleLengths m n).map odd)).map (fun b => if b then 1 else 0) := by
      apply List.ext_getElem
      · simp [rectangleCuts,profile_length,rectangle_lengths_length m n hn hm]
        unfold cutLength
        omega
      · intro i hi hp
        have hc : i < (rectangleCuts m n).length := by simpa only [List.length_map] using hi
        have hi' : i < cutLength m n := by simpa [rectangleCuts] using hc
        have hp' : i < (profile false ((rectangleLengths m n).map odd)).length := by
          simpa only [List.length_map] using hp
        rw [List.getElem_map,List.getElem_map]
        have he : (rectangleCuts m n)[i] = cutBase n + (i:Int) := by
          unfold rectangleCuts
          rw [List.getElem_ofFn]
        rw [he,crossings_eq_bit_of_sparse hC hM hs,hf i hi']
        simp [forcedAt,List.getElem?_eq_getElem hp']
    rw [hvec,sum_bits_eq_weight]

end DimerSaturation
