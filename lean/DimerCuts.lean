import DimerBridge
namespace DimerCuts
open DimerCore DimerBridge

theorem ne_mate {H W : Int} (F : BoardMatching H W) (v : Board H W) :
    F.mate v ≠ v := by
  intro h
  have he := F.edge v
  rw [h] at he
  rcases he with hs | hd
  · have h' := straight_level hs
    omega
  · rcases hd with ⟨h',_⟩ | ⟨h',_⟩ <;> omega

def orientToCells {H W : Int} (e : Board H W × Board H W) : Cell × Cell := (e.1.val,e.2.val)
def typedEndpoints {α : Type} (es : List (α × α)) : List α :=
  es.flatMap fun e => [e.1,e.2]

theorem exists_edgeList_cover {H W : Int} (F : BoardMatching H W)
    (vs : List (Board H W)) (hn : vs.Nodup)
    (closed : ∀ v ∈ vs, F.mate v ∈ vs) :
    ∃ es : List (Board H W × Board H W), (typedEndpoints es).Perm vs ∧
      ∀ e ∈ es, F.mate e.1 = e.2 := by
  classical
  suffices h : ∀ n, ∀ vs : List (Board H W), vs.length = n → vs.Nodup →
      (∀ v ∈ vs, F.mate v ∈ vs) →
      ∃ es : List (Board H W × Board H W), (typedEndpoints es).Perm vs ∧
        ∀ e ∈ es, F.mate e.1 = e.2 from h vs.length vs rfl hn closed
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro vs hlen hnd hc
    cases vs with
    | nil => exact ⟨[], List.Perm.nil, by simp⟩
    | cons v rest =>
      have hd : rest.Nodup := (List.nodup_cons.mp hnd).2
      have hb : v ∉ rest := (List.nodup_cons.mp hnd).1
      let w := F.mate v
      have hwne : w ≠ v := ne_mate F v
      have hw : w ∈ rest := by
        have h' := hc v (by simp)
        exact (List.mem_cons.mp h').resolve_left hwne
      let rs := rest.erase w
      have hrs : rs.length < n := by
        change (rest.erase w).length < n
        rw [List.length_erase_of_mem hw]
        simp at hlen
        omega
      have hrsnd : rs.Nodup := hd.erase w
      have hrsclosed : ∀ u ∈ rs, F.mate u ∈ rs := by
        intro u hu
        obtain ⟨hun,hur⟩ := hd.mem_erase_iff.mp hu
        have hru : F.mate u ∈ v::rest := hc u (List.mem_cons_of_mem _ hur)
        have hN0 : F.mate u ≠ v := by
          intro h
          have hh := congrArg F.mate h
          rw [F.inv u] at hh
          exact hun hh
        have hN1 : F.mate u ≠ w := by
          intro h
          have hh := congrArg F.mate h
          rw [F.inv u,show F.mate w = v from F.inv v] at hh
          exact hb (hh ▸ hur)
        exact hd.mem_erase_iff.mpr ⟨hN1,(List.mem_cons.mp hru).resolve_left hN0⟩
      obtain ⟨es,hp,hl⟩ := ih rs.length hrs rs rfl hrsnd hrsclosed
      refine ⟨(v,w)::es, ?_, ?_⟩
      · change (v::w::typedEndpoints es).Perm (v::rest)
        exact ((hp.cons w).trans (List.perm_cons_erase hw).symm).cons v
      · intro e he
        rcases List.mem_cons.mp he with he | he
        · rw [he]
        · exact hl e he

theorem endpoints_cell_map {H W : Int} (es : List (Board H W × Board H W)) :
    endpoints (es.map orientToCells) = (typedEndpoints es).map Subtype.val := by
  induction es with
  | nil => rfl
  | cons e es ih =>
      simp [endpoints,typedEndpoints,orientToCells,List.flatMap_cons] at *
      simpa using ih

def boardIndex (H W : Nat) (i : Fin (H*W)) : Board (H : Int) (W : Int) := by
  have hw : W > 0 := by
    by_cases h : W = 0
    · exact False.elim (by simpa [h] using i.isLt)
    · omega
  have hr : i.val / W < H :=
    Nat.div_lt_of_lt_mul (by simpa only [Nat.mul_comm W H] using i.isLt)
  have hc := Nat.mod_lt i.val hw
  exact ⟨((((i.val/W : Nat) : Int)), (((i.val%W : Nat) : Int))), by unfold onBoard; exact ⟨Int.ofNat_nonneg _,by omega,Int.ofNat_nonneg _,by omega⟩⟩

def boardEnum (H W : Nat) : List (Board (H : Int) (W : Int)) :=
  List.ofFn (boardIndex H W)

theorem boardIndex_inj {H W : Nat} {i j : Fin (H*W)}
    (h : boardIndex H W i = boardIndex H W j) : i = j := by
  have hr : i.val / W = j.val / W := by
    have hh := congrArg (fun v : Board (H : Int) (W : Int) => v.val.1) h
    change ((i.val / W : Nat) : Int) = ((j.val / W : Nat) : Int) at hh
    omega
  have hc : i.val % W = j.val % W := by
    have hh := congrArg (fun v : Board (H : Int) (W : Int) => v.val.2) h
    change ((i.val % W : Nat) : Int) = ((j.val % W : Nat) : Int) at hh
    omega
  apply Fin.ext
  rw [← Nat.div_add_mod i.val W, ← Nat.div_add_mod j.val W, hr,hc]

theorem boardEnum_nodup (H W : Nat) : (boardEnum H W).Nodup := by
  unfold boardEnum List.Nodup
  rw [List.pairwise_iff_getElem]
  intro a b ha hb hab
  simp only [List.getElem_ofFn]
  intro hEq
  have hIndex := congrArg Fin.val (boardIndex_inj hEq)
  exact (Nat.ne_of_lt hab) hIndex

theorem mem_boardEnum (H W : Nat) (v : Board (H : Int) (W : Int)) :
    v ∈ boardEnum H W := by
  rw [boardEnum,List.mem_ofFn]
  obtain ⟨⟨r,c⟩,hv⟩ := v
  obtain ⟨hr0,hr,hc0,hc⟩ := hv
  change 0 ≤ r at hr0
  change r < (H : Int) at hr
  change 0 ≤ c at hc0
  change c < (W : Int) at hc
  have hrN : r.toNat < H := (Int.toNat_lt hr0).mpr hr
  have hcN : c.toNat < W := (Int.toNat_lt hc0).mpr hc
  have hWP : W > 0 := by omega
  have hiLt : W*r.toNat+c.toNat < H*W := by
    have hm : W*r.toNat + W ≤ W*H := by
      rw [← Nat.mul_succ]
      exact Nat.mul_le_mul_left W (by omega)
    rw [Nat.mul_comm H W]
    omega
  refine ⟨⟨W*r.toNat+c.toNat,hiLt⟩,?_⟩
  apply Subtype.ext
  apply Prod.ext
  · change (((W*r.toNat + c.toNat)/W : Nat) : Int) = r
    rw [Nat.mul_add_div hWP, Nat.div_eq_of_lt hcN, Nat.add_zero,Int.toNat_of_nonneg hr0]
  · change (((W*r.toNat + c.toNat)%W : Nat) : Int) = c
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hcN,Int.toNat_of_nonneg hc0]

def boardCells (H W : Nat) : List Cell := (boardEnum H W).map Subtype.val

theorem actual_edges {H W : Nat} (F : BoardMatching (H : Int) (W : Int)) :
    ∃ es : List (Board (H : Int) (W : Int) × Board (H : Int) (W : Int)),
      (endpoints (es.map orientToCells)).Perm (boardCells H W) ∧
      ∀ e ∈ es, F.mate e.1 = e.2 := by
  obtain ⟨es,hc,hf⟩ := exists_edgeList_cover F (boardEnum H W)
    (boardEnum_nodup H W) (fun v _ => mem_boardEnum H W (F.mate v))
  refine ⟨es,?_,hf⟩
  rw [endpoints_cell_map]
  exact hc.map Subtype.val

theorem actual_cut_parity {H W : Nat} (F : BoardMatching (H : Int) (W : Int)) :
    ∃ es : List (Board (H : Int) (W : Int) × Board (H : Int) (W : Int)),
      (∀ e ∈ es, F.mate e.1 = e.2) ∧
      ∀ d : Int, ((boardCells H W).filter (side d)).length % 2 =
        crossings d (es.map orientToCells) % 2 := by
  obtain ⟨es,hc,hf⟩ := actual_edges F
  refine ⟨es,hf,?_⟩
  intro d
  have hp := cut_parity d (es.map orientToCells)
  rwa [tally_endpoints,(hc.filter (side d)).length_eq] at hp

noncomputable def straightBool (e : Cell × Cell) : Bool := by
  classical
  exact decide (Straight e.1 e.2)

noncomputable def nStraight (es : List (Cell × Cell)) : Nat := es.countP straightBool
def totalCrossings (ds : List Int) (es : List (Cell × Cell)) : Nat :=
  (ds.map (fun d => crossings d es)).sum

theorem totalCrossings_cons (ds : List Int) (e : Cell × Cell) (es : List (Cell × Cell)) :
    totalCrossings ds (e::es) = ds.countP (fun d => crosses d e) + totalCrossings ds es := by
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    simp only [totalCrossings,List.map_cons,List.sum_cons] at *
    rw [ih]
    rw [List.countP_cons]
    unfold crossings
    by_cases h : crosses d e = true <;> simp [List.filter_cons,h] <;> omega

theorem list_filter_single {xs : List Int} (hn : xs.Nodup) (i : Int) :
    xs.countP (fun j => decide (j = i)) = if i ∈ xs then 1 else 0 := by
  induction xs with
  | nil => simp
  | cons hd tl ih =>
    obtain ⟨hnm,hnt⟩ := List.nodup_cons.mp hn
    rw [List.countP_cons,ih hnt]
    by_cases hiv : hd = i
    · subst hd
      simp [hnm]
    · simp [hiv,Ne.symm hiv]

theorem edge_crossed_cuts_straight {e : Cell × Cell} (he : Straight e.1 e.2)
    (cuts : List Int) (hn : cuts.Nodup) :
    cuts.countP (fun d => crosses d e) =
       if min (level e.1) (level e.2) ∈ cuts then 1 else 0 := by
  have h : (fun d => crosses d e) =
      (fun d => decide (d = min (level e.1) (level e.2))) := by
    funext d
    apply Bool.eq_iff_iff.mpr
    rw [decide_eq_true_eq]
    exact a_straight_edge_crosses_one_cut he
  rw [h]
  exact list_filter_single hn _

theorem edge_crossed_cuts_diagonal {e : Cell × Cell} (he : Diagonal e.1 e.2)
    (cuts : List Int) : cuts.countP (fun d => crosses d e) = 0 := by
  apply List.countP_eq_zero.mpr
  intro d _
  rw [a_diagonal_edge_crosses_no_cut d he]
  decide

theorem total_crossings_budget {cuts : List Int} (hn : cuts.Nodup) {es : List (Cell × Cell)}
    (legal : ∀ e ∈ es, Straight e.1 e.2 ∨ Diagonal e.1 e.2) :
    totalCrossings cuts es ≤ nStraight es := by
  induction es with
  | nil =>
    unfold nStraight
    simp only [List.countP_nil]
    have hz : ∀ ls : List Int, totalCrossings ls [] = 0 := by
      intro ls
      induction ls with
      | nil => rfl
      | cons d ds ih =>
        simp [totalCrossings,crossings] at *
        exact ih
    simp [hz]
  | cons e es ih =>
    rw [totalCrossings_cons,nStraight,List.countP_cons]
    have hI := ih (fun u hu => legal u (List.mem_cons_of_mem e hu))
    unfold nStraight at hI
    rcases legal e (by simp) with hS | hD
    · rw [edge_crossed_cuts_straight hS cuts hn]
      simp [straightBool,hS]
      split <;> omega
    · rw [edge_crossed_cuts_diagonal hD]
      have hnS : ¬ Straight e.1 e.2 := fun he => straight_not_diagonal he hD
      simp [straightBool,hnS]
      exact hI

def prefixLoads (H W : Nat) (cuts : List Int) : List Nat :=
    cuts.map (fun d => ((boardCells H W).filter (side d)).length)

theorem align_cuts {H W : Nat} {es : List (Cell × Cell)}
    (cover : (endpoints es).Perm (boardCells H W)) (ds : List Int) :
    ParityAlign (prefixLoads H W ds) (ds.map fun d => crossings d es) := by
  induction ds with
  | nil => exact .nil
  | cons d ds ih =>
    apply ParityAlign.cons _ ih
    have hp := cut_parity d es
    rwa [tally_endpoints,(cover.filter (side d)).length_eq] at hp

theorem actual_straight_lower_and_saturation {H W : Nat}
    (F : BoardMatching (H : Int) (W : Int)) (cuts : List Int) (hn : cuts.Nodup) :
    ∃ es : List (Board (H : Int) (W : Int) × Board (H : Int) (W : Int)),
      (∀ e ∈ es, F.mate e.1 = e.2) ∧
      (endpoints (es.map orientToCells)).Perm (boardCells H W) ∧
      cutWeight (prefixLoads H W cuts) ≤ nStraight (es.map orientToCells) ∧
      (nStraight (es.map orientToCells) = cutWeight (prefixLoads H W cuts) →
        cuts.map (fun d => crossings d (es.map orientToCells)) =
          (prefixLoads H W cuts).map (· % 2)) := by
  obtain ⟨es,hc,hf⟩ := actual_edges F
  refine ⟨es,hf,hc,?_⟩
  obtain ⟨hL,hEq⟩ := bound_and_saturation _ _ (align_cuts hc cuts)
  have hB := total_crossings_budget hn (es:=es.map orientToCells) (by
    intro v hv
    obtain ⟨e,he,hr⟩ := List.mem_map.mp hv
    rw [← hr]
    have h := F.edge e.1
    rw [hf e he] at h
    exact h)
  unfold totalCrossings at hB
  constructor
  · exact Nat.le_trans hL hB
  · intro hSat
    apply hEq.mp
    omega

#print axioms actual_cut_parity
#print axioms actual_straight_lower_and_saturation

end DimerCuts

