import DimerPlateauGeometry
import DimerGlue

namespace DimerPlateauPatch
open DimerPlateau DimerPlateauGeometry DimerCore DimerBridge
open DimerSystem DimerMasks DimerRows DimerGlue

def rawRows (w : Word) (d : Int) : Option (Int × Int) :=
  if -1 ≤ d then (rawCut w (d+1).toNat).map (fun e => (e.1.1,e.2.1)) else none

theorem last_eq {m n : Nat} (hmn : n ≤ m) :
    last m n = (2*(m-n) : Nat) := by unfold last H W; omega

theorem rows_support {m n a : Nat} {w : Word} (hmn : n ≤ m)
    (hv : validFrom (2*n) (2*(m-n)) a w) (d : Int) :
    rawRows w d ≠ none ↔ -1 ≤ d ∧ d ≤ last m n := by
  have hlen := validFrom_length _ _ _ hv
  have hpos : 0 < w.length := by omega
  have hlast := last_eq hmn
  by_cases hd : -1 ≤ d
  · rw [rawRows, if_pos hd, show ((rawCut w (d+1).toNat).map (fun e => (e.1.1,e.2.1)) ≠ none) ↔ rawCut w (d+1).toNat ≠ none by cases rawCut w (d+1).toNat <;> simp, raw_cut_present hpos]
    omega
  · simp [rawRows,hd]

theorem raw_row_witness {w : Word} {d r s : Int} (hr : rawRows w d = some (r,s)) :
    -1 ≤ d ∧ ∃ v u, rawCut w (d+1).toNat = some (v,u) ∧ v.1 = r ∧ u.1 = s := by
  unfold rawRows at hr
  split at hr
  · rename_i hd
    refine ⟨hd,?_⟩
    cases hc : rawCut w (d+1).toNat with
    | none => simp [hc] at hr
    | some e =>
      obtain ⟨v,u⟩ := e
      simp [hc] at hr
      exact ⟨v,u,rfl,hr⟩
  · simp at hr

def rowData {m n a : Nat} {w : Word} (hmn : n ≤ m)
    (hv : validFrom (2*n) (2*(m-n)) a w) : RowAssignment (H n) (W m) where
  rows := rawRows w
  allowed := by
    intro d r s hr
    obtain ⟨hd,v,u,hc,heV,heU⟩ := raw_row_witness hr
    obtain ⟨hvB,huB,hvD,huD,hS⟩ := raw_cut_legal hmn hv hc
    have hd' : ((d+1).toNat : Int) = d+1 := by omega
    have hvEq : placed d r = v := by
      have hf : level v = d := by omega
      rw [← heV,← hf,level_position]
    have huEq : placed (d+1) s = u := by
      have hf : level u = d+1 := by omega
      rw [← heU,← hf,level_position]
    rw [← hvEq] at hvB hS
    rw [← huEq] at huB hS
    exact ⟨(board_segment ..).mp hvB,(board_segment ..).mp huB,(next_diagonal_neighbors ..).mp hS⟩
  disjoint := by
    intro d ar br cr hprev hnext
    obtain ⟨hd,v,u,hc,_,heU⟩ := raw_row_witness hprev
    obtain ⟨_,x,y,hn,heX,_⟩ := raw_row_witness hnext
    have hcd : ((d-1+1).toNat : Nat) = d.toNat := by omega
    rw [hcd] at hc
    have hnd : (d+1).toNat = d.toNat+1 := by omega
    rw [hnd] at hn
    apply raw_cut_join_distinct hv hc hn
    obtain ⟨_,_,_,huD,_⟩ := raw_cut_legal hmn hv hc
    obtain ⟨_,_,hxD,_,_⟩ := raw_cut_legal hmn hv hn
    have hh : level u = level x := by omega
    rw [← level_position u,← level_position x]
    rw [hh,heU,heX]

theorem low_mid {m n : Nat} {d : Int} (hd : 0 ≤ d) (hu : d ≤ last m n) :
    low d = 0 ∧ high (H n) (W m) d = H n := by
  have h : H n ≤ W m-d := by unfold last at hu; omega
  simp [low,high,hd,h]

theorem rows_read_in {w : Word} {i : Nat} {p : Nat × Nat} (hp : w[i]? = some p) :
    ((rawRows w ((i : Int)-1)).map Prod.snd) = some (p.1 : Int) := by
  rw [rawRows,if_pos (by omega),show (((i : Int)-1)+1).toNat=i by omega,Option.map_map]
  exact cut_reads_in hp

theorem rows_read_out {w : Word} {i : Nat} {p : Nat × Nat} (hp : w[i]? = some p) :
    ((rawRows w (i : Int)).map Prod.fst) = some (p.2 : Int) := by
  rw [rawRows,if_pos (by omega),show ((i : Int)+1).toNat=i+1 by omega,Option.map_map]
  exact cut_reads_out hp

theorem pair_good_iff (n a b : Nat) :
    good 0 (H n) (orderMarks (some (a : Int)) (some (b : Int))) ↔ allowed (2*n) a b := by
  unfold orderMarks allowed H
  by_cases h : a ≤ b
  · rw [Nat.min_eq_left h,Nat.max_eq_right h]
    simp only [if_pos (show (a : Int) ≤ b by omega)]
    simp only [good]
    omega
  · rw [Nat.min_eq_right (by omega),Nat.max_eq_left (by omega)]
    simp only [if_neg (show ¬ (a : Int) ≤ b by omega)]
    simp only [good]
    omega

theorem left_bounds {m n : Nat} (hmn : n ≤ m) :
    low (-1) = 1 ∧ high (H n) (W m) (-1) = H n := by
  have h : H n ≤ W m - (-1) := by unfold H W; omega
  simp [low,high,h] <;> omega

theorem right_bounds {m n : Nat} (hmn : n ≤ m) :
    low (last m n+1) = 0 ∧ high (H n) (W m) (last m n+1) = H n-1 := by
  have hLast := last_eq hmn
  have h1 : 0 ≤ last m n+1 := by omega
  have h2 : ¬ H n ≤ W m-(last m n+1) := by unfold last; omega
  simp [low,high,h1,h2,right_width_after_last] <;> omega

theorem left_read {w : Word} {p : Nat × Nat} (hp : w[0]? = some p) :
    rawRows w (-1) = some ((shortIdx p.1 : Int)+1,(p.1 : Int)) := by
  simp [rawRows, rawCut,hp,placed]

theorem right_read {w : Word} {i : Nat} {p : Nat × Nat}
    (hp : w[i]? = some p) (hLast : i+1 = w.length) :
    rawRows w (i : Int) = some ((p.2 : Int),(shortIdx p.2 : Int)) := by
  have hn : w[i+1]? = none := List.getElem?_eq_none (by omega)
  simp [rawRows, rawCut,hp,hn,placed,show ((i : Int)+1).toNat=i+1 by omega]

theorem plateau_good {m n a : Nat} {w : Word} (hmn : n ≤ m)
    (hv : validFrom (2*n) (2*(m-n)) a w) (d : Int)
    (ht : touches (rawRows w) d) :
    good (low d) (high (H n) (W m) d) (marksOf (rawRows w) d) := by
  obtain ⟨hlen,_,hPair,_⟩ := (indexed_valid ..).2 hv
  have hL := last_eq hmn
  have hHd : -1 ≤ d ∧ d ≤ last m n+1 := by
    rcases ht with hp | hn
    · obtain ⟨h1,h2⟩ := (rows_support hmn hv _).mp hp; omega
    · obtain ⟨h1,h2⟩ := (rows_support hmn hv _).mp hn; omega
  by_cases hd0 : d < 0
  · have hd : d = -1 := by omega
    subst d
    have hp : 0 < w.length := by omega
    have hget := List.getElem?_eq_getElem hp
    have ha := (hPair _ (List.mem_of_getElem? hget)).1
    obtain ⟨hlo,hhi⟩ := left_bounds hmn
    have hneg : rawRows w (-1-1) = none := by simp [rawRows]
    rw [hlo,hhi,marksOf, hneg, left_read hget]
    have hshort := shortIdx_bounds ha
    change good 1 (H n) (Marks.one ((shortIdx (w[0]).1 : Int)+1))
    unfold good H
    omega
  · by_cases hdL : d ≤ last m n
    · have hi' : d.toNat < w.length := by omega
      have hi : (d.toNat : Int) = d := by omega
      have hget := List.getElem?_eq_getElem hi'
      obtain ⟨hl,hh⟩ := low_mid (show 0 ≤ d by omega) hdL
      have hI := rows_read_in hget
      have hO := rows_read_out hget
      rw [hi] at hI hO
      rw [hl,hh,marksOf,hI,hO]
      exact (pair_good_iff ..).mpr (hPair _ (List.mem_of_getElem? hget))
    · have hd : d = last m n+1 := by omega
      subst d
      let i := (last m n).toNat
      have hi : (i : Int) = last m n := by dsimp [i]; omega
      have hi' : i < w.length := by omega
      have hget := List.getElem?_eq_getElem hi'
      have hB := (hPair _ (List.mem_of_getElem? hget)).2.1
      have hs := shortIdx_bounds hB
      have hn : rawRows w (last m n+1) = none := by
        apply Classical.byContradiction
        intro hp
        have hh := (rows_support hmn hv _).mp hp
        omega
      have hread := right_read hget (by omega)
      rw [hi] at hread
      obtain ⟨hl,hh⟩ := right_bounds hmn
      rw [hl,hh,marksOf,hn, show last m n+1-1=last m n by omega,hread]
      change good 0 (H n-1) (Marks.one (shortIdx (w[i]).2 : Int))
      unfold good H
      omega

def plateauPatch {m n a : Nat} {w : Word} (hmn : n ≤ m)
    (hv : validFrom (2*n) (2*(m-n)) a w) : Patch (H n) (W m) :=
  ⟨rowData hmn hv, plateau_good hmn hv⟩

#print axioms plateauPatch

def extractWord (m n : Nat) (R : Int → Option (Int × Int)) : Word :=
  (List.range (2*(m-n)+1)).map fun (i : Nat) =>
    (((R ((i : Int)-1)).getD (0,0)).2.toNat, ((R (i : Int)).getD (0,0)).1.toNat)

theorem extract_length (m n : Nat) (R : Int → Option (Int × Int)) :
    (extractWord m n R).length = 2*(m-n)+1 := by simp [extractWord]

theorem extract_read {m n i : Nat} {R : Int → Option (Int × Int)}
    (hi : i < 2*(m-n)+1) {g a b t : Int}
    (hl : R ((i : Int)-1) = some (g,a)) (hr : R (i : Int) = some (b,t)) :
    (extractWord m n R)[i]? = some (a.toNat,b.toNat) := by
  rw [List.getElem?_eq_getElem (by simpa [extract_length] using hi)]
  simp [extractWord, hl, hr]

theorem getRows {R : Int → Option (Int × Int)} {d : Int} (hh : R d ≠ none) :
    ∃ a b, R d = some (a,b) := by
  cases h : R d with
  | none => contradiction
  | some p => exact ⟨p.1,p.2,rfl⟩

theorem extract_valid {m n : Nat} (hmn : n ≤ m) (P : Patch (H n) (W m))
    (supp : ∀ d, P.data.rows d ≠ none ↔ -1 ≤ d ∧ d ≤ last m n) :
    extractWord m n P.data.rows ∈ enum (2*n) (2*(m-n)) := by
  let R := P.data.rows
  let w := extractWord m n R
  have hL := last_eq hmn
  have hlen : w.length = 2*(m-n)+1 := extract_length .. 
  have hlocal : ∀ i : Nat, i < w.length → ∃ g a b t : Int,
      R ((i : Int)-1) = some (g,a) ∧ R (i : Int) = some (b,t) ∧
      0 ≤ a ∧ 0 ≤ b ∧ allowed (2*n) a.toNat b.toNat ∧
      w[i]? = some (a.toNat,b.toNat) := by
    intro i hi
    obtain ⟨g,a,hprev⟩ := getRows ((supp ((i : Int)-1)).mpr (by omega))
    obtain ⟨b,t,hnext⟩ := getRows ((supp (i : Int)).mpr (by omega))
    change R ((i : Int)-1) = some (g,a) at hprev
    change R (i : Int) = some (b,t) at hnext
    have ht : touches R (i : Int) := Or.inr (by simp [hnext])
    have hg := P.goodOn _ ht
    change good (low (i : Int)) (high (H n) (W m) (i : Int)) (marksOf R _) at hg
    obtain ⟨hl,hh⟩ := low_mid (show 0 ≤ (i : Int) by omega) (show (i : Int) ≤ last m n by omega)
    have hPrevBounds := (P.data.allowed hprev).2.1
    have hNextBounds := (P.data.allowed hnext).1
    rw [show (i : Int)-1+1=(i : Int) by omega,hl] at hPrevBounds
    rw [hl] at hNextBounds
    have hA : (a.toNat : Int) = a := by omega
    have hB : (b.toNat : Int) = b := by omega
    rw [hl,hh,marksOf,hprev,hnext] at hg
    have ha := (pair_good_iff n a.toNat b.toNat).mp (by simpa only [hA,hB] using hg)
    exact ⟨g,a,b,t,hprev,hnext,hPrevBounds.1,hNextBounds.1,ha,
      extract_read (by omega) hprev hnext⟩
  obtain ⟨g,a,b,t,hprev,hnext,ha0,hb0,hab,hget⟩ := hlocal 0 (by omega)
  apply (mem_enum ..).mpr
  refine ⟨a.toNat,hab.1,(indexed_valid ..).mp ?_⟩
  refine ⟨hlen,?_,?_,?_⟩
  · change w.head?.map Prod.fst = some a.toNat
    rw [List.head?_eq_getElem?,hget]
    rfl
  · intro p hp
    obtain ⟨i,hi,hv⟩ := List.mem_iff_getElem.mp hp
    obtain ⟨_,a',b',_,_,_,_,_,hab',hget'⟩ := hlocal i hi
    have he : p = (a'.toNat,b'.toNat) := Option.some.inj (by rw [List.getElem?_eq_getElem hi,hv] at hget'; exact hget')
    simpa [he] using hab'
  · intro i p q hp hq
    obtain ⟨hi,_⟩ := List.getElem?_eq_some_iff.mp hp
    obtain ⟨hj,_⟩ := List.getElem?_eq_some_iff.mp hq
    obtain ⟨_,a',b',t',_,hbT,_,hb'0,_,hget'⟩ := hlocal i hi
    obtain ⟨g'',a'',b'',_,haT,_,ha''0,_,hab'',hget''⟩ := hlocal (i+1) hj
    have ep := Option.some.inj (hp.symm.trans hget')
    have eq := Option.some.inj (hq.symm.trans hget'')
    rw [show ((i+1 : Nat) : Int)-1=(i : Int) by omega,hbT] at haT
    have he := Option.some.inj haT
    have hta := congrArg Prod.snd he
    have htt := (P.data.allowed hbT).2.2
    rw [ep,eq]
    exact ⟨hab''.1,by change a''.toNat = b'.toNat ∨ a''.toNat+1=b'.toNat; omega⟩

#print axioms extract_valid

theorem mapSome {α β : Type} {p : Option α} {f : α → β} {b : β}
    (h : p.map f = some b) : ∃ a, p = some a ∧ f a = b := by
  cases p with
  | none => simp at h
  | some a => exact ⟨a,rfl,Option.some.inj h⟩

theorem rows_extract_patch {m n : Nat} (hmn : n ≤ m) (P : Patch (H n) (W m))
    (supp : ∀ d, P.data.rows d ≠ none ↔ -1 ≤ d ∧ d ≤ last m n) :
    rawRows (extractWord m n P.data.rows) = P.data.rows := by
  let R := P.data.rows
  let w := extractWord m n R
  have hL := last_eq hmn
  have hlen : w.length = 2*(m-n)+1 := extract_length ..
  obtain ⟨a,_,hv⟩ := (mem_enum ..).mp (extract_valid hmn P supp)
  change validFrom _ _ _ w at hv
  have hpair : ∀ i : Nat, i < w.length → ∃ g u v t : Int,
      R ((i : Int)-1) = some (g,u) ∧ R (i : Int) = some (v,t) ∧
      w[i]? = some (u.toNat,v.toNat) ∧ (u.toNat : Int) = u ∧ (v.toNat : Int) = v := by
    intro i hi
    obtain ⟨g,u,hprev⟩ := getRows ((supp ((i : Int)-1)).mpr (by omega))
    obtain ⟨v,t,hnext⟩ := getRows ((supp (i : Int)).mpr (by omega))
    have hu := (P.data.allowed hprev).2.1.1
    have hV := (P.data.allowed hnext).1.1
    have hlo : low (i : Int) = 0 := by simp [low]
    rw [show (i : Int)-1+1=(i : Int) by omega,hlo] at hu
    rw [hlo] at hV
    exact ⟨g,u,v,t,hprev,hnext,extract_read (by omega) hprev hnext,by omega,by omega⟩
  funext d
  change rawRows w d = R d
  by_cases hd : -1 ≤ d ∧ d ≤ last m n
  · by_cases hdl : d = -1
    · subst d
      obtain ⟨g,u,v,t,hprev,_,hget,hU,_⟩ := hpair 0 (by omega)
      change R (-1) = some (g,u) at hprev
      rw [left_read hget,hU,hprev]
      have hh := (P.data.allowed hprev)
      have hgood := P.goodOn (-1) (Or.inr (by change R (-1) ≠ none; rw [hprev]; simp))
      have hno : R (-1-1) = none := by
        apply Classical.byContradiction; intro hh
        have := (supp _).mp hh; omega
      obtain ⟨hl,hi⟩ := left_bounds hmn
      change good (low (-1)) (high (H n) (W m) (-1)) (marksOf R (-1)) at hgood
      rw [hl,hi,marksOf,hno,hprev] at hgood
      change good 1 (H n) (.one g) at hgood
      have hshort := shortIdx_bounds ((indexed_valid ..).mpr hv |>.2.2.1 _ (List.mem_of_getElem? hget)).1
      unfold good at hgood
      have hlegal := hh.2.2
      congr 2
      omega
    · let i := d.toNat
      have hiD : (i : Int) = d := by omega
      have hi : i < w.length := by omega
      obtain ⟨_,u,v,t,_,hvT,hget,_,hV⟩ := hpair i hi
      rw [hiD] at hvT
      by_cases hdR : d = last m n
      · have hlast : i+1 = w.length := by omega
        have hread := right_read hget hlast
        rw [hiD,hV] at hread
        rw [hread,hvT]
        have hgood := P.goodOn (d+1) (Or.inl (by change R (d+1-1) ≠ none; rw [show d+1-1=d by omega,hvT]; simp))
        change good (low (d+1)) (high (H n) (W m) (d+1)) (marksOf R (d+1)) at hgood
        have hno : R (d+1) = none := by
          apply Classical.byContradiction; intro hh
          have := (supp _).mp hh; omega
        have hprev : R (d+1-1) = some (v,t) := by simpa only [show d+1-1=d by omega] using hvT
        obtain ⟨hl,hh⟩ := right_bounds hmn
        rw [marksOf,hprev,hno,hdR,hl,hh] at hgood
        change good 0 (H n-1) (.one t) at hgood
        have hs := shortIdx_bounds ((indexed_valid ..).mpr hv |>.2.2.1 _ (List.mem_of_getElem? hget)).2.1
        have hlegal := (P.data.allowed hvT).2.2
        unfold good at hgood
        congr 2
        omega
      · obtain ⟨g',u',v',t',huT,_,hget',hU',_⟩ := hpair (i+1) (by omega)
        rw [show ((i+1 : Nat) : Int)-1=d by omega,hvT] at huT
        have htU : t=u' := congrArg Prod.snd (Option.some.inj huT)
        have hin := rows_read_in hget'
        rw [show (((i+1 : Nat) : Int)-1)=d by omega,hU',← htU] at hin
        have hout := rows_read_out hget
        rw [hiD,hV] at hout
        obtain ⟨p,hrp,hF⟩ := mapSome hout
        rw [hrp] at hin
        have hS := Option.some.inj hin
        rw [hrp,hvT]
        exact congrArg some (Prod.ext hF hS)
  · have h1 : R d = none := by
      apply Classical.byContradiction; intro hh
      exact hd ((supp _).mp hh)
    have h2 : rawRows w d = none := by
      apply Classical.byContradiction; intro hh
      exact hd ((rows_support hmn hv _).mp hh)
    exact h2.trans h1.symm

#print axioms rows_extract_patch

theorem extract_raw_rows {m n a : Nat} {w : Word}
    (hv : validFrom (2*n) (2*(m-n)) a w) :
    extractWord m n (rawRows w) = w := by
  have hlen := validFrom_length _ _ _ hv
  apply List.ext_getElem (by rw [extract_length,hlen])
  intro i hm hi
  have hp := List.getElem?_eq_getElem hi
  have hin := rows_read_in hp
  have hout := rows_read_out hp
  obtain ⟨u,hu,hu'⟩ := mapSome hin
  obtain ⟨v,hv',hv''⟩ := mapSome hout
  obtain ⟨ur,us⟩ := u
  obtain ⟨vr,vs⟩ := v
  change us = (w[i].1 : Int) at hu'
  change vr = (w[i].2 : Int) at hv''
  have he := extract_read (m := m) (n := n) (by omega) hu hv'
  rw [List.getElem?_eq_getElem hm,hu',hv''] at he
  exact (Option.some.inj he).trans (by simp)

#print axioms extract_raw_rows

def restrictRows {H W : Int} (R : RowAssignment H W) (l u : Int) : RowAssignment H W where
  rows := fun d => if l ≤ d ∧ d ≤ u then R.rows d else none
  allowed := by
    intro d r s h
    split at h
    · exact R.allowed h
    · simp at h
  disjoint := by
    intro d a b c h1 h2
    split at h1
    · split at h2
      · exact R.disjoint h1 h2
      · simp at h2
    · simp at h1

def restrictPatch {H W : Int} (R : RowAssignment H W) (l u : Int)
    (goodAll : ∀ d, good (low d) (high H W d) (marksOf R.rows d))
    (leftZero : R.rows (l-1)=none) (rightZero : R.rows (u+1)=none) :
    Patch H W where
  data := restrictRows R l u
  goodOn := by
    intro d ht
    have hS : l ≤ d ∧ d ≤ u+1 := by
      rcases ht with h | h
      · change (if l ≤ d-1 ∧ d-1 ≤ u then R.rows (d-1) else none) ≠ none at h
        split at h
        · omega
        · contradiction
      · change (if l ≤ d ∧ d ≤ u then R.rows d else none) ≠ none at h
        split at h
        · omega
        · contradiction
    have hp : (restrictRows R l u).rows (d-1) = R.rows (d-1) := by
      by_cases hh : l ≤ d-1 ∧ d-1 ≤ u
      · simp [restrictRows,hh]
      · have he : d-1=l-1 := by omega
        simp [restrictRows, hh, he, leftZero]
    have hn : (restrictRows R l u).rows d = R.rows d := by
      by_cases hh : l ≤ d ∧ d ≤ u
      · simp [restrictRows,hh]
      · have he : d=u+1 := by omega
        simp [restrictRows,hh,he,rightZero]
    change good _ _ (marksOf (restrictRows R l u).rows d)
    rw [marksOf,hp,hn]
    exact goodAll d

theorem restrict_support {H W : Int} (R : RowAssignment H W) {l u : Int}
    (h : ∀ d, l ≤ d ∧ d ≤ u → R.rows d ≠ none) :
    ∀ d, (restrictRows R l u).rows d ≠ none ↔ l ≤ d ∧ d ≤ u := by
  intro d
  by_cases hd : l ≤ d ∧ d ≤ u
  · simp [restrictRows, hd, h d hd]
  · simp [restrictRows, hd]

#print axioms restrictPatch
end DimerPlateauPatch
