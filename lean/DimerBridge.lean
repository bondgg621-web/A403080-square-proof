import DimerCore

namespace DimerBridge

open DimerCore

def onBoard (H W : Int) (v : Cell) : Prop :=
  0 ≤ v.1 ∧ v.1 < H ∧ 0 ≤ v.2 ∧ v.2 < W

def low (d : Int) : Int := if 0 ≤ d then 0 else -d

def high (H W d : Int) : Int := if H ≤ W-d then H else W-d

theorem board_segment (H W d r : Int) :
    onBoard H W (placed d r) ↔ low d ≤ r ∧ r < high H W d := by
  unfold onBoard placed low high
  split <;> split <;> omega

theorem left_ramp_length (n m d : Int) (hm : n ≤ m) (hd' : d < 0) :
    high (2*n) (2*m) d - low d = 2*n+d := by
  unfold low high
  split <;> split <;> omega

theorem plateau_length (n m d : Int)
    (hd : 0 ≤ d) (hd' : d ≤ 2*(m-n)) :
    high (2*n) (2*m) d - low d = 2*n := by
  simp only [low,if_pos hd]
  unfold high
  split <;> omega

theorem right_ramp_length (n m d : Int) (hm : n ≤ m)
    (hd : 2*(m-n) < d) :
    high (2*n) (2*m) d - low d = 2*m-d := by
  unfold low high
  split <;> split <;> omega

theorem level_placed (d r : Int) : level (placed d r) = d := by
  unfold level placed
  omega

theorem level_position (x : Cell) : placed (level x) x.1 = x := by
  rcases x with ⟨r,c⟩
  simp only [level,placed]
  congr 1
  omega

theorem same_diagonal_neighbors (d r s : Int) :
    Diagonal (placed d r) (placed d s) ↔ r+1=s ∨ s+1=r := by
  simp only [Diagonal,placed]
  omega

theorem straight_symmetric {a b : Cell} (h : Straight a b) : Straight b a := by
  unfold Straight at *
  omega

theorem straight_not_diagonal {a b : Cell} (h : Straight a b) : ¬ Diagonal a b := by
  intro hd
  have hs := straight_level h
  have he := diagonal_level hd
  omega

abbrev Board (H W : Int) := {v : Cell // onBoard H W v}

structure BoardMatching (H W : Int) where
  mate : Board H W → Board H W
  inv : ∀ v, mate (mate v) = v
  edge : ∀ v, Straight v.val (mate v).val ∨ Diagonal v.val (mate v).val

def RunsInterval {H W : Int} (F : BoardMatching H W) (d start : Int) (len : Nat) : Prop :=
  ∀ v : Board H W, level v.val = d →
    start ≤ v.val.1 → v.val.1 < start + (len : Int) →
    Diagonal v.val (F.mate v).val ∧
    start ≤ (F.mate v).val.1 ∧ (F.mate v).val.1 < start + (len : Int)

def IntervalOnBoard (H W d start : Int) (len : Nat) : Prop :=
  ∀ i : Nat, i < len → onBoard H W (placed d (start + (i : Int)))

def intervalMap {H W : Int} (F : BoardMatching H W) {d start : Int} {len : Nat}
    (existsOnBoard : IntervalOnBoard H W d start len) (i : Nat) : Nat :=
  if hi : i < len then
    ((F.mate ⟨placed d (start + (i : Int)),existsOnBoard i hi⟩).val.1 - start).toNat
  else i

theorem intervalMap_matching {H W d start : Int} {len : Nat}
    (F : BoardMatching H W) (hOn : IntervalOnBoard H W d start len)
    (hRun : RunsInterval F d start len) : PathMate len (intervalMap F hOn) := by
  intro i hi
  let v : Board H W := ⟨placed d (start + (i : Int)), hOn i hi⟩
  have hvStart : start ≤ v.val.1 := by dsimp [v,placed]; omega
  have hvEnd : v.val.1 < start + (len : Int) := by dsimp [v,placed]; omega
  obtain ⟨hDiag,hStart,hEnd⟩ := hRun v (level_placed ..) hvStart hvEnd
  let w := F.mate v
  let j := (w.val.1 - start).toNat
  have hJ : j < len := by dsimp [j,w]; omega
  have hJi : start + (j : Int) = w.val.1 := by dsimp [j,w]; omega
  have hD : level w.val = d := by
    have hh := diagonal_level hDiag
    rw [show level v.val = d from level_placed ..] at hh
    exact hh.symm
  have hW : (⟨placed d (start + (j : Int)), hOn j hJ⟩ : Board H W) = w := by
    apply Subtype.ext
    change placed d (start + (j : Int)) = w.val
    rw [hJi, ← hD, level_position]
  have he : intervalMap F hOn i = j := by simp only [intervalMap,dif_pos hi]; rfl
  have hInv : intervalMap F hOn j = i := by
    rw [intervalMap,dif_pos hJ,hW,show F.mate w = v from F.inv v]
    dsimp [v,placed]
    omega
  rw [he]
  refine ⟨hJ,?_,hInv⟩
  rw [show v.val = placed d (start + (i : Int)) from rfl,
      show (F.mate v).val = placed d (start + (j : Int)) by
        exact (congrArg Subtype.val hW).symm, same_diagonal_neighbors] at hDiag
  unfold Adjacent
  omega

theorem remaining_run_even {H W d start : Int} {len : Nat}
    (F : BoardMatching H W) (hOn : IntervalOnBoard H W d start len)
    (hRun : RunsInterval F d start len) : len%2=0 :=
  path_has_even_length (intervalMap_matching F hOn hRun)

theorem remaining_run_unique {H W d start : Int} {len : Nat}
    (F G : BoardMatching H W) (hOn : IntervalOnBoard H W d start len)
    (hF : RunsInterval F d start len) (hG : RunsInterval G d start len)
    (i : Nat) (hi : i < len) :
    F.mate ⟨placed d (start + (i : Int)),hOn i hi⟩ =
      G.mate ⟨placed d (start + (i : Int)),hOn i hi⟩ := by
  have he := path_mate_unique (intervalMap_matching F hOn hF)
    (intervalMap_matching G hOn hG) i hi
  let v : Board H W := ⟨placed d (start + (i : Int)),hOn i hi⟩
  have hl : level v.val = d := level_placed ..
  have hL : start ≤ v.val.1 := by dsimp [v,placed]; omega
  have hR : v.val.1 < start + (len : Int) := by dsimp [v,placed]; omega
  obtain ⟨hf,hsf,_⟩ := hF v hl hL hR
  obtain ⟨hg,hsg,_⟩ := hG v hl hL hR
  simp only [intervalMap,dif_pos hi] at he
  have hRow : (F.mate v).val.1 = (G.mate v).val.1 := by
    change (((F.mate v).val.1-start).toNat) = (((G.mate v).val.1-start).toNat) at he
    omega
  apply Subtype.ext
  change (F.mate v).val = (G.mate v).val
  have hLev : level (F.mate v).val = level (G.mate v).val :=
    (diagonal_level hf).symm.trans (diagonal_level hg)
  rw [← level_position (F.mate v).val, ← level_position (G.mate v).val, hLev,hRow]

#print axioms board_segment
#print axioms left_ramp_length
#print axioms plateau_length
#print axioms right_ramp_length
#print axioms remaining_run_even
#print axioms remaining_run_unique


noncomputable def skeleton {H W : Int} (F : BoardMatching H W) (v : Board H W) :
    Option (Board H W) := by
  classical
  exact if Straight v.val (F.mate v).val then some (F.mate v) else none

theorem same_straight_edges_determine_each_mate {H W : Int}
    (F G : BoardMatching H W) (hEq : skeleton F = skeleton G)
    (v : Board H W) : F.mate v = G.mate v := by
  suffices aux : ∀ n : Nat, ∀ p : Board H W, p.val.1.toNat = n → F.mate p = G.mate p by
    exact aux _ v rfl
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro p hp
    have hs := congrFun hEq p
    unfold skeleton at hs
    by_cases hfS : Straight p.val (F.mate p).val
    · by_cases hgS : Straight p.val (G.mate p).val
      · simpa [hfS,hgS] using hs
      · simp [hfS,hgS] at hs
    · by_cases hgS : Straight p.val (G.mate p).val
      · simp [hfS,hgS] at hs
      · have hf := (F.edge p).resolve_left hfS
        have hg := (G.edge p).resolve_left hgS
        rcases hf with ⟨hf₁,hf₂⟩ | ⟨hf₁,hf₂⟩
        · rcases hg with ⟨hg₁,hg₂⟩ | ⟨hg₁,hg₂⟩
          · apply Subtype.ext
            exact Prod.ext (by omega) (by omega)
          · have nonnegativeP := p.property.1
            have nonnegativeG := (G.mate p).property.1
            have hLess : (G.mate p).val.1.toNat < n := by omega
            have hPrev := ih _ hLess (G.mate p) rfl
            have hFPrev : F.mate (G.mate p) = p := hPrev.trans (G.inv p)
            exact (congrArg F.mate hFPrev).symm.trans (F.inv (G.mate p))
        · have nonnegativeP := p.property.1
          have nonnegativeF := (F.mate p).property.1
          have hLess : (F.mate p).val.1.toNat < n := by omega
          have hPrev := ih _ hLess (F.mate p) rfl
          have hGPrev : G.mate (F.mate p) = p := hPrev.symm.trans (F.inv p)
          exact (G.inv (F.mate p)).symm.trans (congrArg G.mate hGPrev)

theorem skeleton_injective {H W : Int} (F G : BoardMatching H W)
    (h : skeleton F = skeleton G) : F = G := by
  have hm : F.mate = G.mate :=
    funext (same_straight_edges_determine_each_mate F G h)
  cases F
  cases G
  cases hm
  rfl

#print axioms intervalMap_matching
#print axioms skeleton_injective


structure StraightSkeleton (H W : Int) where
  mate : Board H W → Option (Board H W)
  legal : ∀ {v w}, mate v = some w → Straight v.val w.val
  inverse : ∀ {v w}, mate v = some w → mate w = some v

structure DiagonalRun where
  d : Int
  start : Int
  length : Nat
  even : length % 2 = 0

structure RunCover {H W : Int} (S : StraightSkeleton H W) where
  runs : Board H W → DiagonalRun
  inside : ∀ v, S.mate v = none →
    level v.val = (runs v).d ∧ (runs v).start ≤ v.val.1 ∧
    v.val.1 < (runs v).start + ((runs v).length : Int)
  consistent : ∀ v, S.mate v = none → ∀ i : Nat, i < (runs v).length →
    ∃ w : Board H W, w.val = placed (runs v).d ((runs v).start + (i : Int)) ∧
      S.mate w = none ∧ runs w = runs v

noncomputable def completeOpen {H W : Int} (S : StraightSkeleton H W)
    (C : RunCover S) (v : Board H W) (hv : S.mate v = none) : Board H W := by
  let R := C.runs v
  let i := (v.val.1 - R.start).toNat
  have hb : i < R.length := by
    obtain ⟨_,h₁,h₂⟩ := C.inside v hv
    dsimp [R,i]
    omega
  exact Classical.choose (C.consistent v hv (paired i) ((path_even_exists R.length R.even i hb).1))

noncomputable def completeMate {H W : Int} (S : StraightSkeleton H W)
    (C : RunCover S) (v : Board H W) : Board H W := by
  classical
  exact if hv : S.mate v = none then completeOpen S C v hv
    else (S.mate v).get (by cases h : S.mate v <;> simp_all)

theorem completeMate_on_straight {H W : Int} {S : StraightSkeleton H W}
    (C : RunCover S) {v w : Board H W} (h : S.mate v = some w) :
    completeMate S C v = w := by
  simp [completeMate,h]

theorem completeMate_on_run {H W : Int} {S : StraightSkeleton H W}
    (C : RunCover S) {v : Board H W} (h : S.mate v = none) :
    let R := C.runs v
    let i := (v.val.1-R.start).toNat
    (completeMate S C v).val = placed R.d (R.start + (paired i : Int)) ∧
      S.mate (completeMate S C v) = none ∧ C.runs (completeMate S C v) = R := by
  dsimp only
  rw [completeMate, dif_pos h]
  let i := (v.val.1 - (C.runs v).start).toNat
  have hb : i < (C.runs v).length := by
    obtain ⟨_,h₁,h₂⟩ := C.inside v h
    dsimp [i]
    omega
  exact Classical.choose_spec
    (C.consistent v h (paired i)
      ((path_even_exists (C.runs v).length (C.runs v).even i hb).1))

theorem completed_on_run_diagonal {H W : Int} {S : StraightSkeleton H W}
    (C : RunCover S) {v : Board H W} (hv : S.mate v = none) :
    Diagonal v.val (completeMate S C v).val := by
  let R := C.runs v
  let i := (v.val.1-R.start).toNat
  obtain ⟨hD,hL,_⟩ := C.inside v hv
  obtain ⟨hw,_,_⟩ := completeMate_on_run C hv
  have hRow : R.start + (i : Int) = v.val.1 := by dsimp [R,i]; omega
  have vi : v.val = placed R.d (R.start + (i : Int)) := by
    rw [hRow, ← hD,level_position]
  change (completeMate S C v).val = placed R.d (R.start + (paired i : Int)) at hw
  rw [vi,hw,same_diagonal_neighbors]
  by_cases h : i % 2 = 0
  · have hp : paired i = i+1 := by simp [paired,h]
    rw [hp]
    omega
  · have hp : paired i = i-1 := by simp [paired,h]
    rw [hp]
    omega

noncomputable def reconstructed {H W : Int} (S : StraightSkeleton H W)
    (C : RunCover S) : BoardMatching H W where
  mate := completeMate S C
  inv v := by
    cases h : S.mate v with
    | some w =>
      rw [completeMate_on_straight C h, completeMate_on_straight C (S.inverse h)]
    | none =>
      let R := C.runs v
      let i := (v.val.1-R.start).toNat
      let w := completeMate S C v
      obtain ⟨hw,hwOpen,hRun⟩ := completeMate_on_run C h
      have hj : (w.val.1-R.start).toNat = paired i := by
        change ((completeMate S C v).val.1-R.start).toNat = paired i
        rw [hw]
        dsimp [placed,R,i]
        omega
      obtain ⟨hD,hL,hR⟩ := C.inside v h
      have iLen : i < R.length := by dsimp [R,i]; omega
      have ih : paired (paired i) = i := (path_even_exists R.length R.even i iLen).2.2
      have rowV : R.start + (i : Int) = v.val.1 := by dsimp [R,i]; omega
      apply Subtype.ext
      change (completeMate S C w).val = v.val
      have he := (completeMate_on_run C hwOpen).1
      change (completeMate S C w).val = _ at he
      rw [he,hRun]
      change placed R.d (R.start + (paired ((w.val.1-R.start).toNat) : Int)) = v.val
      rw [hj,ih,rowV, ← hD, level_position]
  edge v := by
    cases h : S.mate v with
    | some w =>
      left
      rw [completeMate_on_straight C h]
      exact S.legal h
    | none =>
      right
      exact completed_on_run_diagonal C h

theorem reconstructed_has_skeleton {H W : Int} (S : StraightSkeleton H W)
    (C : RunCover S) : skeleton (reconstructed S C) = S.mate := by
  classical
  funext v
  unfold skeleton
  change (if Straight v.val (completeMate S C v).val then some (completeMate S C v) else none) = S.mate v
  cases h : S.mate v with
  | some w => rw [completeMate_on_straight C h, if_pos (S.legal h)]
  | none =>
    have hd := completed_on_run_diagonal C h
    rw [if_neg (fun hs => straight_not_diagonal hs hd)]

theorem reconstruction_unique {H W : Int} (S : StraightSkeleton H W)
    (C : RunCover S) (F : BoardMatching H W)
    (h : skeleton F = S.mate) : F = reconstructed S C :=
  skeleton_injective F _ (h.trans (reconstructed_has_skeleton S C).symm)

#print axioms completeMate_on_run
#print axioms completed_on_run_diagonal
#print axioms reconstructed
#print axioms reconstructed_has_skeleton
#print axioms reconstruction_unique

end DimerBridge
