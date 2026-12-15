import DimerProduct
import DimerPlateauPatch
import DimerPlateauSquare

namespace DimerCentralBlock
open DimerCore DimerBridge DimerMasks DimerRows DimerGlue DimerProduct
open DimerPlateau DimerPlateauGeometry DimerPlateauPatch DimerPlateauSquare

def centralWords (m n : Nat) := enum (2*n) (2*(m-n))

def patchOfWord {m n : Nat} (hmn : n ≤ m)
    (w : { w // w ∈ centralWords m n }) : Patch (H n) (W m) :=
  let h := (mem_enum ..).mp w.property
  plateauPatch hmn (a := (Classical.choose h)) (Classical.choose_spec h).2

theorem patchOfWord_rows {m n : Nat} (hmn : n ≤ m)
    (w : { w // w ∈ centralWords m n }) :
    (patchOfWord hmn w).data.rows = rawRows w := rfl

theorem patchOfWord_inj {m n : Nat} (hmn : n ≤ m)
    (w v : { w // w ∈ centralWords m n }) (hp : patchOfWord hmn w = patchOfWord hmn v) :
    w = v := by
  apply Subtype.ext
  have hh : rawRows w = rawRows v := congrArg (fun P : Patch (H n) (W m) => P.data.rows) hp
  obtain ⟨a,_,ha⟩ := (mem_enum ..).mp w.property
  obtain ⟨b,_,hb⟩ := (mem_enum ..).mp v.property
  have hW := extract_raw_rows (m := m) (n := n) ha
  have hV := extract_raw_rows (m := m) (n := n) hb
  rw [hh,hV] at hW
  exact hW.symm

def options {m n : Nat} (hmn : n ≤ m) : List (Patch (H n) (W m)) :=
  (centralWords m n).attach.map (patchOfWord hmn)

theorem options_nodup {m n : Nat} (hmn : n ≤ m) : (options hmn).Nodup := by
  have hmap : ((centralWords m n).attach.map Subtype.val).Nodup := by
    change ((centralWords m n).attach.map (fun i => id i.val)).Nodup
    rw [List.attach_map_val,List.map_id]
    exact enum_nodup (2*n) (2*(m-n))
  change ((centralWords m n).attach.map (patchOfWord hmn)).Pairwise (· ≠ ·)
  rw [List.pairwise_map]
  apply (List.pairwise_map.mp hmap).imp
  intro w v h he
  exact h (congrArg Subtype.val (patchOfWord_inj hmn w v he))

def centralCut (m n : Nat) (d : Int) : Bool := decide (-1 ≤ d ∧ d ≤ last m n)

theorem centralCut_true (m n : Nat) (d : Int) :
    centralCut m n d = true ↔ -1 ≤ d ∧ d ≤ last m n := by simp [centralCut]

theorem options_exact {m n : Nat} (hmn : n ≤ m)
    (p : Patch (H n) (W m)) (hp : p ∈ options hmn) (d : Int) :
    p.data.rows d ≠ none ↔ centralCut m n d = true := by
  obtain ⟨w,_,rfl⟩ := List.mem_map.mp hp
  obtain ⟨a,_,hv⟩ := (mem_enum ..).mp w.property
  rw [patchOfWord_rows,centralCut_true]
  exact rows_support hmn hv d

theorem options_complete {m n : Nat} (hmn : n ≤ m)
    (p : Patch (H n) (W m)) (hp : ∀ d, p.data.rows d ≠ none ↔ centralCut m n d = true) :
    p ∈ options hmn := by
  have hs (d : Int) : p.data.rows d ≠ none ↔ -1 ≤ d ∧ d ≤ last m n :=
    (hp d).trans (centralCut_true ..)
  let w := extractWord m n p.data.rows
  have hw : w ∈ centralWords m n := extract_valid hmn p hs
  let z : { w // w ∈ centralWords m n } := ⟨w,hw⟩
  apply List.mem_map.mpr
  refine ⟨z,List.mem_attach _ _,patch_same _ _ ?_⟩
  exact rows_extract_patch hmn p hs

def centralBlock {m n : Nat} (hmn : n ≤ m) : Block (H n) (W m) :=
  ⟨centralCut m n,options hmn,options_nodup hmn,options_exact hmn,options_complete hmn⟩

theorem centralBlock_square_count (n : Nat) :
    (centralBlock (Nat.le_refl n)).options.length = n*(n+1) := by
  simpa [centralBlock, options, centralWords] using square_plateau_count n

#print axioms centralBlock_square_count
end DimerCentralBlock
