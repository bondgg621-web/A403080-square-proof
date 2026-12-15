import DimerEnumeration
import DimerBlocks
import DimerCost

namespace DimerAssemblyModel
open DimerCore DimerBridge DimerMasks DimerRows DimerProduct DimerEnumeration
open DimerProfile DimerBlocks DimerGeometry DimerSaturation DimerCuts

abbrev Height (n : Nat) : Int := ((2*n : Nat) : Int)
abbrev Width (m : Nat) : Int := ((2*m : Nat) : Int)

def keyCut (m n : Nat) (k : BlockKey) (d : Int) : Prop :=
  coord n (start m n k) ≤ d ∧ d < coord n (stop m n k)

structure Factory (m n : Nat) where
  block : ∀ k, Valid n k → Block (Height n) (Width m)
  cut_eq : ∀ k hk d, (block k hk).cut d = true ↔ keyCut m n k d

def blockList {m n : Nat} (F : Factory m n) :
    List (Block (Height n) (Width m)) :=
  (keys n).attach.map (fun k => F.block k.val ((mem_keys n _).mp k.property))

theorem covers_key {m n : Nat} (F : Factory m n) (d : Int) :
    covers (blockList F) d ↔ ∃ k, Valid n k ∧ keyCut m n k d := by
  constructor
  · rintro ⟨b,hb,hc⟩
    obtain ⟨k,_,rfl⟩ := List.mem_map.mp hb
    exact ⟨k.val,(mem_keys n _).mp k.property,(F.cut_eq ..).mp hc⟩
  · rintro ⟨k,hk,hc⟩
    let p : {a // a∈keys n} := ⟨k,(mem_keys n k).mpr hk⟩
    exact ⟨F.block k hk,List.mem_map.mpr ⟨p,by simp,rfl⟩,(F.cut_eq ..).mpr hc⟩

theorem covers_index {m n : Nat} (F : Factory m n) (i : Nat) :
    covers (blockList F) (coord n i) ↔ Active m n i := by
  rw [covers_key,active_iff]
  unfold keyCut
  simp only [← cut_coord]

theorem coord_if_bounded {n : Nat} {d : Int} (h : (1:Int)-2*(n:Int) ≤ d) :
    coord n (d-(1-2*(n:Int))).toNat = d := by
  unfold coord
  omega

theorem key_touch_chain {m n : Nat} (F : Factory m n) {k : BlockKey}
    (hk : Valid n k) {d : Int} (h : activeTouch (F.block k hk) d) :
    coord n (start m n k) ≤ d ∧ d ≤ coord n (stop m n k) := by
  unfold activeTouch at h
  rcases h with h | h
  · obtain ⟨hx,hy⟩ := (F.cut_eq ..).mp h
    omega
  · obtain ⟨hx,hy⟩ := (F.cut_eq ..).mp h
    omega

theorem blockList_separated {m n : Nat} (F : Factory m n) (hm : n ≤ m) :
    (blockList F).Pairwise disjointBlocks := by
  unfold blockList
  apply List.pairwise_map.mpr
  apply List.pairwise_iff_getElem.mpr
  intro i j hi hj hij d h₁ h₂
  have hi₀ : i < (keys n).length := by simpa using hi
  have hj₀ : j < (keys n).length := by simpa using hj
  have hN := (List.pairwise_iff_getElem.mp (keys_nodup n)) i j
    (by simpa using hi) (by simpa using hj) hij
  simp only [List.getElem_attach] at h₁ h₂
  have hI := key_touch_chain F _ h₁
  have hJ := key_touch_chain F _ h₂
  have hb : (1:Int)-2*(n:Int) ≤ d := by
    have h : (1:Int)-2*(n:Int) ≤ coord n (start m n (keys n)[i]) := by
      unfold coord
      omega
    omega
  let k := (d-(1-2*(n:Int))).toNat
  have hk : coord n k = d := coord_if_bounded hb
  have hIC : Chain m n (keys n)[i] k := (chain_coord ..).mpr (hk.symm ▸ hI)
  have hJC : Chain m n (keys n)[j] k := (chain_coord ..).mpr (hk.symm ▸ hJ)
  exact hN (chain_key_unique m n k hm _ _
    ((mem_keys ..).mp (List.getElem_mem _))
    ((mem_keys ..).mp (List.getElem_mem _)) hIC hJC)

theorem covers_outside {m n : Nat} (F : Factory m n) (hn : 0<n) (hm : n≤m)
    {d : Int} (h : covers (blockList F) d) : d∈rectangleCuts m n := by
  obtain ⟨k,hk,hl,hu⟩ := (covers_key F d).mp h
  have hB := chain_bounds m n (stop m n k) hn hm k hk
    (by
      obtain ⟨hx,hy⟩ := show coord n (start m n k) ≤ d ∧ d < coord n (stop m n k) from ⟨hl,hu⟩
      have hh := (coord_strict n _ _).mp (show coord n (start m n k) < coord n (stop m n k) by omega)
      exact ⟨by omega,Nat.le_refl _⟩)
  rw [rectangle_lengths_length m n hn hm] at hB
  apply (mem_rectangleCuts hn (by omega) d).2
  unfold coord at hl hu
  unfold cutBase
  omega

theorem quiet_line_even {m n : Nat} (F : Factory m n) (hn : 0<n) (hm : n≤m)
    (d : Int) (hPrev : ¬ covers (blockList F) (d-1))
    (hCurr : ¬ covers (blockList F) d) : (high (Height n) (Width m) d - low d).toNat % 2 = 0 := by
  by_cases hb : d ∈ rectangleCuts m n
  · obtain ⟨hLo,hHi⟩ := (mem_rectangleCuts hn (by omega) d).mp hb
    let i := (d - (1 - 2*(n:Int))).toNat
    have hd : coord n i = d := coord_if_bounded (by unfold cutBase at hLo; omega)
    have hi : i < (rectangleLengths m n).length := by
      rw [rectangle_lengths_length m n hn hm]
      dsimp [i]
      unfold cutBase at hLo
      omega
    have ho : ¬ Active m n i := fun h => hCurr ((covers_index F i).mpr h |> (hd ▸ ·))
    have hIn : ¬ InActive m n i := by
      rintro ⟨hp,ha⟩
      have hh : coord n (i-1) = d-1 := by unfold coord at *; omega
      exact hPrev (hh ▸ (covers_index F _).mpr ha)
    have hEven := inactive_chain_even m n i hn hm hi ho hIn
    have hh := rectangle_diag_sizes m n hn hm
    have hi' : i < (rectangleCuts m n).length := by
      rw [rectangleCuts,List.length_ofFn]
      rw [rectangle_lengths_length m n hn hm] at hi
      unfold cutLength
      omega
    have hEq := congrArg (fun l : List Nat => l[i]?) hh
    simp only [List.getElem?_map] at hEq
    rw [List.getElem?_eq_getElem hi', List.getElem?_eq_getElem hi] at hEq
    have hCut : (rectangleCuts m n)[i] = coord n i := by
      simp only [rectangleCuts,List.getElem_ofFn,cutBase,coord]
      omega
    rw [hCut,hd] at hEq
    change some (diagSize (Height n) (Width m) d) = some ((rectangleLengths m n)[i]) at hEq
    change diagSize (Height n) (Width m) d % 2 = 0
    rw [Option.some.inj hEq]
    exact hEven
  · have hOutside : ¬ (1-2*(n:Int) ≤ d ∧ d ≤ 2*(m:Int)-1) := by
      intro h
      apply hb
      apply (mem_rectangleCuts hn (by omega) d).2
      unfold cutBase
      omega
    unfold low high
    simp only [Height,Width,Int.ofNat_mul]
    split <;> split <;> omega

def model {m n : Nat} (F : Factory m n) (hn : 0<n) (hm : n≤m) :
    Model (Height n) (Width m) :=
  ⟨blockList F,blockList_separated F hm,quiet_line_even F hn hm⟩

theorem cover_forced {m n : Nat} (F : Factory m n) (hn : 0<n) (hm : n≤m)
    (i : Nat) (hi : i < cutLength m n) :
    covers ((model F hn hm).blocks) (cutBase n+(i:Int)) ↔ forcedAt m n i = true := by
  have hi' : i < (rectangleLengths m n).length := by
    rw [rectangle_lengths_length m n hn hm]
    unfold cutLength at hi
    omega
  change covers (blockList F) (cutBase n+(i:Int)) ↔ forcedAt m n i = true
  have hd : cutBase n+(i:Int) = coord n i := by unfold cutBase coord; omega
  rw [hd,covers_index]
  unfold forcedAt
  have hP := active_cut_partition m n i hn hm hi'
  have hLen : i < (profile false ((rectangleLengths m n).map odd)).length := by
    simpa [profile_length] using hi'
  rw [List.getElem?_eq_getElem hLen]
  simpa using hP.symm

#print axioms blockList_separated
#print axioms quiet_line_even
#print axioms cover_forced
end DimerAssemblyModel
