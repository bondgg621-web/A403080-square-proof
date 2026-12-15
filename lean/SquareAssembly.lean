import DimerAssemblyModel
import DimerCountBridge
import DimerReverseProduct
import DimerCentralBlock
import DimerRampBlock
import SquareTarget

namespace SquareAssembly
open DimerCore DimerBridge DimerProduct DimerAssemblyModel DimerEnumeration
open DimerBlocks DimerProfile DimerCountBridge DimerGeometry
open DimerRampBlock DimerReverseProduct DimerRampEmbed
theorem list_get_injective {α : Type} {L : List α} (hh : L.Nodup)
    (i j : Fin L.length) (h : L[i.val] = L[j.val]) : i=j := by
  apply Fin.ext
  unfold List.Nodup at hh
  have hp := List.pairwise_iff_getElem.mp hh
  by_cases he : i.val=j.val
  · exact he
  · by_cases hil : i.val<j.val
    · exact False.elim ((hp _ _ i.isLt j.isLt hil) h)
    · have hjl : j.val<i.val := by omega
      exact False.elim ((hp _ _ j.isLt i.isLt hjl) h.symm)

noncomputable def indexEnumeration {α : Type} (L : List α) (hL : L.Nodup) :
    Bijection (Fin L.length) {x // x ∈ L} := by
  classical
  let iOf (x : {x // x∈L}) : Fin L.length :=
    ⟨Classical.choose (List.mem_iff_getElem.mp x.property),
      Classical.choose (Classical.choose_spec (List.mem_iff_getElem.mp x.property))⟩
  have hi (x : {x // x∈L}) : L[(iOf x).val] = x.val :=
    Classical.choose_spec (Classical.choose_spec (List.mem_iff_getElem.mp x.property))
  refine ⟨fun i => ⟨L[i.val],List.getElem_mem i.isLt⟩,iOf,?_,?_⟩
  · intro i
    apply list_get_injective hL
    exact hi _
  · intro x
    exact Subtype.ext (hi x)

def compose {α β γ : Type} (f : Bijection α β) (g : Bijection β γ) :
    Bijection α γ := ⟨g.toFun ∘ f.toFun, f.invFun ∘ g.invFun,
      fun a => by simp [Function.comp_def,g.left_inv,f.left_inv],
      fun c => by simp [Function.comp_def,f.right_inv,g.right_inv]⟩

def finCast {a b : Nat} (h : a=b) : Bijection (Fin a) (Fin b) := by
  cases h
  exact ⟨id,id,fun _=>rfl,fun _=>rfl⟩


def leftBounds (n k : Nat) (hk : k<n/2) :
    RampBounds (Width n) (Height n) (-coord n (start n n (.left k)+1)) (2*k+1) := by
  simpa only [Height,Width,Int.natCast_mul] using left_ramp_bounds n n k (Nat.le_refl _) hk

def rightBounds (n k : Nat) (hk : k<n/2) :
    RampBounds (Height n) (Width n) (coord n (start n n (.right k)+1))
      (2*(n/2-1-k)+1) := by
  simpa only [Height,Width,Int.natCast_mul] using right_ramp_bounds n n k (Nat.le_refl _) hk

def physicalBlock (n : Nat) : ∀ k, Valid n k → Block (Height n) (Width n)
  | .left k, hk => negativeBlock (leftBounds n k hk)
  | .right k, hk => positiveBlock (rightBounds n k hk)
  | .bridge, _ => DimerCentralBlock.centralBlock (Nat.le_refl n)

theorem physicalBlock_cuts (n : Nat) (hn : 0<n)
    (b : BlockKey) (hb : Valid n b) (d : Int) :
    (physicalBlock n b hb).cut d = true ↔ keyCut n n b d := by
  cases b with
  | left k =>
    change decide (d = -(-coord n (start n n (.left k)+1))-1 ∨
      d = -(-coord n (start n n (.left k)+1))) = true ↔ _
    simp only [decide_eq_true_eq,Int.neg_neg,keyCut,start,stop,coord,Int.natCast_add]
    omega
  | right k =>
    change decide (d=coord n (start n n (.right k)+1)-1 ∨
      d=coord n (start n n (.right k)+1)) = true ↔ _
    simp only [decide_eq_true_eq,keyCut,start,stop,coord,Int.natCast_add]
    omega
  | bridge =>
    change DimerCentralBlock.centralCut n n d = true ↔ keyCut n n .bridge d
    rw [DimerCentralBlock.centralCut_true]
    simp only [keyCut,start,stop,coord,DimerPlateauGeometry.last,
      DimerPlateauGeometry.H,DimerPlateauGeometry.W,Int.natCast_mul]
    omega

def squareFactory (n : Nat) (hn : 0<n) : Factory n n :=
  ⟨physicalBlock n,physicalBlock_cuts n hn⟩

def keyWeight (n : Nat) : BlockKey → Nat
  | .left k => (2*k+1)*(2*k+2)
  | .right k => (2*(n/2-1-k)+1)*(2*(n/2-1-k)+2)
  | .bridge => n*(n+1)

theorem physicalBlock_length (n : Nat) (b : BlockKey) (hb : Valid n b) :
    (physicalBlock n b hb).options.length = keyWeight n b := by
  cases b with
  | left k =>
    change (negativeBlock (leftBounds n k hb)).options.length = _
    rw [negativeBlock_length]
    rfl
  | right k =>
    change (positiveBlock (rightBounds n k hb)).options.length = _
    rw [positiveBlock_length]
    rfl
  | bridge =>
    exact DimerCentralBlock.centralBlock_square_count n

theorem block_length_map (n : Nat) (hn : 0<n) :
    (blockList (squareFactory n hn)).map (fun b => b.options.length) =
      (keys n).map (keyWeight n) := by
  unfold blockList
  rw [List.map_map]
  have e := @List.attach_map_val BlockKey Nat (keys n) (keyWeight n)
  rw [← e]
  apply List.map_congr_left
  intro k _
  exact physicalBlock_length n _ _

theorem weight_product (n : Nat) :
    DimerLocal.natProduct ((keys n).map (keyWeight n)) =
      (if odd n then
        (fac (2*(n/2)))^2 * (n*(n+1))
       else (fac (2*(n/2)))^2) := by
  unfold keys
  simp only [List.map_append,List.map_map,DimerLocal.natProduct_append]
  have hL : DimerLocal.natProduct ((List.range (n/2)).map
      (keyWeight n ∘ BlockKey.left)) = fac (2*(n/2)) :=
    DimerReverseProduct.forward_factor_product _
  have hR : DimerLocal.natProduct ((List.range (n/2)).map
      (keyWeight n ∘ BlockKey.right)) = fac (2*(n/2)) :=
    DimerReverseProduct.right_product _
  rw [hL,hR]
  cases h : odd n <;> simp [h,DimerLocal.natProduct,keyWeight,Nat.pow_succ,Nat.mul_assoc,
    Nat.mul_comm,Nat.mul_left_comm]

theorem total_length (n : Nat) (hn : 0<n) :
    (selected (blockList (squareFactory n hn))).length = SquareTarget.extremalNumber n := by
  have hlen := (count_selected (model (squareFactory n hn) hn (Nat.le_refl n))).2
  change (selected (blockList (squareFactory n hn))).length =
    DimerLocal.natProduct ((blockList (squareFactory n hn)).map (fun b => b.options.length)) at hlen
  rw [hlen,block_length_map,weight_product]
  unfold SquareTarget.extremalNumber
  cases ho : odd n with
  | false =>
    have hEven : n % 2 = 0 := by unfold odd at ho; simp at ho; omega
    simp only [ho,Bool.false_eq_true,ite_false,hEven,ite_true]
    rw [show 2*(n/2)=n by omega]
  | true =>
    have hOdd : n % 2 = 1 := by simpa [odd] using ho
    have hNe : (1:Nat) ≠ 0 := by decide
    simp only [ho,ite_true,hOdd,hNe,ite_false]
    have h₁ : n=2*(n/2)+1 := by omega
    have h₂ : n-1=2*(n/2) := by omega
    have h₃ : n+1=2*(n/2)+2 := by omega
    rw [h₂,h₃]
    have h := odd_square_product (n/2)
    rw [ramp_factorial] at h
    rw (occs := .pos [2]) [h₁]
    simpa only [Nat.mul_assoc] using h

noncomputable def exactStraight (n : Nat) (hn : 0<n) :
    Bijection (Fin (SquareTarget.extremalNumber n))
      {P : SquareTarget.Matching n // DimerCost.cost P = 2*n} := by
  let F := squareFactory n hn
  have h := compose (finCast (total_length n hn).symm)
    (compose (indexEnumeration _ (count_selected (model F hn (Nat.le_refl n))).1)
      (optimalChoices n n hn (Nat.le_refl n) (model F hn (Nat.le_refl n))
        (cover_forced F hn (Nat.le_refl n))
        (fun _ hnmem hc => hnmem (covers_outside F hn (Nat.le_refl _) hc))))
  simpa only [actual_square_cut_weight n hn] using h

#print axioms exactStraight
end SquareAssembly
