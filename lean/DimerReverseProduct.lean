import DimerLocal
import DimerBlocks
import DimerRampEmbed

namespace DimerReverseProduct
open DimerCore DimerLocal DimerProfile DimerBlocks DimerRampEmbed

def pairFactor (k : Nat) : Nat := (2*k+1)*(2*k+2)

theorem forward_factor_product (s : Nat) :
    natProduct ((List.range s).map pairFactor) = fac (2*s) := by
  rw [← ramp_factorial]
  induction s with
  | zero => rfl
  | succ s ih =>
    rw [List.range_succ,List.map_append,natProduct_append,ih,DimerCore.ramp]
    simp [pairFactor,natProduct]

theorem product_reverse (xs : List Nat) :
    natProduct xs.reverse = natProduct xs := by
  induction xs with
  | nil => rfl
  | cons a as ih =>
    rw [List.reverse_cons,natProduct_append,ih]
    simp [natProduct,Nat.mul_comm]

theorem descending_factors (s : Nat) :
    (List.range s).map (fun k => pairFactor (s-1-k)) =
      ((List.range s).map pairFactor).reverse := by
  apply List.ext_getElem
  · simp
  · intro i hi hj
    simp [List.getElem_reverse]

theorem right_product (s : Nat) :
    natProduct ((List.range s).map (fun k => (2*(s-1-k)+1)*(2*(s-1-k)+2))) =
      fac (2*s) := by
  change natProduct ((List.range s).map (fun k => pairFactor (s-1-k))) = _
  rw [descending_factors,product_reverse,forward_factor_product]

theorem left_ramp_bounds (m n k : Nat) (hm : n≤m) (hk : k<n/2) :
    RampBounds (2*(m:Int)) (2*(n:Int)) (-coord n (start m n (.left k)+1)) (2*k+1) := by
  simp only [RampBounds,coord,start,leftStart]
  omega

theorem right_ramp_bounds (m n k : Nat) (hm : n≤m) (hk : k<n/2) :
    RampBounds (2*(n:Int)) (2*(m:Int)) (coord n (start m n (.right k)+1))
      (2*(n/2-1-k)+1) := by
  unfold RampBounds coord start rightStart
  cases ho : odd n
  · have hp : n%2=0 := by simp [odd] at ho; omega
    simp only [ho,Bool.false_eq_true,if_false]
    omega
  · have hp : n%2=1 := by simpa [odd] using ho
    simp only [ho,if_true]
    omega

#print axioms right_product
#print axioms left_ramp_bounds
#print axioms right_ramp_bounds
end DimerReverseProduct
