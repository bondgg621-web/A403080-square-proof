import DimerCuts
import DimerLocal

/-!
The fixed square-only target. This module declares the statement; its proof
is built separately in SquareProof.lean.
-/

namespace SquareTarget

open DimerCore DimerBridge DimerCuts

structure Bijection (α β : Type) where
  toFun : α → β
  invFun : β → α
  left_inv : ∀ a, invFun (toFun a) = a
  right_inv : ∀ b, toFun (invFun b) = b

abbrev side (n : Nat) : Int := ((2*n : Nat) : Int)
abbrev Matching (n : Nat) : Type := BoardMatching (side n) (side n)

noncomputable def diagonalEndpoint (n : Nat) (F : Matching n)
    (v : Board (side n) (side n)) : Bool := by
  classical
  exact decide (Diagonal v.val (F.mate v).val)

-- Each physical diagonal dimer has two endpoints. `boardEnum` lists every
-- physical cell exactly once, as established in DimerCuts.
noncomputable def diagonalCount (n : Nat) (F : Matching n) : Nat :=
  ((boardEnum (2*n) (2*n)).countP (diagonalEndpoint n F)) / 2

def extremalNumber (n : Nat) : Nat :=
  if n % 2 = 0 then (fac n)^2 else fac (n-1) * fac (n+1)

def Statement : Prop :=
  ∀ n : Nat, 0 < n →
    (∀ F : Matching n, diagonalCount n F ≤ 2*n*(n-1)) ∧
    Nonempty (Bijection (Fin (extremalNumber n))
      {F : Matching n // diagonalCount n F = 2*n*(n-1)})

#check Statement

end SquareTarget
