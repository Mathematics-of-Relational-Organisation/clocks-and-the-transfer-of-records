import Native

/-! Equal-weight cyclic arrays of reflections that are functions of a
partial flip D. Count signs at the eigenvalues +1, 0 and -1. -/
namespace Completion

/-- x, y and z count minus signs at +1, 0 and -1 respectively. -/
theorem least (n x y z k h : ℤ) (u : 0 ≤ x) (v : 0 ≤ y) (w : z ≤ n)
    (pos : 0 < k) (active : 0 < h)
    (upper : n-2*x = k+h) (idle : n-2*y = k) (lower : n-2*z = k-h) :
    3 ≤ n ∧ (n=3 → x=0 ∧ y=1 ∧ z=2 ∧ k=1 ∧ h=2) := by
  omega

/-- With all signs positive at +1, the four possible rows are I,
J plus, J minus and 2Q-I. -/
theorem alternatives (i p m f : ℕ)
    (total : i+p+m+f=3) (idle : m+f=1) (lower : p+m=2) :
    (i=1 ∧ p=1 ∧ m=1 ∧ f=0) ∨ (i=0 ∧ p=2 ∧ m=0 ∧ f=1) := by
  omega

variable {R : Type} [Ring R]

def sign (D : R) := D*D + D*D - 1

theorem reflection (D : R) (cubic : D*D*D = D) :
    sign D * sign D = 1 := by
  rw [mul_assoc] at cubic
  unfold sign
  noncomm_ring
  simp only [cubic]
  abel

theorem identical (D : R) :
    1+Native.plus D+Native.minus D = 1+D+D ∧
    sign D+Native.plus D+Native.plus D = 1+D+D := by
  unfold sign Native.plus Native.minus
  constructor <;> abel

end Completion
