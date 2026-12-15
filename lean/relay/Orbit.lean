import Modes
import Mathlib.Tactic.LinearCombination

/-! The solution in the three-dimensional invariant space. The coordinate
is the angle. The middle coefficient multiplies i times the normalized
one-hop vector. The last coefficient multiplies minus the endpoint. -/
namespace Orbit
open Real
noncomputable section

def x (s : ℝ) := cos s ^ 2
def y (s : ℝ) := √2 * sin s * cos s
def z (s : ℝ) := sin s ^ 2
def receipt (s : ℝ) := z s ^ 2

theorem flow (s : ℝ) : HasDerivAt x (-√2 * y s) s ∧
    HasDerivAt y (√2 * (x s - z s)) s ∧ HasDerivAt z (√2 * y s) s := by
  have h := Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)
  refine ⟨?_,?_,?_⟩
  · convert (hasDerivAt_cos s).pow 2 using 1
    · rfl
    unfold y
    linear_combination -sin s * cos s * h
  · convert ((hasDerivAt_sin s).const_mul (√2)).mul (hasDerivAt_cos s) using 1
    · rfl
    unfold x z
    ring
  · convert (hasDerivAt_sin s).pow 2 using 1
    · rfl
    unfold y
    linear_combination sin s * cos s * h

theorem norm (s : ℝ) : x s ^ 2 + y s ^ 2 + z s ^ 2 = 1 := by
  unfold x y z
  rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  linear_combination (sin s ^ 2 + cos s ^ 2 + 1) * sin_sq_add_cos_sq s

theorem relation (s : ℝ) : √(x s ^ 2) + √(receipt s) = 1 := by
  unfold receipt x z
  rw [Real.sqrt_sq (sq_nonneg _),Real.sqrt_sq (sq_nonneg _),add_comm,sin_sq_add_cos_sq]

theorem start : x 0 = 1 ∧ y 0 = 0 ∧ z 0 = 0 := by simp [x,y,z]

theorem delivery : x (π/2) = 0 ∧ y (π/2) = 0 ∧ z (π/2) = 1 := by simp [x,y,z]

theorem periodic (s : ℝ) : x (s+π) = x s ∧ y (s+π) = y s ∧ z (s+π) = z s := by
  simp [x,y,z,sin_add_pi,cos_add_pi]

theorem cycles (s : ℝ) (n : ℕ) :
    x (s+n*π) = x s ∧ y (s+n*π) = y s ∧ z (s+n*π) = z s := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ,add_mul,one_mul,← add_assoc]
    obtain ⟨p,q,r⟩ := periodic (s+n*π)
    rwa [p,q,r]

theorem window (s : ℝ) : 1-receipt (s+π/2) ≤ 2*s^2 := by
  unfold receipt z
  rw [sin_add_pi_div_two]
  have b : sin s ^ 2 ≤ s^2 := by
    by_cases e : s=0
    · simp [e]
    exact (sq_lt_sq.mpr (abs_sin_lt_abs e)).le
  nlinarith [sin_sq_add_cos_sq s,sq_nonneg (1-cos s^2)]

theorem balance {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (energy : a^2=b^2) :
    a=b := by nlinarith

theorem match_arms {a b A : ℝ}
    (pos : 0 < a) (next : 0 < b) (scale : 0 < A)
    (third : A^2*a + a*b^2 = 2*A^2*a) : b=A := by
  have h : a*b^2 = a*A^2 := by linarith
  exact balance next scale (mul_left_cancel₀ pos.ne' h)

end
end Orbit
