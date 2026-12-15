import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Complex.Basic

/-! The reversible-flow statement is abstract. Covariance of the native
logarithms under conjugation is established in the text. -/
namespace Reflection
variable {X : Type}

theorem mirror (flow : ℝ → X → X) (J : X → X)
    (compose : ∀ t s x, flow (t+s) x = flow t (flow s x))
    (reverse : ∀ t x, J (flow t x) = flow (-t) (J x))
    (x : X) (T : ℝ) (realAt : J (flow T x) = flow T x) (s : ℝ) :
    J (flow (T-s) x) = flow (T+s) x := by
  rw [show T-s = -s+T by ring, add_comm T s,compose,compose,reverse,neg_neg,realAt]

theorem reset (flow : ℝ → X → X) (J : X → X)
    (init : ∀ x, flow 0 x = x)
    (compose : ∀ t s x, flow (t+s) x = flow t (flow s x))
    (reverse : ∀ t x, J (flow t x) = flow (-t) (J x))
    (x : X) (T : ℝ) (realStart : J x = x) (realAt : J (flow T x) = flow T x) :
    flow (2*T) x = x := by
  have h := mirror flow J compose reverse x T realAt T
  rw [sub_self,init,realStart,← two_mul] at h
  exact h.symm

theorem current (a b c : ℝ) (positive : 0 < c) (h : 0 < a*b) :
    2*c*a*b ≠ 2*c*a*(-b) := by nlinarith [mul_pos positive h]

theorem invisible (a b : ℝ) : a^2 + b^2 = a^2 + (-b)^2 := by ring

theorem last_fraction (a b c p : ℝ) (pos : 0 < b)
    (energy : a^2 = (b^2+c^2)*(1-p) + c^2*p) :
    b^2*p = b^2+c^2-a^2 ∧ (p > 0 ↔ a^2 < b^2+c^2) := by
  constructor
  · linarith
  have h := sq_pos_of_pos pos
  constructor
  · intro good
    linarith [mul_pos h good]
  · intro deficit
    by_contra! bad
    linarith [mul_nonpos_of_nonneg_of_nonpos h.le bad]

end Reflection
