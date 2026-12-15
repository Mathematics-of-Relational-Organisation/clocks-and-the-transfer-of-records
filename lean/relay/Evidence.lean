import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Basic.Real.Basic

/-! Costs of imbalance and keeping evidence. -/
namespace Evidence
noncomputable section

def reset (p g : ℝ) := (1-p)^2 + p^2 + 2*g*p*(1-p)

theorem loss (p g : ℝ) : 1 - reset p g = 2*(1-g)*p*(1-p) := by
  unfold reset
  ring

theorem earlier (p g : ℝ) (start : 0 < p) (mid : p < 1) (mark : g < 1) :
    reset p g < 1 := by
  have h : 0 < 1 - reset p g := by
    rw [loss]
    have := sub_pos.mpr mid
    have := sub_pos.mpr mark
    positivity
  linarith

theorem halfway : reset (1/2) 0 = 1/2 := by norm_num [reset]

theorem error (a b : ℝ) (ha : 0 < a) :
    1 - (2*a*b/(a^2+b^2))^2 = ((a^2-b^2)/(a^2+b^2))^2 := by
  have h : 0 < a^2+b^2 := by positivity
  field_simp
  ring

theorem difference (e : ℝ) (he : 0 < e) :
    0 < 1 - (2*(1+e)/(1+(1+e)^2))^2 := by
  have h := error 1 (1+e) zero_lt_one
  rw [one_pow,mul_one] at h
  rw [h]
  exact sq_pos_of_ne_zero (div_ne_zero (by nlinarith) (by positivity))

end
end Evidence
