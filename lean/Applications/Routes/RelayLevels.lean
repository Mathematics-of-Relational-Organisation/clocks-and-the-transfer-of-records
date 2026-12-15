import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp

/-! The local signal is controlled by an imbalance of the orbit weights.
The angles enter through the product of their double-angle sines. -/
namespace DistinctionsDynamics.RelayLevels

theorem local_from_joint (a b c d e : ℝ) :
    (2*b+2*c+2*d)-(a+b+2*c+2*d)=b-a ∧
    (2*a+b+c+d+e)-(3*a+c+d+e)=b-a := by
  constructor <;> ring

theorem signal_transfer (a b c d t z : ℝ) (ht : 0<t) :
    1/3 - z/6 *((-(a+c+d)/t+2*((-a+2*b+c+d)/(2*t)))/3) =
    1/3 - 2*z*((b-a)/(18*t)) := by
  field_simp
  ring

theorem conditional_gap (a b c d t : ℝ) (ht : 0<t) :
    (-a+2*b+c+d)/(2*t) - (-(a+c+d)/t) = (a+2*b+3*c+3*d)/(2*t) := by
  field_simp
  ring

theorem strict_bounds (a b c d e t : ℝ) (ha : 0<a) (hb : 0<b) (hc : 0<c)
    (hd : 0<d) (he : 0<e) (h : t=2*(a+b+c+d)+e) :
    0<t ∧ 0<a+2*b+3*c+3*d ∧ a+2*b+3*c+3*d<3*t/2 ∧
    -(t/2)< -(a+c+d) ∧ -(a+c+d)<t/2 ∧
    -t< -a+2*b+c+d ∧ -a+2*b+c+d<t := by
  repeat' apply And.intro
  all_goals linarith

theorem mixed_level (z k : ℝ) : 1/3-z*k/6 ≠ 1/3 ↔ z≠0 ∧ k≠0 := by
  rw [ne_eq,sub_eq_self,div_eq_zero_iff,mul_eq_zero]
  norm_num

theorem double_angle (r t : ℝ) (h : r^2+t^2=1) :
    -1 ≤ 2*r*t ∧ 2*r*t ≤ 1 := by
  constructor <;> linarith [sq_nonneg (r+t),sq_nonneg (r-t)]

theorem reading_range (z k : ℝ) (hz : -1 ≤ z ∧ z ≤ 1)
    (hk : -(1/2)<k ∧ k<1/2) :
    1/4 < 1/3-z*k/6 ∧ 1/3-z*k/6 < 5/12 := by
  have m : -1/2 < z*k ∧ z*k < 1/2 := by
    by_cases pos : 0 ≤ k
    · constructor <;> linarith [mul_le_mul_of_nonneg_right hz.1 pos,
                               mul_le_mul_of_nonneg_right hz.2 pos]
    · have neg : k ≤ 0 := le_of_not_ge pos
      constructor <;> linarith [mul_le_mul_of_nonpos_right hz.1 neg,
                               mul_le_mul_of_nonpos_right hz.2 neg]
  constructor <;> linarith

theorem both_outcomes (p q : ℝ) (hp : 1/4<p ∧ p<5/12) (hq : 1/4<q ∧ q<5/12) :
    p<2*q ∧ 1-p<2*(1-q) := by
  constructor <;> linarith

theorem marked :
    (1/3-(-1/120)/6:ℝ)=241/720 ∧
    (1/3-(1/83)/6:ℝ)=55/166 ∧
    (1/3-(-53/166)/6:ℝ)=385/996 ∧
    (1/3-(59/332)/6:ℝ)=605/1992 ∧
    (385/996-605/1992:ℝ)=55/664 := by norm_num

theorem duration_test (s : ℝ) (h : s < 1) : (37+s)/120 < 19/60 := by linarith

/-- Inversion of the conditional local transfer in the calibrated positive
quarter-turn protocol. u=x/Z, v=y/Z, r=t/Z are normalized per-word weights.
p is the pooled live reading and q the return-conditioned reading. -/
theorem recover_rates (u v r p q : ℝ)
    (norm : 9*(v+2*u)=1)
    (live : p = 1/3 - 2*r) (yes_case : q = 1/3 + 3*(v/2-r)) :
    r = (1/3-p)/2 ∧ v = 2/3*(q-1/3)+(1/3-p) ∧ u = (1/9-v)/2 := by
  refine ⟨?_,?_,?_⟩ <;> linarith

end DistinctionsDynamics.RelayLevels
