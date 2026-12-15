import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! The scalar inequality used in the two-step speed bound. -/
namespace Sharp
open Real Set
noncomputable section

def gap (x : ℝ) := x^2 + 2*x*sin x - π^2/2*(1-cos x)
def ratio (x : ℝ) := (x^2 + 2*x*sin x)/(1-cos x)

theorem half (x : ℝ) : 1 - cos x = 2*sin (x/2)^2 := by
  rw [sin_sq_eq_half_sub, show 2*(x/2) = x by ring]
  ring

theorem den {x : ℝ} (hx : x ∈ Ioo 0 (2*π)) : 0 < 1 - cos x := by
  rw [half]
  have h := sin_pos_of_pos_of_lt_pi (show 0 < x/2 by linarith [hx.1])
    (by linarith [hx.2])
  positivity

theorem excess {x : ℝ} (h : 0 < x) : 0 < x^2 - 2*(1-cos x) := by
  rw [half]
  have k := sq_lt_sq.mpr (abs_sin_lt_abs (show x/2 ≠ 0 by linarith))
  nlinarith

theorem slope {x : ℝ} (hx : x ∈ Ioo 0 (2*π)) :
    HasDerivAt ratio (-sin x * (x^2 - 2*(1-cos x))/(1-cos x)^2) x := by
  have f := hasDerivAt_id' x
  have h := ((f.pow 2).add ((f.const_mul 2).mul (hasDerivAt_sin x))).div
    ((hasDerivAt_cos x).const_sub 1) (den hx).ne'
  convert h using 1
  · rfl
  simp only [Pi.add_apply, Pi.pow_apply, Pi.mul_apply]
  congr 1
  linear_combination 2*x * sin_sq_add_cos_sq x

theorem middle {x : ℝ} (hx : x ∈ Ioo 0 (2*π)) (hd : x ≠ π) : 0 < gap x := by
  have p := pi_pos
  have val : ratio π = π^2/2 := by norm_num [ratio]
  have h : ratio π < ratio x := by
    rcases lt_or_gt_of_ne hd with l | r
    · have down : StrictAntiOn ratio (Ioc 0 π) := by
        apply strictAntiOn_of_deriv_neg (convex_Ioc _ _)
        · exact fun t ht => (slope ⟨ht.1,by linarith [ht.2]⟩).continuousAt.continuousWithinAt
        rw [interior_Ioc]
        intro t ht
        have ok : t ∈ Ioo 0 (2*π) := ⟨ht.1,by linarith [ht.2]⟩
        rw [(slope ok).deriv]
        exact div_neg_of_neg_of_pos
          (mul_neg_of_neg_of_pos (neg_neg_of_pos (sin_pos_of_mem_Ioo ht)) (excess ht.1))
          (pow_pos (den ok) _)
      exact down ⟨hx.1,l.le⟩ ⟨p,le_rfl⟩ l
    · have up : StrictMonoOn ratio (Ico π (2*π)) := by
        apply strictMonoOn_of_deriv_pos (convex_Ico _ _)
        · exact fun t ht => (slope ⟨by linarith [ht.1],ht.2⟩).continuousAt.continuousWithinAt
        rw [interior_Ico]
        intro t ht
        have ok : t ∈ Ioo 0 (2*π) := ⟨by linarith [ht.1],ht.2⟩
        have s := sin_pos_of_pos_of_lt_pi (show 0 < t-π by linarith [ht.1]) (by linarith [ht.2])
        rw [sin_sub_pi] at s
        rw [(slope ok).deriv]
        exact div_pos (mul_pos s (excess ok.1)) (pow_pos (den ok) _)
      exact up ⟨le_rfl,by linarith⟩ ⟨r.le,hx.2⟩ r
  rw [val,ratio,lt_div_iff₀ (den hx)] at h
  exact sub_pos.mpr h

theorem positive {x : ℝ} (hx : 0 < x) (hd : x ≠ π) : 0 < gap x := by
  rcases lt_or_ge x (2*π) with h|h
  · exact middle ⟨hx,h⟩ hd
  unfold gap
  nlinarith [mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ x+2*π-2 by linarith [pi_gt_three]),
    mul_nonneg (sq_nonneg π) (show 0 ≤ 1+cos x by linarith [neg_one_le_cos x]),
    mul_nonneg hx.le (show 0 ≤ 1+sin x by linarith [neg_one_le_sin x]), pi_gt_three]

theorem sharp (x : ℝ) : 0 ≤ gap x ∧ (gap x = 0 ↔ x = 0 ∨ x = π ∨ x = -π) := by
  have symm : gap (-x) = gap x := by simp only [gap,sin_neg,cos_neg]; ring
  by_cases h : x = 0 ∨ x = π ∨ x = -π
  · have g : gap x = 0 := by
      rcases h with h|h|h <;> rw [h] <;> simp [gap] <;> ring
    exact ⟨g.ge, iff_of_true g h⟩
  push Not at h
  have a : 0 < gap x := by
    rcases lt_or_gt_of_ne h.1 with l|r
    · rw [← symm]
      exact positive (neg_pos.mpr l) (fun e => h.2.2 (by linarith))
    exact positive r h.2.1
  exact ⟨a.le, iff_of_false a.ne' (by tauto)⟩

end
end Sharp
