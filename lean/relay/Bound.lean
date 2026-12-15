import Sharp
import Mathlib.Algebra.BigOperators.Field

/-! Finite spectral averaging. z is the centred energy times the delivery
extent. The two residuals vanish at perfect delayed receipt. -/
namespace Bound
open Real Sharp Finset
noncomputable section
variable {ι : Type} [Fintype ι]

def av (p z : ι → ℝ) (f : ℝ → ℝ) := ∑ i, p i * f (z i)
def second (p z : ι → ℝ) := av p z (fun s => s^2)
def realPart (p z : ι → ℝ) := av p z cos
def slopePart (p z : ι → ℝ) := av p z (fun s => s*sin s)

theorem residual (p z : ι → ℝ) (mass : ∑ i, p i = 1) :
    av p z gap = second p z + 2*slopePart p z - π^2/2*(1-realPart p z) := by
  unfold second slopePart realPart av
  conv_rhs => rhs; rhs; lhs; rw [← mass]
  rw [mul_sum,← sum_add_distrib,← sum_sub_distrib,mul_sum,← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  unfold gap
  ring

theorem near (p z : ι → ℝ) (mass : ∑ i, p i = 1) (pos : ∀ i, 0 ≤ p i)
    (e r : ℝ) (ha : realPart p z ≤ e) (hb : slopePart p z ≤ r) :
    π^2/2*(1-e) - 2*r ≤ second p z := by
  have h : 0 ≤ av p z gap :=
    sum_nonneg fun i _ => mul_nonneg (pos i) (sharp (z i)).1
  rw [residual p z mass] at h
  nlinarith [mul_nonneg (sq_nonneg π) (sub_nonneg.mpr ha)]

theorem speed (p z : ι → ℝ) (mass : ∑ i, p i = 1) (pos : ∀ i, 0 ≤ p i)
    (ha : realPart p z = 0) (hb : slopePart p z = 0) :
    π^2/2 ≤ second p z ∧
    (second p z = π^2/2 ↔ ∀ i, p i ≠ 0 → z i = 0 ∨ z i = π ∨ z i = -π) := by
  have h := residual p z mass
  rw [ha,hb] at h
  constructor
  · simpa using near p z mass pos 0 0 ha.le hb.le
  have e : second p z = π^2/2 ↔ av p z gap = 0 := by rw [h]; constructor <;> intro <;> linarith
  rw [e,av,sum_eq_zero_iff_of_nonneg (fun i _ => mul_nonneg (pos i) (sharp (z i)).1)]
  simp only [mem_univ,forall_const,mul_eq_zero, (sharp _).2]
  apply forall_congr'
  intro i
  tauto

theorem masses (o l r : ℝ) (total : o+l+r=1) (balance : π*r-π*l=0)
    (perp : o-l-r=0) : o=1/2 ∧ l=1/4 ∧ r=1/4 := by
  have h : r = l := by
    apply mul_left_cancel₀ pi_pos.ne'
    linarith
  constructor
  · linarith
  constructor <;> linarith

theorem support_polynomial {s : ℝ} (h : s=0 ∨ s=π ∨ s= -π) : s^3=π^2*s := by
  rcases h with h|h|h <;> rw [h] <;> ring

end
end Bound
