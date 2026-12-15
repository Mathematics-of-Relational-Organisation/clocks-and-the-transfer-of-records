import Plane
import Mathlib.Tactic.NoncommRing
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.Trace

/-! Each partial flip is completed in two ways. The auxiliary index is
local to the sending vertex. -/
namespace Native
open Matrix Complex
noncomputable section

variable {R : Type} [Ring R]

def plus (D : R) := D + (1 - D*D)
def minus (D : R) := D - (1 - D*D)

theorem complete (D : R) (cubic : D*D*D = D) :
    plus D * plus D = 1 ∧ minus D * minus D = 1 := by
  rw [mul_assoc] at cubic
  constructor <;> simp only [plus,minus] <;> noncomm_ring <;> simp only [cubic] <;> abel

def family (D : R) (j : Fin 3) :=
  if j=0 then plus D else if j=1 then minus D else 1

theorem sum (D : R) (j : Fin 3) :
    family D j + family D (j+1) + family D (j+2) = 1 + D + D := by
  fin_cases j <;> norm_num [family,plus,minus,Fin.reduceFinMk] <;> abel

theorem balanced (q t : ℝ) :
    ((t+(1-q)) + (t-(1-q)) + 1)/3 = (1+2*t)/3 := by ring

theorem bias (q : ℝ) :
    Plane.gap (((0+(1-q)) + (0-(1-q)) + 1)/3) = Real.log 2 / 2 := by
  rw [balanced, Plane.gap, ← Real.log_div (by norm_num) (by norm_num)]
  norm_num

theorem rate (w : ℝ) (h : 0 < w) :
    0 < 2*(w/3)*Plane.gap (1/3) ∧
    2*(w/3)*Plane.gap (1/3) = w*Real.log 2/3 := by
  have t := bias 0
  norm_num at t
  rw [t]
  exact ⟨by have := Real.log_pos (show (1:ℝ) < 2 by norm_num); positivity, by ring⟩

variable {ι : Type} [Fintype ι] [DecidableEq ι]
abbrev Mat (α : Type) := Matrix α α ℂ

theorem field (D ρ : Mat ι) (j : Fin 3) (a : ℂ) :
    let G := a • (family D j + family D (j+1) + family D (j+2))
    G*ρ-ρ*G = (2*a) • (D*ρ-ρ*D) := by
  dsimp
  rw [sum,smul_mul_assoc,mul_smul_comm,← smul_sub]
  rw [add_mul,add_mul,mul_add,mul_add,mul_one,one_mul]
  rw [two_mul,add_smul,← smul_add]
  congr 1
  abel

omit [DecidableEq ι] in
/-- In the bipartite real frame opposite-parity entries have zero
real part. This verifies the mean for arbitrary dimensions. -/
theorem silent (D ρ : Mat ι)
    (realD : ∀ i j, (D i j).im = 0)
    (odd : ∀ i j, D i j ≠ 0 → (ρ j i).re = 0) :
    (trace (D*ρ)).re = 0 := by
  simp only [trace,diag_apply,Matrix.mul_apply,re_sum]
  apply Finset.sum_eq_zero
  intro i _
  apply Finset.sum_eq_zero
  intro j _
  by_cases h : D i j = 0
  · simp [h]
  simp [Complex.mul_re,realD,odd i j h]

end
end Native
