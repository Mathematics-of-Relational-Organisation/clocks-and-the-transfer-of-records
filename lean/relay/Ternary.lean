import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Basic.Real.Basic

/-! Spectrum obstruction on the alternating six-site orbit. -/
namespace Ternary

theorem correct (a b u v : ℝ) (hb : 0 < b) (unit : u+v=1)
    (energy : a^2 = (a^2+b^2)*u + (a^2+b^2)*v) : False := by
  nlinarith [congrArg (fun r : ℝ => (a^2+b^2)*r) unit, sq_pos_of_pos hb]

theorem inverted (a b u v : ℝ) (hb : 0 < b) (unit : u+v=1)
    (energy : a^2 = (a^2+b^2)*u + a^2*v) : u=0 ∧ v=1 := by
  have h : b^2*u = 0 := by nlinarith [congrArg (fun r : ℝ => a^2*r) unit]
  have z := (mul_eq_zero.mp h).resolve_left (sq_pos_of_pos hb).ne'
  exact ⟨z,by linarith⟩

def defect (x y z : ℤ) := x*y*z + (x+y+z)^3

theorem residue (p q r : ℤ) : defect (1+4*p) (1+4*q) (1+4*r) ≠ 0 := by
  let s := p+q+r
  have e : defect (1+4*p) (1+4*q) (1+4*r) =
      4 + 8*(3+14*s+18*s^2+8*s^3+2*(p*q+p*r+q*r)+8*p*q*r) := by
    unfold defect s
    ring
  omega

theorem spectrum (x y z : ℤ) (a b c : ℤ)
    (phase : (x=1+4*a ∧ y=1+4*b ∧ z=1+4*c) ∨
      (-x=1+4*a ∧ -y=1+4*b ∧ -z=1+4*c)) : x*y*z ≠ -(x+y+z)^3 := by
  have k := residue a b c
  intro h
  rcases phase with ⟨rfl,rfl,rfl⟩ | ⟨hx,hy,hz⟩
  · exact k (by unfold defect; linarith)
  rw [← hx,← hy,← hz] at k
  exact k (by unfold defect; linarith)

end Ternary
