import Mathlib.Data.ZMod.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! Partial responses across the b,a relay in the fourth walk.
All real amplitudes below are the cosine and sine components of two acts. -/
namespace DistinctionsDynamics.RelaySignal
abbrev F := ZMod 3

theorem reply_blind (g : F → F → F → Bool) :
    ¬ ∀ u s w : F, u≠s → (g u s (-u-s) = true ↔ u=w) := by
  intro h
  have a := h 0 1 0 (by decide)
  have b := h 0 1 1 (by decide)
  exact (show (0:F)≠1 by decide) (b.mp (a.mpr rfl))

theorem relay_labels : ∀ v w p : F,
    let z := -v-w
    let d := z-p
    (-d-z=z+p) ∧ (-z-v=w) ∧ (-(z+p)-v=w-p) ∧
    (-w-z=v) ∧ (-(w-p)-(z+p)=v) ∧ (v=z ↔ v=w) ∧ (v=z+p ↔ v=w-p) := by decide

def eq (i j : F) : ℝ := if i=j then 1 else 0

def square (i j : F) (a b : ℝ) : ℝ :=
  ∑ t : F, ((if t=i then a else 0)+(if t=j then b else 0))^2

theorem overlap (i j : F) (a b : ℝ) :
    square i j a b = a^2+b^2+2*a*b*eq i j := by
  unfold square
  have h (t : F) : ((if t=i then a else 0)+(if t=j then b else 0))^2 =
      (if t=i then a^2 else 0) + (if t=j then b^2 else 0) +
      (if t=i then (if i=j then 2*a*b else 0) else 0) := by
    by_cases hi : t=i
    · subst t
      by_cases hij : i=j <;> simp [hij]
      ring
    · simp only [ite_eq_right hi,zero_add,add_zero]
      split <;> simp
  simp_rw [h]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
  by_cases hij : i=j <;> simp [eq,hij]

/-- Squared real and imaginary parts, summed over the other role.
The one-site uniform vector has squared normalization one third. -/
noncomputable def onB (v w p : F) (c s r t : ℝ) :=
  (square v (w-p) (c*r) (-s*t) + square w v (c*t) (s*r))/3

noncomputable def onA (v w p : F) (c s r t : ℝ) :=
  let z := -v-w
  (square z v (c*r) (-s*t) + square v (z+p) (c*t) (s*r))/3

theorem site_b (v w p : F) (c s r t : ℝ)
    (h : c^2+s^2=1) (k : r^2+t^2=1) :
    onB v w p c s r t = 1/3 + (2*c*s*r*t/3)*(eq v w-eq v (w-p)) := by
  unfold onB
  rw [overlap,overlap,show eq w v=eq v w by simp [eq,eq_comm]]
  have a := congrArg (fun y : ℝ => y/3) (congrArg₂ (· * ·) h k)
  linarith only [a]

theorem site_a (v w p : F) (c s r t : ℝ)
    (h : c^2+s^2=1) (k : r^2+t^2=1) :
    onA v w p c s r t = 1/3 - (2*c*s*r*t/3)*(eq v w-eq v (w-p)) := by
  have u : (-v-w=v ↔ v=w) := (show ∀ x y : F, -x-y=x ↔ x=y by decide) v w
  have b : (v= -v-w+p ↔ v=w-p) := (show ∀ x y z : F, x= -x-y+z ↔ x=y-z by decide) v w p
  unfold onA
  dsimp
  rw [overlap,overlap,show eq (-v-w) v=eq v w by simp only [eq,u],
      show eq v (-v-w+p)=eq v (w-p) by simp only [eq,b]]
  have a := congrArg (fun y : ℝ => y/3) (congrArg₂ (· * ·) h k)
  linarith only [a]

theorem first_walk (v w : F) :
    eq v w = eq v (-v-w) := by
  have h : (v=w ↔ v= -v-w) := (show ∀ a b : F, a=b ↔ a= -a-b by decide) v w
  simp only [eq,← h]

end DistinctionsDynamics.RelaySignal
