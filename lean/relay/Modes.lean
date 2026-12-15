import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A pair of arms driven by the same source. Normalize each pair of
amplitudes by its own first coupling. No choice of sinusoidal solution. -/
namespace Modes
open Real Set
noncomputable section

structure Arm (x : ℝ → ℝ) (T b : ℝ) (u v : ℝ → ℝ) : Prop where
  rate : 0 < b
  start : u 0 = 0
  empty : v 0 = 0
  stop : u T = 0
  sign : ∀ t ∈ Icc 0 T, 0 ≤ u t
  live : ∀ t ∈ Icc 0 T, HasDerivAt u (x t - b*v t) t
  held : ∀ t ∈ Icc 0 T, HasDerivAt v (b*u t) t

variable {x d u v r s : ℝ → ℝ} {T b c : ℝ}

theorem fall {f g : ℝ → ℝ} {L : ℝ} (pos : 0 < L)
    (der : ∀ t ∈ Icc 0 L, HasDerivAt f (g t) t)
    (neg : ∀ t ∈ Ioo 0 L, g t < 0) : f L < f 0 := by
  have down : StrictAntiOn f (Icc 0 L) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc _ _)
    · exact fun t ht => (der t ht).continuousAt.continuousWithinAt
    rw [interior_Icc]
    intro t ht
    rw [(der t ⟨ht.1.le,ht.2.le⟩).deriv]
    exact neg t ht
  exact down ⟨le_rfl,pos.le⟩ ⟨pos.le,le_rfl⟩ pos

def out (b L : ℝ) (u v : ℝ → ℝ) (t : ℝ) :=
  u t * cos (b*(L-t)) - v t * sin (b*(L-t))

theorem driven (arm : Arm x T b u v) {t : ℝ} (ht : t ∈ Icc 0 T) (L : ℝ) :
    HasDerivAt (out b L u v) (x t * cos (b*(L-t))) t := by
  have arg := ((hasDerivAt_id' t).const_sub L).const_mul b
  have a := ((arm.live t ht).mul arg.cos).sub ((arm.held t ht).mul arg.sin)
  convert a using 1
  · rfl
  ring

theorem first (arm : Arm x T b u v)
    (dx : ∀ t ∈ Icc 0 T, HasDerivAt x (d t) t)
    (decr : ∀ t ∈ Ioo 0 T, d t < 0) : b*T < π := by
  have hb := arm.rate
  let L := π/b
  have hp : 0 < L := div_pos pi_pos hb
  have hπ : b*L = π := by unfold L; field_simp
  by_contra! bad
  have hL : L ≤ T := (div_le_iff₀ hb).mpr (by linarith)
  let test := fun t => b*out b L u v t + x t * sin (b*(L-t))
  have derivation : ∀ t ∈ Icc 0 L, HasDerivAt test (d t * sin (b*(L-t))) t := by
    intro t ht
    have ht' : t ∈ Icc 0 T := ⟨ht.1,ht.2.trans hL⟩
    have arg := ((hasDerivAt_id' t).const_sub L).const_mul b
    have a := ((driven arm ht' L).const_mul b).add ((dx t ht').mul arg.sin)
    convert a using 1
    ring
  have neg : ∀ t ∈ Ioo 0 L, d t * sin (b*(L-t)) < 0 := by
    intro t ht
    apply mul_neg_of_neg_of_pos (decr t ⟨ht.1,ht.2.trans_le hL⟩)
    apply sin_pos_of_pos_of_lt_pi (mul_pos hb (sub_pos.mpr ht.2))
    nlinarith [ht.1]
  have h := fall (g := fun t => d t * sin (b*(L-t))) hp derivation neg
  simp only [test,out,sub_self,sub_zero,mul_zero,hπ,sin_pi,sin_zero,cos_zero,arm.start,arm.empty] at h
  linarith [mul_nonneg hb.le (arm.sign L ⟨hp.le,hL⟩)]

theorem exclude (arm : Arm x T b u v) (other : Arm x T c r s)
    (pos : 0 < T) (lit : ∀ t ∈ Ioo 0 T, 0 < x t)
    (h : b*T < π) : ¬ c < b := by
  intro smaller
  let g := fun t => x t * cos (b*(T-t)) - x t * cos (c*(T-t))
  have neg : ∀ t ∈ Ioo 0 T, g t < 0 := by
    intro t ht
    have rem := sub_pos.mpr ht.2
    apply sub_neg.mpr
    apply mul_lt_mul_of_pos_left _ (lit t ht)
    apply cos_lt_cos_of_nonneg_of_le_pi (mul_pos other.rate rem).le
      (by nlinarith [arm.rate,ht.1])
    exact mul_lt_mul_of_pos_right smaller rem
  have z := fall (g := g) (f := fun t => out b T u v t - out c T r s t)
    pos (fun t ht => (driven arm ht T).sub (driven other ht T)) neg
  simp [out,arm.start,arm.empty,other.start,other.empty,arm.stop,other.stop] at z

theorem coincide (arm : Arm x T b u v) (other : Arm x T c r s)
    (pos : 0 < T) (finish : x T = 0)
    (dx : ∀ t ∈ Icc 0 T, HasDerivAt x (d t) t)
    (decr : ∀ t ∈ Ioo 0 T, d t < 0) : b = c := by
  have down : StrictAntiOn x (Icc 0 T) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc _ _)
    · exact fun t ht => (dx t ht).continuousAt.continuousWithinAt
    rw [interior_Icc]
    intro t ht
    rw [(dx t ⟨ht.1.le,ht.2.le⟩).deriv]
    exact decr t ht
  have lit : ∀ t ∈ Ioo 0 T, 0 < x t := by
    intro t ht
    rw [← finish]
    exact down ⟨ht.1.le,ht.2.le⟩ ⟨pos.le,le_rfl⟩ ht.2
  exact le_antisymm (le_of_not_gt (exclude arm other pos lit (first arm dx decr)))
    (le_of_not_gt (exclude other arm pos lit (first other dx decr)))

end
end Modes
