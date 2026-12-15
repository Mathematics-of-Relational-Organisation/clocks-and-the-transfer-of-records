import Orbit
import Mathlib.Tactic.LinearCombination

/-! Four consecutive configurations for three simultaneous adjacent
interactions. Rescale the real amplitudes by 1, a, ab, abc respectively
and remove the phases 1, i, -1, -i. -/
namespace Current
open Real
noncomputable section

def P (r : ℝ) := r*(8*r^2-5)^2/9
def Q (r : ℝ) := (320*r^4-240*r^2+25)/9
def Z (r : ℝ) := 160/27*(-16*r^5+20*r^3-4*r)
def W (r : ℝ) := 640/63*(1-r^2)*(1+4*r^2)
def x (t : ℝ) := P (cos t)
def y (t : ℝ) := sin t * Q (cos t)
def z (t : ℝ) := Z (cos t)
def w (t : ℝ) := sin t * W (cos t)

theorem derivatives (t : ℝ) :
    HasDerivAt x (-y t) t ∧ HasDerivAt y (35/3*x t-z t) t ∧
    HasDerivAt z (256/21*y t-w t) t ∧ HasDerivAt w (15/7*z t) t := by
  have h := hasDerivAt_cos t
  have g := hasDerivAt_sin t
  have p := (h.mul ((((h.pow 2).const_mul 8).sub_const 5).pow 2)).div_const 9
  have q := g.mul (((((h.pow 4).const_mul 320).sub
    ((h.pow 2).const_mul 240)).add_const 25).div_const 9)
  have s := ((((h.pow 5).const_mul (-16)).add
    ((h.pow 3).const_mul 20)).sub (h.const_mul 4)).const_mul (160/27)
  have u := g.mul ((((h.pow 2).const_sub 1).const_mul (640/63)).mul
    (((h.pow 2).const_mul 4).const_add 1))
  refine ⟨?_,?_,?_,?_⟩
  · convert p using 1
    · rfl
    simp only [Pi.pow_apply]
    unfold y Q
    ring
  · convert q using 1
    · rfl
    simp only [Pi.pow_apply, Pi.sub_apply]
    unfold x P z Z
    linear_combination ((1280*cos t^3-480*cos t)/9) * sin_sq_add_cos_sq t
  · convert s using 1
    · rfl
    unfold y Q w W
    ring
  · convert u using 1
    · rfl
    simp only [Pi.pow_apply, Pi.mul_apply]
    unfold z Z
    linear_combination 640/63*(6*cos t-16*cos t^3) * sin_sq_add_cos_sq t

theorem start : x 0=1 ∧ y 0=0 ∧ z 0=0 ∧ w 0=0 := by
  norm_num [x,y,z,w,P,Q,Z,W]

theorem onward {t : ℝ} (e : cos t ^ 2 = 5/8) (hc : 0 < cos t) (hs : 0 < sin t) :
    x t=0 ∧ y t=0 ∧ z t^2 / (35/3 * (256/21)) = 25/32 ∧ w t^2/(6400/21) = 7/32 ∧
    0 < deriv (fun s => (w^2) s/(6400/21)) t ∧ x (2*t)^2 = 81/256 := by
  have e' : sin t^2 = 3/8 := by linarith [sin_sq_add_cos_sq t]
  have hz : z t = 40/3*cos t := by
    unfold z Z
    rw [show cos t^5 = (cos t^2)^2*cos t by ring,
        show cos t^3 = cos t^2*cos t by ring,e]
    ring
  have hw : w t = 40/3*sin t := by unfold w W; rw [e]; ring
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · norm_num [x,P,e]
  · norm_num [y,Q,show cos t^4 = (cos t^2)^2 by ring,e]
  · rw [hz,mul_pow,e]
    norm_num
  · rw [hw,mul_pow,e']
    norm_num
  · rw [(((derivatives t).2.2.2.pow 2).div_const (6400/21)).deriv,hw,hz]
    positivity
  · norm_num [x,P,cos_two_mul,e]

theorem back : x π = -1 ∧ y π = 0 ∧ z π = 0 ∧ w π = 0 := by
  norm_num [x,y,z,w,P,Q,Z,W]

end
end Current
