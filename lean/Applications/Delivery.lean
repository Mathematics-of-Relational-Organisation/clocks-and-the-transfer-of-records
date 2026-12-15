import CfD.Profiles
import Distinctions.BinaryStage
import Mathlib.LinearAlgebra.Matrix.Notation
import Budget
import Handoff
import MemorySize
import Completion
import Evidence
import Reflection
import Ternary
import Current

/-! Volume VI, §§5.1–5.2. The final two occupied configurations of a four-site
line give a two-dimensional input sector, not an invariant subspace.
The compressed transition row below is taken from the full propagator.
We distinguish the coefficients of that row from the data being read. -/
namespace DistinctionsDynamics.Delivery

open DistinctionsCore Matrix Complex
noncomputable section

abbrev Pair := Mat (Fin 2)

def occupation : Pair := !![0, 0; 0, 1]
def link : Pair := !![0, 1; 1, 0]
def direction : Pair := I • (occupation * link - link * occupation)

theorem direction_entries : direction = !![0, -I; I, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [direction, occupation, link]

theorem binary : IsDistinction direction := by
  rw [direction_entries]
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.conjTranspose_apply]
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two]
  · intro e
    have entry := congrArg (fun A : Pair => A 1 0) e
    simp at entry
  · intro e
    have entry := congrArg (fun A : Pair => A 1 0) e
    simp at entry

/-- q is the probability on the last configuration, h is the imaginary
part of the lower left entry. Positivity is supplied by the DiR state. -/
def block (q h : ℝ) : Pair := !![1-q, -I*h; I*h, q]

theorem measured (ρ : State (Fin 2)) (q h : ℝ) (state : ρ.M = block q h) :
    reading ρ occupation = q ∧ reading ρ direction = 2*(h : ℂ) ∧
    reading ρ (plusProj direction) = 1/2+(h : ℂ) := by
  rw [direction_entries]
  refine ⟨?_,?_,?_⟩ <;>
    simp only [reading, state, plusProj, Matrix.trace, Matrix.diag_apply,
      Matrix.mul_apply, Fin.sum_univ_two, Matrix.smul_apply, Matrix.add_apply] <;>
    apply Complex.ext <;> simp [block, occupation, Complex.mul_re, Complex.mul_im] <;> ring

def row (r s : ℝ) : Matrix (Fin 1) (Fin 2) ℂ := !![I*s, r]

def observe (r s : ℝ) (d : ℝ × ℝ) :=
  s^2*(1-d.1) + r^2*d.1 + 2*r*s*d.2

/-- A terminal occupation is an expectation of a pulled-back effect.
There is no assumption that the two columns exhaust the transition row. -/
theorem compressed (ρ : State (Fin 2)) (q h r s : ℝ) (state : ρ.M = block q h) :
    reading ρ ((row r s)ᴴ * row r s) = (observe r s (q,h) : ℂ) := by
  simp only [reading, state, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
    Matrix.conjTranspose_apply, Fin.sum_univ_one, Fin.sum_univ_two]
  apply Complex.ext <;> simp [row, block, observe, sq, Complex.mul_re, Complex.mul_im]
  ring

theorem reverse_sample (r s : ℝ) (d : ℝ × ℝ) :
    observe r s d = 2*(s^2*(1-d.1)+r^2*d.1) - observe r (-s) d := by
  unfold observe
  ring

theorem recover (r s : ℝ) (hr : r ≠ 0) (hs : s ≠ 0) (d : ℝ × ℝ) :
    (s^2*(1-d.1)+r^2*d.1-observe r (-s) d)/(2*r*s) = d.2 := by
  unfold observe
  field_simp
  ring

theorem blind (r s : ℝ) (absent : r*s=0) (q h k : ℝ) :
    observe r s (q,h) = observe r s (q,k) := by
  rcases mul_eq_zero.mp absent with e|e <;> simp [observe, e]

variable {X O A : Type*}

def profile (r s : A → ℝ) (d : ℝ × ℝ) : A → ℝ := fun t => observe (r t) (s t) d

/-- Include launch in the reported horizons, and one horizon sensitive
to the current. No restrictions are placed on the observer's alphabet. -/
theorem identifies (r s : A → ℝ) (start probe : A) (r₀ : r start = 1)
    (s₀ : s start = 0) (hr : r probe ≠ 0) (hs : s probe ≠ 0) :
    Function.Injective (profile r s) := by
  intro d e same
  have pop : d.1 = e.1 := by
    simpa [profile,observe,r₀,s₀] using congrFun same start
  have edge := congrFun same probe
  change observe (r probe) (s probe) d = observe (r probe) (s probe) e at edge
  apply Prod.ext pop
  have nz : (2:ℝ)*r probe*s probe ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero hr) hs
  apply mul_left_cancel₀ nz
  unfold observe at edge
  rw [pop] at edge
  exact add_left_cancel edge

theorem exact_information (view : X → O) (data : X → ℝ × ℝ)
    (r s : A → ℝ) (start probe : A) (r₀ : r start = 1) (s₀ : s start = 0)
    (hr : r probe ≠ 0) (hs : s probe ≠ 0) :
    (∃ predict : Set.range view → (A → ℝ),
      ∀ x, predict ⟨view x,x,rfl⟩ = profile r s (data x)) ↔
    CfD.Profiles.fibres view data :=
  CfD.Profiles.factor_injective view data (profile r s)
    (identifies r s start probe r₀ s₀ hr hs)

theorem two_readings (r s : ℝ) (hr : r ≠ 0) (hs : s ≠ 0) :
    Function.Injective (fun d : ℝ × ℝ => (d.1, observe r (-s) d)) := by
  intro d e same
  have pop := (Prod.mk.inj same).1
  have earlier := (Prod.mk.inj same).2
  apply Prod.ext pop
  rw [← recover r s hr hs d, ← recover r s hr hs e, pop, earlier]

/-- Current.w is scaled by abc, with (abc)^2 = 6400/21. -/
def terminal (t : ℝ) := Current.w t ^ 2 / (6400/21)

theorem turning (t : ℝ) : terminal (Real.pi-t) = terminal t := by
  simp [terminal, Current.w, Current.W, Real.sin_pi_sub, Real.cos_pi_sub]

theorem oriented (t : ℝ) :
    deriv terminal (Real.pi-t) = -deriv terminal t := by
  have velocity (x : ℝ) :
      HasDerivAt terminal (2 * Current.w x * (15/7 * Current.z x) / (6400/21)) x := by
    have h := (((Current.derivatives x).2.2.2.pow 2).div_const (6400/21))
    convert h using 1
    · rfl
    ring
  rw [(velocity _).deriv,(velocity t).deriv]
  simp only [Current.w,Current.z,Current.W,Current.Z,Real.sin_pi_sub,Real.cos_pi_sub]
  ring

theorem same_reading_opposite_rates {t : ℝ}
    (hit : Real.cos t ^ 2 = 5/8) (hc : 0 < Real.cos t) (hs : 0 < Real.sin t) :
    terminal t = 7/32 ∧ terminal (Real.pi-t) = 7/32 ∧
    0 < deriv terminal t ∧ deriv terminal (Real.pi-t) < 0 := by
  obtain ⟨_,_,_,value,positive,_⟩ := Current.onward hit hc hs
  change 0 < deriv terminal t at positive
  rw [turning, oriented]
  exact ⟨value,value,positive,neg_neg_of_pos positive⟩

/-! Calibration from a terminal return test. Here u is the real return
amplitude and i*v is the incoming amplitude. The one-neighbour equation
u' = -c*v is the physical hypothesis used in the analytical reduction. -/

theorem return_slope {u v : ℝ → ℝ} {c : ℝ}
    (du : ∀ s, HasDerivAt u (-c * v s) s) (x : ℝ) :
    deriv (fun s => u s ^ 2) x = -2*c*u x*v x := by
  change deriv (u ^ 2) x = _
  rw [((du x).pow 2).deriv]
  ring

theorem return_derivatives {u v : ℝ → ℝ} {c t l : ℝ}
    (du : ∀ s, HasDerivAt u (-c * v s) s) (dv : HasDerivAt v l t) :
    let B := fun s => u s ^ 2
    deriv B t = -2*c*u t*v t ∧
    deriv (deriv B) t = 2*c^2*v t^2 - 2*c*u t*l := by
  dsimp only
  have first : deriv (fun s => u s ^ 2) = fun s => -2*c*u s*v s := by
    exact funext (return_slope du)
  rw [first]
  refine ⟨rfl, ?_⟩
  change deriv ((fun y => -2 * c * u y) * v) t = _
  rw [(((du t).const_mul (-2*c)).mul dv).deriv]
  ring

theorem launch_calibration {u v : ℝ → ℝ} {c : ℝ}
    (du : ∀ s, HasDerivAt u (-c * v s) s) (dv : HasDerivAt v c 0)
    (hu : u 0 = 1) (hv : v 0 = 0) :
    -deriv (deriv (fun s => u s ^ 2)) 0 / 2 = c^2 := by
  rw [(return_derivatives du dv).2, hu, hv]
  ring

/-- Infer the squared incoming amplitude even at zeros of the return. -/
def incoming (κ B slope curvature : ℝ) : ℝ :=
  if B = 0 then curvature / (2*κ) else slope^2 / (4*κ*B)

theorem incoming_from_return {u v : ℝ → ℝ} {c t l : ℝ} (hc : c ≠ 0)
    (du : ∀ s, HasDerivAt u (-c * v s) s) (dv : HasDerivAt v l t) :
    let B := fun s => u s ^ 2
    incoming (c^2) (B t) (deriv B t) (deriv (deriv B) t) = v t ^ 2 := by
  dsimp only
  rw [(return_derivatives du dv).1, (return_derivatives du dv).2]
  unfold incoming
  by_cases hz : u t = 0
  · simp only [hz, zero_pow (by decide : 2 ≠ 0), ite_true]
    field_simp
    ring
  · rw [ite_eq_right (pow_ne_zero 2 hz)]
    field_simp
    ring

def baseline (q a b : ℝ) := (1-q)*a + q*b

/-- A finite test with two matched basis preparations at the same lag. -/
theorem matched_controls (u v : ℝ) (d : ℝ × ℝ) :
    observe u v d = 2*baseline d.1 (v^2) (u^2) - observe u (-v) d := by
  rw [reverse_sample]
  unfold baseline
  ring

/-- No coupling is an input to this decoder. The earlier occupation is
measured at minus the lag, on a separately prepared uninterrupted path. -/
def forecast (atTime atLag slope lagSlope earlier : ℝ) :=
  atTime + slope / lagSlope * (atLag - earlier)

theorem from_reference {u v : ℝ → ℝ} {c t d : ℝ}
    (du : ∀ s, HasDerivAt u (-c * v s) s)
    (probe : deriv (fun s => u s ^ 2) d ≠ 0) (data : ℝ × ℝ) :
    let B := fun s => u s ^ 2
    observe (u t) (v t) data =
      forecast (baseline data.1 (v t^2) (B t)) (baseline data.1 (v d^2) (B d))
        (deriv B t) (deriv B d) (observe (u d) (-v d) data) := by
  dsimp only
  have slope := return_slope du
  unfold forecast baseline observe
  rw [slope d] at probe
  rw [slope t, slope d, div_mul_eq_mul_div, ← sub_eq_iff_eq_add', eq_div_iff probe]
  ring

/-- Only one calibration curve, a lag and two occupation probabilities
appear in the decoder. There is no reference to a hidden edge or strength. -/
def byReturn (B : ℝ → ℝ) (q earlier d t : ℝ) :=
  let κ := -deriv (deriv B) 0 / 2
  let m := fun s => baseline q
    (incoming κ (B s) (deriv B s) (deriv (deriv B) s)) (B s)
  forecast (m t) (m d) (deriv B t) (deriv B d) earlier

theorem return_only {u v : ℝ → ℝ} {c d : ℝ}
    (hc : c ≠ 0) (du : ∀ s, HasDerivAt u (-c * v s) s)
    (dv : Differentiable ℝ v) (start : HasDerivAt v c 0)
    (hu : u 0 = 1) (hv : v 0 = 0) (probe : deriv (fun s => u s ^ 2) d ≠ 0)
    (data : ℝ × ℝ) (t : ℝ) :
    observe (u t) (v t) data =
      byReturn (fun s => u s ^ 2) data.1 (observe (u d) (-v d) data) d t := by
  unfold byReturn
  dsimp only
  rw [launch_calibration du start hu hv, incoming_from_return hc du (dv t).hasDerivAt,
    incoming_from_return hc du (dv d).hasDerivAt]
  exact from_reference du probe data


/-- Absolute errors of two matched reference probabilities, the present
weight and the earlier occupation. Estimates are probabilities. -/
theorem forecast_error {a b q l a' b' q' l' ε : ℝ}
    (ha : 0 ≤ a) (ha₁ : a ≤ 1) (hb : 0 ≤ b) (hb₁ : b ≤ 1)
    (hq : 0 ≤ q') (hq₁ : q' ≤ 1)
    (ea : |a' - a| ≤ ε) (eb : |b' - b| ≤ ε)
    (eq : |q' - q| ≤ ε) (el : |l' - l| ≤ ε) :
    |(2 * baseline q' a' b' - l') - (2 * baseline q a b - l)| ≤ 5*ε := by
  have mix : |(1-q')*(a'-a) + q'*(b'-b)| ≤ ε := by
    apply (abs_add_le _ _).trans
    rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr hq₁), abs_of_nonneg hq]
    exact (add_le_add (mul_le_mul_of_nonneg_left ea (sub_nonneg.mpr hq₁))
      (mul_le_mul_of_nonneg_left eb hq)).trans (by linarith)
  have weight : |(q'-q)*(b-a)| ≤ ε := by
    rw [abs_mul]
    have gap : |b-a| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
    exact (mul_le_of_le_one_right (abs_nonneg _) gap).trans eq
  unfold baseline
  apply abs_le.mpr
  constructor <;> linarith [abs_le.mp mix, abs_le.mp weight, abs_le.mp el]

/-- Two star centres with the same return amplitude cos(t) and the same
present and earlier occupation, evaluated at an angle of π/4. -/
theorem two_neighbours {x : ℝ} (hx : x^2 = 1/2) :
    observe x (-(x/2)) (1/2,0) = 5/16 ∧
    observe x (-(3*x/4)) (1/2,5/48) = 5/16 ∧
    observe x (x/2) (1/2,0) = 5/16 ∧
    observe x (3*x/4) (1/2,5/48) = 15/32 := by
  simp only [observe]
  refine ⟨?_, ?_, ?_, ?_⟩
  · linear_combination 5/8 * hx
  · linear_combination 5/8 * hx
  · linear_combination 5/8 * hx
  · linear_combination 15/16 * hx

end
end DistinctionsDynamics.Delivery
