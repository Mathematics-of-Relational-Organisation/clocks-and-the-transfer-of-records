import Applications.Routes.Pooling
import DistinctionsCore.Holevo

/-! Exact transport of a distribution. At fixed extent this holds for
synchronised supports. A separate policy recalibrates to the incoming mean,
with access to that scalar explicitly required, for arbitrary supports. -/
namespace Calibrated
open CfD.Network DistinctionsCore DistinctionsDynamics.NativeContacts
open DistinctionsDynamics.NativeRecordTransfer
noncomputable section
variable {I : Type} [Fintype I] (r : Bias) (p : I → ℝ)
  (pos : ∀ i, 0 < p i) (mass : ∑ i, p i = 1)

def mixture (x : I → X) : State X :=
  State.mixture Finset.univ p (fun i => encode r (x i)) (fun i _ => pos i) mass

def move (h : Edge) (x : I → X) := fun i => hit (x i) h

theorem conjugate (x : I → X) (h : Edge) :
    gate h * (mixture r p pos mass x).M * gate h = (mixture r p pos mass (move h x)).M := by
  simp only [mixture, State.mixture, move, Matrix.mul_sum, Matrix.sum_mul,
    Matrix.mul_smul, Matrix.smul_mul, transport]

theorem read_mix (x : I → X) (g : Mat X) :
    reading (mixture r p pos mass x) g = ∑ i, (p i : ℂ) * reading (encode r (x i)) g := by
  simp only [mixture, State.mixture, reading, Matrix.sum_mul, Matrix.smul_mul,
    Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul]

theorem mean_mix (x : I → X) (h : Edge) :
    likeness (mixture r p pos mass x) (gate h) =
      ∑ i, p i * (if hit (x i) h = x i then 1 else r.val) := by
  unfold likeness
  rw [read_mix, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  exact congrArg (fun u => p i * u) (DistinctionsDynamics.ReceivingTests.binary_mean r (x i) h)

theorem fixed_mix (x : I → X) (h : Edge) (hx : ∀ i, hit (x i) h = x i)
    (s : Bias) :
    drive s (mixture r p pos mass x) h = mixture r p pos mass (move h x) := by
  have eq : move h x = x := funext hx
  rw [eq]
  apply Pooled.immobile
  rw [conjugate,eq]

theorem sync_step (x : I → X) (h : Edge)
    (hs : (∀ i, hit (x i) h = x i) ∨ (∀ i, hit (x i) h ≠ x i)) :
    drive r (mixture r p pos mass x) h = mixture r p pos mass (move h x) := by
  rcases hs with a|a
  · exact fixed_mix r p pos mass x h a r
  have mean : likeness (mixture r p pos mass x) (gate h) = r.val := by
    rw [mean_mix]
    simp only [a, ite_false, ← Finset.sum_mul, mass, one_mul]
  apply State.ext
  rw [drive, native_reflection_of_likeness (distinction h) _ r.property.1 r.property.2 mean,
    conjugate]

def synchronous (x : I → X) (w : List Edge) :=
  ∀ u h v, w = u ++ h :: v →
    (∀ i, hit (run (x i) u) h = run (x i) u) ∨ (∀ i, hit (run (x i) u) h ≠ run (x i) u)

theorem original (x : I → X) (w : List Edge) (hs : synchronous x w) :
    w.foldl (drive r) (mixture r p pos mass x) =
    mixture r p pos mass (fun i => run (x i) w) := by
  induction w generalizing x with
  | nil => rfl
  | cons h w ih =>
    rw [List.foldl_cons, sync_step r p pos mass x h (hs [] h w rfl)]
    exact ih (move h x) (fun u a v e => hs (h::u) a v (congrArg (List.cons h) e))

/-- The alternative extent uses the state and gate alone. The fallback is
used when the mean is one, in which case the state is already stationary. -/
def calibrated (ρ : State X) (h : Edge) : State X :=
  let m := likeness ρ (gate h)
  if a : m ∈ Set.Ioo (0 : ℝ) 1 then drive ⟨m,a⟩ ρ h else drive r ρ h

theorem calibrated_action (ρ : State X) (h : Edge)
    (hm : likeness ρ (gate h) ∈ Set.Ioo (0:ℝ) 1) :
    (calibrated r ρ h).M = gate h * ρ.M * gate h := by
  have useMean (m : ℝ) (ok : m ∈ Set.Ioo (0:ℝ) 1) (eq : likeness ρ (gate h) = m) :
      (drive ⟨m,ok⟩ ρ h).M = gate h * ρ.M * gate h :=
    native_reflection_of_likeness (distinction h) ρ ok.1 ok.2 eq
  unfold calibrated
  dsimp only
  rw [dite_eq_left hm]
  exact useMean _ hm rfl

theorem calibrated_step (x : I → X) (h : Edge) :
    calibrated r (mixture r p pos mass x) h = mixture r p pos mass (move h x) := by
  by_cases hx : ∀ i, hit (x i) h = x i
  · unfold calibrated
    dsimp only
    split <;> apply fixed_mix r p pos mass x h hx
  push Not at hx
  obtain ⟨j,hj⟩ := hx
  have hm : likeness (mixture r p pos mass x) (gate h) ∈ Set.Ioo (0:ℝ) 1 := by
    rw [mean_mix]
    constructor
    · apply Finset.sum_pos _ ⟨j, Finset.mem_univ _⟩
      intro i _
      apply mul_pos (pos i)
      split
      · exact one_pos
      · exact r.property.1
    · refine lt_of_lt_of_eq (Finset.sum_lt_sum ?_ ?_) mass
      · intro i _
        split
        · exact (mul_one _).le
        exact mul_le_of_le_one_right (pos i).le r.property.2.le
      refine ⟨j, Finset.mem_univ _, ?_⟩
      rw [ite_eq_right hj]
      exact mul_lt_of_lt_one_right (pos j) r.property.2
  apply State.ext
  rw [calibrated_action r _ _ hm, conjugate]

/-- All finite words and all finite probability laws, with zero weights omitted. -/
theorem transport_all (x : I → X) (w : List Edge) :
    w.foldl (calibrated r) (mixture r p pos mass x) =
    mixture r p pos mass (fun i => run (x i) w) := by
  induction w generalizing x with
  | nil => rfl
  | cons h w ih =>
    rw [List.foldl_cons, calibrated_step]
    exact ih (move h x)

end
end Calibrated
