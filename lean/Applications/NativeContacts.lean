import Applications.Conditions

/-! Native implementation of every finite word of the CfD contacts.
The fixed contribution to the preparation is counted. No route, outcome or
intermediate state is fed to the implementation as an oracle. -/
namespace DistinctionsDynamics.NativeContacts
open CfD.Network CfD.Network.Route DistinctionsCore Distinctions.BinaryStage
open NativeRecordTransfer
noncomputable section

abbrev Bias := Set.Ioo (0 : ℝ) 1
def fixed : X := (0,0,0,0,0)

theorem fixes (i : Edge) : hit fixed i = fixed := by
  cases i <;> decide

theorem moves (i : Edge) : ∃ x, hit x i ≠ x := by
  refine ⟨(0,1,2,1,0), ?_⟩
  cases i <;> decide

/-- Each contact is represented by its own permutation matrix. -/
def gate (i : Edge) : Mat X :=
  Matrix.of fun x y => if hit x i = y then 1 else 0

theorem flip (i : Edge) (x y : X) : hit x i = y ↔ hit y i = x :=
  ⟨fun h => h ▸ involution x i, fun h => h ▸ involution y i⟩

theorem left (i : Edge) (M : Mat X) (x y : X) :
    (gate i * M) x y = M (hit x i) y := by
  simp [Matrix.mul_apply, gate, ite_mul]

theorem right (i : Edge) (M : Mat X) (x y : X) :
    (M * gate i) x y = M x (hit y i) := by
  simp only [Matrix.mul_apply, gate, Matrix.of_apply, flip i _ y]
  simp [mul_ite]

theorem square (i : Edge) : gate i * gate i = 1 := by
  ext x y
  rw [left]
  simp [gate, involution, Matrix.one_apply]

theorem distinction (i : Edge) : IsDistinction (gate i) := by
  obtain ⟨x, h⟩ := moves i
  have unit : gate i x (hit x i) = 1 := by simp [gate]
  refine ⟨?_, square i, ?_, ?_⟩
  · ext a b
    rw [Matrix.conjTranspose_apply]
    simp only [gate, Matrix.of_apply, flip i b a]
    split <;> simp
  · intro e
    simp [e, h.symm] at unit
  · intro e
    simp [e, h.symm] at unit

def weights (r : Bias) (x y : X) : ℝ :=
  (if y = fixed then r.val else 0) + (if y = x then 1 - r.val else 0)

theorem nonnegative (r : Bias) (x y : X) : 0 ≤ weights r x y := by
  apply add_nonneg
  · split
    · exact r.property.1.le
    · exact le_rfl
  · split
    · exact sub_nonneg.mpr r.property.2.le
    · exact le_rfl

theorem total (r : Bias) (x : X) : ∑ y, weights r x y = 1 := by
  simp [weights, Finset.sum_add_distrib]

def encode (r : Bias) (x : X) : State X :=
  probabilityState (weights r x) (nonnegative r x) (total r x)

/-- Only two summands survive on a diagonal preparation. -/
theorem read (r : Bias) (x : X) (M : Mat X) :
    reading (encode r x) M = (r.val : ℂ) * M fixed fixed + (1-(r.val : ℂ)) * M x x := by
  simp [reading, encode, probabilityState, Matrix.trace, Matrix.diagonal_mul, weights,
    add_mul, apply_ite Complex.ofReal, ite_mul, Finset.sum_add_distrib]

theorem mean (r : Bias) (x : X) (i : Edge) (h : hit x i ≠ x) :
    likeness (encode r x) (gate i) = r.val := by
  rw [likeness, read]
  simp [gate, fixes, h]

theorem transport (r : Bias) (x : X) (i : Edge) :
    gate i * (encode r x).M * gate i = (encode r (hit x i)).M := by
  ext a b
  rw [right, left]
  have eq : hit a i = hit b i ↔ a = b := (show Function.Involutive (fun z => hit z i) from
    fun z => involution z i).injective.eq_iff
  simp only [encode, probabilityState, Matrix.diagonal_apply, eq, weights, flip i a fixed,
    flip i a x, fixes, show fixed = a ↔ a = fixed from eq_comm,
    show hit x i = a ↔ a = hit x i from eq_comm]

def drive (r : Bias) (ρ : State X) (i : Edge) : State X :=
  actState (StarAlgebra.adjoin ℂ ({gate i} : Set (Mat X))) ρ (reflectionExtent r.val)

theorem contact (r : Bias) (x : X) (i : Edge) :
    drive r (encode r x) i = encode r (hit x i) := by
  apply State.ext
  by_cases h : hit x i = x
  · have eq := transport r x i
    rw [h] at eq
    have commute : (encode r x).M * gate i = gate i * (encode r x).M := by
      calc
        _ = gate i * (encode r x).M * gate i * gate i := by rw [eq]
        _ = _ := by rw [Matrix.mul_assoc, square, Matrix.mul_one]
    have off : ¬ IsReader (StarAlgebra.adjoin ℂ ({gate i} : Set (Mat X))) (encode r x) := by
      rw [NativeActivation.binary_active_iff _ (distinction i)]
      exact fun p => p.2 commute
    rw [h]
    exact Classical.byContradiction (fun ne => off ⟨reflectionExtent r.val, ne⟩)
  · rw [drive, native_reflection_of_likeness (distinction i) _ r.property.1 r.property.2
      (mean r x i h)]
    exact transport r x i

/-- Every successive own density is computed on the state left by its predecessor. -/
theorem word_action (r : Bias) (x : X) (w : List Edge) :
    w.foldl (drive r) (encode r x) = encode r (run x w) := by
  induction w generalizing x with
  | nil => rfl
  | cons i w ih =>
    rw [List.foldl_cons, contact, ih]
    rfl

/-- The supplied reference component does not identify two assignments. -/
theorem faithful (r : Bias) : Function.Injective (encode r) := by
  intro x y eq
  by_contra h
  change x ≠ y at h
  let P := event (fun z : X => decide (z = x))
  have hx : P x x = 1 := by simp [P, event]
  have hy : P y y = 0 := by simp [P, event, h.symm]
  have same := congrArg (fun ρ => reading ρ P) eq
  change reading (encode r x) P = reading (encode r y) P at same
  rw [read, read, hx, hy, mul_one, mul_zero, add_zero] at same
  have zero : 1 - (r.val : ℂ) = 0 :=
    add_left_cancel (same.trans (add_zero _).symm)
  have one : 1 = r.val := by exact_mod_cast (sub_eq_zero.mp zero)
  exact r.property.2.ne one.symm

def receiver := event (fun x : X => decide (x.1 = 1))

theorem observed (r : Bias) (x : X) (i : Route) :
    reading ((word i).foldl (drive r) (encode r x)) receiver =
      if Conditions.receives i x then 1 - (r.val : ℂ) else 0 := by
  rw [word_action, read]
  have hz : fixed.1 ≠ 1 := by decide
  by_cases h : (run x (word i)).1 = 1 <;> simp [receiver, event, hz, Conditions.receives, next, h]

theorem native_common (r : Bias) (x : X) :
    reading ((word A).foldl (drive r) (encode r x)) receiver =
    reading ((word C).foldl (drive r) (encode r x)) receiver := by
  have same : Conditions.receives A x = Conditions.receives C x := by
    simp only [Conditions.receives, show (next A x).1 = (next C x).1 from all_AC x]
  rw [observed, observed, same]

theorem native_split (r : Bias) :
    reading ((word F).foldl (drive r) (encode r origin)) receiver = 0 ∧
    reading ((word G).foldl (drive r) (encode r origin)) receiver = 1 - (r.val : ℂ) ∧
    0 < reflectionExtent r.val := by
  rw [observed, observed]
  have f : Conditions.receives F origin = false := by decide
  have g : Conditions.receives G origin = true := by decide
  simp [f,g,reflectionExtent_pos r.property.1 r.property.2]

/-- The prediction knows the multiplicity of every contact. All other
data common to the two experiments may be built into the predictor. -/
def totals (i : Route) (j : Edge) : ℕ := (word i).count j

def result (r : Bias) (i : Route) :=
  reading ((word i).foldl (drive r) (encode r origin)) receiver

def worst (r : Bias) (predict : (Edge → ℕ) → ℂ) : ℝ :=
  max ‖predict (totals F) - result r F‖ ‖predict (totals G) - result r G‖

theorem equal_counts : totals F = totals G :=
  funext fun e => (counts F e).trans (counts G e).symm

theorem uniform_error (r : Bias) (predict : (Edge → ℕ) → ℂ) :
    (1 - r.val) / 2 ≤ worst r predict := by
  have ⟨f, g, _⟩ := native_split r
  unfold worst result
  rw [f, g, equal_counts, sub_zero]
  let z := predict (totals G)
  let gap : ℂ := 1 - (r.val : ℂ)
  have norm_gap : ‖gap‖ = 1 - r.val := by
    unfold gap
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (sub_pos.mpr r.property.2)]
  have bound : ‖gap‖ ≤ ‖z‖ + ‖z - gap‖ := by
    have h := norm_sub_le z (z - gap)
    rwa [sub_sub_cancel] at h
  change (1 - r.val) / 2 ≤ max ‖z‖ ‖z - gap‖
  linarith [le_max_left ‖z‖ ‖z - gap‖, le_max_right ‖z‖ ‖z - gap‖]

theorem midpoint_optimal (r : Bias) :
    worst r (fun _ => (((1 - r.val) / 2 : ℝ) : ℂ)) = (1 - r.val) / 2 := by
  have ⟨f, g, _⟩ := native_split r
  unfold worst result
  rw [f, g, sub_zero]
  have opposite : (((1 - r.val) / 2 : ℝ) : ℂ) - (1 - (r.val : ℂ)) =
      -(((1 - r.val) / 2 : ℝ) : ℂ) := by push_cast; ring
  rw [opposite, norm_neg, max_self, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (half_pos (sub_pos.mpr r.property.2))]

theorem no_exact_prediction (r : Bias) :
    ¬∃ predict : (Edge → ℕ) → ℂ, ∀ i, predict (totals i) = result r i := by
  rintro ⟨predict, h⟩
  have bound := uniform_error r predict
  simp only [worst, h, sub_self, norm_zero, max_self] at bound
  exact (half_pos (sub_pos.mpr r.property.2)).not_ge bound

end
end DistinctionsDynamics.NativeContacts
