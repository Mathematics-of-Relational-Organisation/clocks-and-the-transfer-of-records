import Applications.Routes.History

/-! Native dynamics on a pooled preparation. Each invocation of drive
recomputes its generator from the incoming state. The pair rule below is
proved from the matrix acts before being used for finite calculations. -/
namespace Pooled
open CfD.Network CfD.Network.Route CfD.History
open DistinctionsCore DistinctionsDynamics DistinctionsDynamics.NativeContacts
open DistinctionsDynamics.NativeRecordTransfer
open scoped ComplexOrder MatrixOrder
noncomputable section

def half (ρ σ : State X) : State X where
  M := (↑(1/2 : ℝ) : ℂ) • (ρ.M + σ.M)
  posSemidef := (ρ.posSemidef.add σ.posSemidef).smul (Complex.zero_le_real.mpr (by norm_num))
  trace_one := by rw [Matrix.trace_smul, Matrix.trace_add, ρ.trace_one, σ.trace_one]
                  norm_num

theorem half_read (ρ σ : State X) (g : Mat X) :
    reading (half ρ σ) g = (reading ρ g + reading σ g) / 2 := by
  simp only [reading, half, Matrix.smul_mul, Matrix.trace_smul, Matrix.add_mul,
    Matrix.trace_add, smul_eq_mul, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat]
  ring

theorem half_mean (ρ σ : State X) (g : Mat X) :
    likeness (half ρ σ) g = (likeness ρ g + likeness σ g) / 2 := by
  unfold likeness
  rw [half_read]
  simp [div_eq_mul_inv]

theorem act_sum (N : StarSubalgebra ℂ (Mat X)) (ρ : State X) (s t : ℝ) :
    actState N ρ (s+t) = actState N (actState N ρ t) s := by
  have h : actU N (actState N ρ t) s = actU N ρ s := by
    unfold actU DistinctionsCore.slope
    rw [ownDensity_actState]
  apply State.ext
  rw [actState_M, actU_add, actState_M, h, actState_M, star_mul]
  simp only [Matrix.mul_assoc]

/-- Two successive native reflections at the actual mean undo one another. -/
theorem full_turn (ρ : State X) (i : Edge) {m : ℝ} (a : 0 < m) (b : m < 1)
    (e : likeness ρ (gate i) = m) :
    actState (StarAlgebra.adjoin ℂ ({gate i} : Set (Mat X))) ρ
      (reflectionExtent m + reflectionExtent m) = ρ := by
  let N := StarAlgebra.adjoin ℂ ({gate i} : Set (Mat X))
  have e' : likeness (actState N ρ (reflectionExtent m)) (gate i) = m := by
    unfold likeness
    rw [reading_actState _ (StarAlgebra.subset_adjoin ℂ _ (Set.mem_singleton (gate i)))]
    exact e
  rw [act_sum]
  apply State.ext
  rw [native_reflection_of_likeness (distinction i) _ a b e',
      native_reflection_of_likeness (distinction i) _ a b e,
      ← Matrix.mul_assoc, ← Matrix.mul_assoc, square, Matrix.one_mul,
      Matrix.mul_assoc, square, Matrix.mul_one]

theorem immobile (ρ : State X) (i : Edge) (e : gate i * ρ.M * gate i = ρ.M)
    (r : Bias) : drive r ρ i = ρ := by
  have comm : ρ.M * gate i = gate i * ρ.M := by
    calc
      _ = gate i * ρ.M * gate i * gate i := by rw [e]
      _ = _ := by rw [Matrix.mul_assoc, square, Matrix.mul_one]
  have off : ¬ IsReader (StarAlgebra.adjoin ℂ ({gate i} : Set (Mat X))) ρ := by
    rw [NativeActivation.binary_active_iff _ (distinction i)]
    exact fun h => h.2 comm
  apply State.ext
  exact Classical.byContradiction (fun ne => off ⟨reflectionExtent r.val,ne⟩)

def bias : Bias :=
  ⟨Real.sqrt 2 - 1, by
    constructor
    · linarith [show (1 : ℝ) < Real.sqrt 2 from (Real.lt_sqrt (by norm_num)).mpr (by norm_num)]
    · linarith [show Real.sqrt 2 < 2 from (Real.sqrt_lt (by norm_num) (by norm_num)).mpr (by norm_num)]⟩

def mid : ℝ := (1 + bias.val) / 2

theorem extent_twice : reflectionExtent bias.val = reflectionExtent mid + reflectionExtent mid := by
  have a := bias.property.1
  have b := bias.property.2
  have u : bias.val ^ 2 + 2 * bias.val = 1 := by
    change (Real.sqrt 2 - 1) ^ 2 + 2 * (Real.sqrt 2 - 1) = 1
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  have denom : 1 - bias.val ≠ 0 := by linarith
  have den : 1 - mid ≠ 0 := by unfold mid; linarith
  have ratio : (1+mid)/(1-mid) = ((1+bias.val)/(1-bias.val))^2 := by
    rw [div_pow, div_eq_div_iff den (pow_ne_zero _ denom)]
    unfold mid
    linear_combination (-1 + bias.val) * u
  unfold reflectionExtent
  rw [ratio, Real.log_pow]
  push_cast
  ring

abbrev Labels := X × X
def pool (z : Labels) : State X := half (encode bias z.1) (encode bias z.2)

def push (z : Labels) (i : Edge) : Labels := (hit z.1 i,hit z.2 i)
def step (z : Labels) (i : Edge) : Labels :=
  if hit z.1 i = z.1 ∨ hit z.2 i = z.2 then z else push z i

theorem move_both (z : Labels) (i : Edge) :
    gate i * (pool z).M * gate i = (pool (push z i)).M := by
  simp only [pool, half, push, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add,
    Matrix.add_mul, transport]

theorem frozen (z : Labels) (i : Edge) (h : likeness (pool z) (gate i) = mid) :
    drive bias (pool z) i = pool z := by
  rw [drive, extent_twice]
  apply full_turn _ _ _ _ h
  · unfold mid
    linarith [bias.property.1]
  · unfold mid
    linarith [bias.property.2]

theorem pair_contact (z : Labels) (i : Edge) :
    drive bias (pool z) i = pool (step z i) := by
  have m : likeness (pool z) (gate i) =
      ((if hit z.1 i = z.1 then 1 else bias.val) +
        (if hit z.2 i = z.2 then 1 else bias.val)) / 2 := by
    rw [pool, half_mean, DistinctionsDynamics.ReceivingTests.binary_mean, DistinctionsDynamics.ReceivingTests.binary_mean]
  by_cases a : hit z.1 i = z.1 <;> by_cases b : hit z.2 i = z.2 <;>
    simp [step, a, b] at m ⊢
  · apply immobile
    rw [move_both]
    simp [push, a, b]
  · exact frozen z i m
  · apply frozen
    rw [m, add_comm]
    rfl
  · apply State.ext
    have r : likeness (pool z) (gate i) = bias.val := by linarith
    rw [drive, native_reflection_of_likeness (distinction i) _ bias.property.1 bias.property.2 r,
      move_both]

theorem pair_action (z : Labels) (w : List Edge) :
    w.foldl (drive bias) (pool z) = pool (w.foldl step z) := by
  induction w generalizing z with
  | nil => rfl
  | cons i w ih => rw [List.foldl_cons, pair_contact, ih, List.foldl_cons]

end
end Pooled
