import DistinctionsDynamics.AutonomousProgram
import MroClocks.ConditionalClock

/-! # Coherent controller histories and retention windows

The matrix history is constructed from amplitudes and unitary prefixes. Its
unread data marginal and clock-window readings are derived explicitly. The
fixed-native Fourier compiler that supplies these amplitudes is not assumed
formalized by these interface theorems.
-/

namespace DistinctionsDynamics.ControllerWindow
open Matrix DistinctionsCore
open scoped BigOperators ComplexOrder MatrixOrder Kronecker
noncomputable section

variable {L D : Type*} [Fintype L] [DecidableEq L] [Fintype D] [DecidableEq D]

def historyEmbedding (a : L → ℂ) (U : L → Mat D) : Matrix (L × D) D ℂ :=
  fun x j => a x.1 * U x.1 x.2 j

omit [DecidableEq L] in
theorem historyEmbedding_gram (a : L → ℂ) (U : L → Mat D) :
    (historyEmbedding a U)ᴴ * historyEmbedding a U =
      ∑ l, (Complex.normSq (a l) : ℂ) • ((U l)ᴴ * U l) := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, historyEmbedding,
    Fintype.sum_prod_type, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    Complex.normSq_eq_conj_mul_self, star_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro l _
  apply Finset.sum_congr rfl
  intro k _
  simp only [Complex.star_def]
  ring

omit [DecidableEq L] in
theorem historyEmbedding_isometry (a : L → ℂ) (U : L → Mat D)
    (ha : ∑ l, Complex.normSq (a l) = 1) (hU : ∀ l, (U l)ᴴ * U l = 1) :
    (historyEmbedding a U)ᴴ * historyEmbedding a U = 1 := by
  rw [historyEmbedding_gram]
  simp only [hU, ← Finset.sum_smul]
  have hsum : ∑ l, (Complex.normSq (a l) : ℂ) = 1 := by exact_mod_cast ha
  rw [hsum, one_smul]

def historyState (a : L → ℂ) (U : L → Mat D)
    (ha : ∑ l, Complex.normSq (a l) = 1) (hU : ∀ l, (U l)ᴴ * U l = 1)
    (ρ : State D) : State (L × D) :=
  AutonomousProgram.embeddedState (historyEmbedding a U)
    (historyEmbedding_isometry a U ha hU) ρ

omit [Fintype L] [DecidableEq L] in
theorem history_matrix_entry (a : L → ℂ) (U : L → Mat D) (ρ : Mat D)
    (l m : L) (i j : D) :
    (historyEmbedding a U * ρ * (historyEmbedding a U)ᴴ) (l,i) (m,j) =
      (a l * star (a m)) * (U l * ρ * (U m)ᴴ) i j := by
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, historyEmbedding,
    star_mul, Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro q _
  ring

/-- Tracing the controller yields a mixture; this is a derived partial trace,
not a replacement of the complete coherent history by a classical mixture. -/
theorem history_data_marginal (a : L → ℂ) (U : L → Mat D) (ρ : Mat D) :
    ptraceLeft (historyEmbedding a U * ρ * (historyEmbedding a U)ᴴ) =
      ∑ l, (Complex.normSq (a l) : ℂ) • (U l * ρ * (U l)ᴴ) := by
  ext i j
  simp only [ptraceLeft_apply, history_matrix_entry, Matrix.sum_apply,
    Matrix.smul_apply, smul_eq_mul, ← Complex.mul_conj]
  rfl

def windowEffect (good : Finset L) : Mat L :=
  Matrix.diagonal (fun l => if l ∈ good then 1 else 0)

theorem windowEffect_isProj (good : Finset L) : IsProj (windowEffect good) := by
  constructor
  · ext l m
    by_cases h : l = m
    · subst m
      simp [windowEffect, Matrix.conjTranspose_apply]
    · simp [windowEffect, Matrix.conjTranspose_apply, h, Ne.symm h]
  · rw [windowEffect, Matrix.diagonal_mul_diagonal]
    congr 1
    funext l
    split_ifs <;> simp

/-- A clock-window joint query has exactly the weighted prefix numerators. -/
theorem history_window_numerator (a : L → ℂ) (U : L → Mat D) (ρ E : Mat D)
    (good : Finset L) :
    ((historyEmbedding a U * ρ * (historyEmbedding a U)ᴴ) *
      (windowEffect good ⊗ₖ E)).trace =
      ∑ l ∈ good, (Complex.normSq (a l) : ℂ) *
        ((U l * ρ * (U l)ᴴ) * E).trace := by
  have ht (R : Mat (L × D)) :
      (R * (windowEffect good ⊗ₖ E)).trace =
        ∑ l ∈ good, ∑ i, ∑ j, R (l,i) (l,j) * E j i := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fintype.sum_prod_type,
      Matrix.kroneckerMap_apply, windowEffect, Matrix.diagonal_apply,
      ite_mul, zero_mul, mul_ite, mul_zero, Finset.sum_ite_irrel,
      Finset.sum_const_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    simp
  rw [ht]
  simp_rw [history_matrix_entry]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply,
    ← Complex.mul_conj, Finset.mul_sum, Finset.sum_mul, Complex.star_def]
  apply Finset.sum_congr rfl
  intro l _
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro q _
  ring

theorem history_unread_reading (a : L → ℂ) (U : L → Mat D) (ρ E : Mat D) :
    ((ptraceLeft (historyEmbedding a U * ρ * (historyEmbedding a U)ᴴ) * E).trace).re =
      ∑ l, Complex.normSq (a l) * ((U l * ρ * (U l)ᴴ * E).trace).re := by
  rw [history_data_marginal]
  simp [Matrix.sum_mul, Matrix.trace_sum, Matrix.trace_smul]

theorem history_window_weight (a : L → ℂ) (U : L → Mat D) (ρ : State D)
    (hU : ∀ l, (U l)ᴴ * U l = 1) (good : Finset L) :
    ((historyEmbedding a U * ρ.M * (historyEmbedding a U)ᴴ) *
      (windowEffect good ⊗ₖ (1 : Mat D))).trace =
      ((∑ l ∈ good, Complex.normSq (a l) : ℝ) : ℂ) := by
  rw [history_window_numerator]
  simp only [Matrix.trace_mul_cycle, hU, Matrix.one_mul, ρ.trace_one, mul_one]
  push_cast
  rfl

theorem prefix_effect_bounds (ρ : State D) (U : Mat D) (hU : Uᴴ * U = 1)
    (E : Mat D) (hE : E.PosSemidef) (hEc : (1-E).PosSemidef) :
    0 ≤ ((U * ρ.M * Uᴴ * E).trace).re ∧
      ((U * ρ.M * Uᴴ * E).trace).re ≤ 1 := by
  have hp : (U * ρ.M * Uᴴ).PosSemidef := ρ.posSemidef.mul_mul_conjTranspose_same U
  have hn := (Complex.nonneg_iff.mp (trace_mul_nonneg hp hE)).1
  have hc := (Complex.nonneg_iff.mp (trace_mul_nonneg hp hEc)).1
  have ht : (U * ρ.M * Uᴴ).trace = 1 := by
    rw [Matrix.trace_mul_cycle, hU, Matrix.one_mul, ρ.trace_one]
  simp only [Matrix.mul_sub, Matrix.mul_one, Matrix.trace_sub, ht,
    Complex.sub_re, Complex.one_re] at hc
  exact ⟨hn, by linarith⟩

section Scalar
omit [Fintype D] [DecidableEq D]

def outsideMass (w : L → ℝ) (good : Finset L) : ℝ :=
  ∑ l, if l ∈ good then 0 else w l

theorem outsideMass_nonneg (w : L → ℝ) (good : Finset L) (hw : ∀ l, 0 ≤ w l) :
    0 ≤ outsideMass w good := by
  apply Finset.sum_nonneg
  intro l _
  split_ifs
  · exact le_rfl
  · exact hw l

theorem outsideMass_le_one (w : L → ℝ) (good : Finset L)
    (hw : ∀ l, 0 ≤ w l) (hsum : ∑ l, w l = 1) : outsideMass w good ≤ 1 := by
  rw [outsideMass, ← hsum]
  apply Finset.sum_le_sum
  intro l _
  split_ifs <;> simp [hw l]

/-- An unread effect error is bounded by controller mass outside the prefixes
where that same effect already has the required value. -/
theorem unread_effect_error (w f : L → ℝ) (good : Finset L) (c : ℝ)
    (hw : ∀ l, 0 ≤ w l) (hsum : ∑ l, w l = 1)
    (hf : ∀ l, 0 ≤ f l ∧ f l ≤ 1) (hc : 0 ≤ c ∧ c ≤ 1)
    (hgood : ∀ l ∈ good, f l = c) :
    |(∑ l, w l * f l) - c| ≤ outsideMass w good := by
  have hsplit : (∑ l, w l * f l) - c = ∑ l, w l * (f l-c) := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hsum, one_mul]
  rw [hsplit]
  calc
    |∑ l, w l * (f l-c)| ≤ ∑ l, |w l * (f l-c)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ outsideMass w good := by
      apply Finset.sum_le_sum
      intro l _
      by_cases h : l ∈ good
      · simp [h, hgood l h]
      · simp only [h, ite_false, abs_mul, abs_of_nonneg (hw l)]
        have habs : |f l-c| ≤ 1 := abs_le.mpr ⟨by linarith [(hf l).1], by linarith [(hf l).2]⟩
        simpa using mul_le_mul_of_nonneg_left habs (hw l)

omit [Fintype L] [DecidableEq L] in
theorem conditioned_common_reading (w f : L → ℝ) (good : Finset L) (c : ℝ)
    (hgood : ∀ l ∈ good, f l = c) (hmass : ∑ l ∈ good, w l ≠ 0) :
    (∑ l ∈ good, w l * f l) / (∑ l ∈ good, w l) = c := by
  have h : (∑ l ∈ good, w l * f l) = (∑ l ∈ good, w l) * c := by
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro l hl
    rw [hgood l hl]
  rw [h]
  exact mul_div_cancel_left₀ c hmass

end Scalar

/-- The effect envelope applies to the actual constructed positive mixed
history state; branch probabilities are derived from positive effects. -/
theorem history_unread_effect_error (a : L → ℂ) (U : L → Mat D)
    (ha : ∑ l, Complex.normSq (a l) = 1) (hU : ∀ l, (U l)ᴴ * U l = 1)
    (ρ : State D) (E : Mat D) (hE : E.PosSemidef) (hEc : (1-E).PosSemidef)
    (good : Finset L) (c : ℝ) (hc : 0 ≤ c ∧ c ≤ 1)
    (hgood : ∀ l ∈ good, ((U l * ρ.M * (U l)ᴴ * E).trace).re = c) :
    |((ptraceLeft (historyState a U ha hU ρ).M * E).trace).re - c| ≤
      outsideMass (fun l => Complex.normSq (a l)) good := by
  change |((ptraceLeft (historyEmbedding a U * ρ.M * (historyEmbedding a U)ᴴ) * E).trace).re-c| ≤ _
  rw [history_unread_reading]
  exact unread_effect_error _ _ good c (fun l => Complex.normSq_nonneg (a l)) ha
    (fun l => prefix_effect_bounds ρ (U l) (hU l) E hE hEc) hc hgood

/-- Conditioning on a positive-weight safe clock window gives the exact
common effect value, even though the full unread marginal generally differs. -/
theorem history_safe_window_reading (a : L → ℂ) (U : L → Mat D)
    (ha : ∑ l, Complex.normSq (a l) = 1) (hU : ∀ l, (U l)ᴴ * U l = 1)
    (ρ : State D) (E : Mat D) (good : Finset L) (c : ℝ)
    (hgood : ∀ l ∈ good, ((U l * ρ.M * (U l)ᴴ * E).trace).re = c)
    (hmass : 0 < ∑ l ∈ good, Complex.normSq (a l)) :
    (((historyState a U ha hU ρ).M * (windowEffect good ⊗ₖ E)).trace).re /
      (((historyState a U ha hU ρ).M * (windowEffect good ⊗ₖ (1 : Mat D))).trace).re = c := by
  change (((historyEmbedding a U * ρ.M * (historyEmbedding a U)ᴴ) *
    (windowEffect good ⊗ₖ E)).trace).re /
      (((historyEmbedding a U * ρ.M * (historyEmbedding a U)ᴴ) *
        (windowEffect good ⊗ₖ (1 : Mat D))).trace).re = c
  rw [history_window_numerator, history_window_weight a U ρ hU good]
  simpa using conditioned_common_reading (fun l => Complex.normSq (a l))
    (fun l => ((U l * ρ.M * (U l)ᴴ * E).trace).re) good c hgood (ne_of_gt hmass)

end
end DistinctionsDynamics.ControllerWindow
