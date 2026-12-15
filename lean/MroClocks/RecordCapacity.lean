import MroClocks.ControllerWindow

/-! # Finite decoding capacity for quantum record carriers

Each label is encoded by an actual positive trace-one state. A complete POVM
supplies its decoding effects. The capacity bounds are derived from these
matrices and do not assume mutually orthogonal or pure code states.
-/

namespace DistinctionsDynamics.RecordCapacity
open Matrix DistinctionsCore
open scoped BigOperators ComplexOrder MatrixOrder
noncomputable section

variable {D H : Type*} [Fintype D] [DecidableEq D] [Fintype H] [DecidableEq H]

theorem state_complement_posSemidef (ρ : State D) : (1 - ρ.M).PosSemidef := by
  have hρ : IsSelfAdjoint ρ.M := ρ.isHermitian.isSelfAdjoint
  have hspec : ∀ x ∈ spectrum ℝ ρ.M, x ≤ 1 := by
    intro x hx
    rw [ρ.isHermitian.spectrum_real_eq_range_eigenvalues] at hx
    obtain ⟨i, rfl⟩ := hx
    exact eigenvalue_le_one ρ i
  have hpos : (cfc (fun x : ℝ => 1-x) ρ.M).PosSemidef := by
    exact (cfc_nonneg fun x hx => sub_nonneg.mpr (hspec x hx)).posSemidef
  have heq : cfc (fun x : ℝ => 1-x) ρ.M = 1 - ρ.M := by
    rw [cfc_sub (fun _ : ℝ => 1) (fun x : ℝ => x) ρ.M,
      cfc_const 1 ρ.M, cfc_id' ℝ ρ.M,
      Algebra.algebraMap_eq_smul_one]
    simp
  rwa [heq] at hpos

/-- A positive state's reading of a positive decoding effect cannot exceed
the effect's ordinary matrix trace. The density upper bound is proved. -/
theorem state_effect_le_trace (ρ : State D) (E : Mat D) (hE : E.PosSemidef) :
    ((ρ.M * E).trace).re ≤ E.trace.re := by
  have h := (Complex.nonneg_iff.mp
    (trace_mul_nonneg (state_complement_posSemidef ρ) hE)).1
  simp only [Matrix.sub_mul, Matrix.one_mul, Matrix.trace_sub, Complex.sub_re] at h
  linarith

theorem povm_complement_posSemidef (E : H → Mat D)
    (hE : ∀ h, (E h).PosSemidef) (hsum : ∑ h, E h = 1) (h : H) :
    (1 - E h).PosSemidef := by
  have heq : (∑ k ∈ Finset.univ.erase h, E k) = 1 - E h := by
    rw [Finset.sum_erase_eq_sub (Finset.mem_univ h), hsum]
  rw [← heq]
  exact Matrix.posSemidef_sum _ fun k _ => hE k

def decodingReading (ρ : H → State D) (E : H → Mat D) (h : H) : ℝ :=
  (((ρ h).M * E h).trace).re

def decodingSuccess (p : H → ℝ) (ρ : H → State D) (E : H → Mat D) : ℝ :=
  ∑ h, p h * decodingReading ρ E h

theorem decodingReading_bounds (ρ : H → State D) (E : H → Mat D)
    (hE : ∀ h, (E h).PosSemidef) (hsum : ∑ h, E h = 1) (h : H) :
    0 ≤ decodingReading ρ E h ∧ decodingReading ρ E h ≤ 1 := by
  simpa [decodingReading] using ControllerWindow.prefix_effect_bounds
    (ρ h) (1 : Mat D) (by simp) (E h) (hE h)
    (povm_complement_posSemidef E hE hsum h)

theorem decodingSuccess_bounds (p : H → ℝ) (ρ : H → State D) (E : H → Mat D)
    (hE : ∀ h, (E h).PosSemidef) (hsum : ∑ h, E h = 1)
    (hp : ∀ h, 0 ≤ p h) (hpnorm : ∑ h, p h = 1) :
    0 ≤ decodingSuccess p ρ E ∧ decodingSuccess p ρ E ≤ 1 := by
  constructor
  · exact Finset.sum_nonneg fun h _ =>
      mul_nonneg (hp h) (decodingReading_bounds ρ E hE hsum h).1
  · calc
      decodingSuccess p ρ E ≤ ∑ h, p h * 1 :=
        Finset.sum_le_sum fun h _ => mul_le_mul_of_nonneg_left
          (decodingReading_bounds ρ E hE hsum h).2 (hp h)
      _ = 1 := by simpa using hpnorm

omit [DecidableEq H] in
/-- The sum of the correct-label response probabilities consumes at most the
dimension of the whole carrier accessible to the decoder. -/
theorem total_decoding_reading_le_dimension (ρ : H → State D) (E : H → Mat D)
    (hE : ∀ h, (E h).PosSemidef) (hsum : ∑ h, E h = 1) :
    ∑ h, decodingReading ρ E h ≤ (Fintype.card D : ℝ) := by
  calc
    ∑ h, decodingReading ρ E h ≤ ∑ h, (E h).trace.re := by
      exact Finset.sum_le_sum fun h _ => state_effect_le_trace (ρ h) (E h) (hE h)
    _ = ((∑ h, E h).trace).re := by simp [Matrix.trace_sum]
    _ = (Fintype.card D : ℝ) := by simp [hsum]

/-- Arbitrary nonorthogonal mixed encodings and arbitrary decoding POVMs obey
the maximum-prior capacity bound. -/
theorem decodingSuccess_le_maxPrior_dimension (p : H → ℝ) (ρ : H → State D)
    (E : H → Mat D) (hE : ∀ h, (E h).PosSemidef) (hsum : ∑ h, E h = 1)
    (q : ℝ) (hq : 0 ≤ q) (hp : ∀ h, p h ≤ q) :
    decodingSuccess p ρ E ≤ q * (Fintype.card D : ℝ) := by
  calc
    decodingSuccess p ρ E ≤ ∑ h, q * decodingReading ρ E h := by
      exact Finset.sum_le_sum fun h _ => mul_le_mul_of_nonneg_right (hp h)
        (decodingReading_bounds ρ E hE hsum h).1
    _ = q * ∑ h, decodingReading ρ E h := by rw [Finset.mul_sum]
    _ ≤ q * (Fintype.card D : ℝ) :=
      mul_le_mul_of_nonneg_left (total_decoding_reading_le_dimension ρ E hE hsum) hq

theorem approximate_decoding_capacity (p : H → ℝ) (ρ : H → State D)
    (E : H → Mat D) (hE : ∀ h, (E h).PosSemidef) (hsum : ∑ h, E h = 1)
    (q δ : ℝ) (hq : 0 ≤ q) (hp : ∀ h, p h ≤ q)
    (haccuracy : 1 - δ ≤ decodingSuccess p ρ E) :
    1 - δ ≤ q * (Fintype.card D : ℝ) :=
  haccuracy.trans (decodingSuccess_le_maxPrior_dimension p ρ E hE hsum q hq hp)

/-- A supplied maximum-history-probability bound immediately gives an
exponential finite-carrier requirement. Deriving that history law is separate. -/
theorem sequence_decoding_capacity (p : H → ℝ) (ρ : H → State D)
    (E : H → Mat D) (hE : ∀ h, (E h).PosSemidef) (hsum : ∑ h, E h = 1)
    (q δ : ℝ) (N : ℕ) (hq : 0 ≤ q) (hp : ∀ h, p h ≤ q^N)
    (haccuracy : 1 - δ ≤ decodingSuccess p ρ E) :
    1 - δ ≤ q^N * (Fintype.card D : ℝ) :=
  approximate_decoding_capacity p ρ E hE hsum (q^N) δ (pow_nonneg hq N) hp haccuracy

/-- With positive priors, average success one forces every correct-label
response to be one; this is not assumed as an orthogonality condition. -/
theorem perfect_decoding_each (p : H → ℝ) (ρ : H → State D) (E : H → Mat D)
    (hE : ∀ h, (E h).PosSemidef) (hsum : ∑ h, E h = 1)
    (hp : ∀ h, 0 < p h) (hpnorm : ∑ h, p h = 1)
    (hsuccess : decodingSuccess p ρ E = 1) (h : H) :
    decodingReading ρ E h = 1 := by
  have hnonneg : ∀ k, 0 ≤ p k * (1 - decodingReading ρ E k) := fun k =>
    mul_nonneg (hp k).le (sub_nonneg.mpr (decodingReading_bounds ρ E hE hsum k).2)
  have hz : ∑ k, p k * (1 - decodingReading ρ E k) = 0 := by
    simp only [mul_sub, mul_one, Finset.sum_sub_distrib]
    rw [hpnorm]
    change 1 - decodingSuccess p ρ E = 0
    rw [hsuccess, sub_self]
  have heach := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => hnonneg k)).mp hz h
    (Finset.mem_univ h)
  have hgap : 1 - decodingReading ρ E h = 0 :=
    (mul_eq_zero.mp heach).resolve_left (ne_of_gt (hp h))
  linarith

/-- Every positive-probability label must fit in the retained carrier if all
labels can be decoded perfectly. Pure, orthogonal encoding is not assumed. -/
theorem perfect_decoding_cardinality (p : H → ℝ) (ρ : H → State D) (E : H → Mat D)
    (hE : ∀ h, (E h).PosSemidef) (hsum : ∑ h, E h = 1)
    (hp : ∀ h, 0 < p h) (hpnorm : ∑ h, p h = 1)
    (hsuccess : decodingSuccess p ρ E = 1) :
    Fintype.card H ≤ Fintype.card D := by
  have hbound := total_decoding_reading_le_dimension ρ E hE hsum
  have hread : ∀ h, decodingReading ρ E h = 1 :=
    perfect_decoding_each p ρ E hE hsum hp hpnorm hsuccess
  simp only [hread, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at hbound
  exact_mod_cast hbound

end
end DistinctionsDynamics.RecordCapacity
