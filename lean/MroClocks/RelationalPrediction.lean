import DistinctionsDynamics.RootSelection
import MroClocks.ConditionalClock

/-! # Positive present-relation certificates for conditional predictions

Zero positive penalties derive support restrictions. Compressed query identities,
together with measured present constraints, can then determine a conditional
reading without determining the entire state. Concrete Fourier-phase identities
below are distinguished from any further native-clock interpretation.
-/

namespace DistinctionsDynamics.RelationalPrediction
open Matrix DistinctionsCore
open scoped ComplexOrder MatrixOrder Kronecker BigOperators

noncomputable section
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A zero pairing of two positive semidefinite matrices forces their full
matrix product to vanish, without a commutativity or projection assumption. -/
theorem psd_product_zero_of_trace {A B : Mat ι} (hA : A.PosSemidef) (hB : B.PosSemidef)
    (htrace : (A * B).trace = 0) : B * A = 0 := by
  let S := cfc Real.sqrt A
  let T := cfc Real.sqrt B
  have hS : S.IsHermitian := cfc_isHermitian hA.1 Real.sqrt
  have hT : T.IsHermitian := cfc_isHermitian hB.1 Real.sqrt
  have hSS : S * S = A := posSemidef_eq_sqrt_mul_sqrt hA
  have hTT : T * T = B := posSemidef_eq_sqrt_mul_sqrt hB
  have hnorm : ((T * S)ᴴ * (T * S)).trace = 0 := by
    rw [Matrix.conjTranspose_mul, hS.eq, hT.eq]
    calc
      (S * T * (T * S)).trace = (S * (T * T) * S).trace := by
        simp only [Matrix.mul_assoc]
      _ = (S * B * S).trace := by rw [hTT]
      _ = (A * B).trace := by rw [Matrix.trace_mul_cycle, hSS]
      _ = 0 := htrace
  have hTS : T * S = 0 := Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp hnorm
  calc
    B * A = T * (T * S) * S := by rw [← hTT, ← hSS]; simp only [Matrix.mul_assoc]
    _ = 0 := by rw [hTS]; simp

/-- A positive certificate with zero reading annihilates the actual state and
its entire support. The support conclusion is derived, not supplied. -/
theorem zero_positive_reading_support (ρ : State ι) {H : Mat ι} (hH : H.PosSemidef)
    (hread : reading ρ H = 0) : H * ρ.M = 0 ∧ H * suppProj ρ.M = 0 := by
  have hHρ : H * ρ.M = 0 := psd_product_zero_of_trace ρ.posSemidef hH hread
  have hρH : ρ.M * H = 0 := by
    simpa only [Matrix.conjTranspose_mul, ρ.isHermitian.eq, hH.1.eq,
      Matrix.conjTranspose_zero] using congrArg Matrix.conjTranspose hHρ
  have hPH : suppProj ρ.M * H = 0 := by
    rw [suppProj_eq_suppInv_mul ρ.isHermitian, Matrix.mul_assoc, hρH, Matrix.mul_zero]
  refine ⟨hHρ, ?_⟩
  simpa only [Matrix.conjTranspose_mul, hH.1.eq, (suppProj_isHermitian ρ.M).eq,
    Matrix.conjTranspose_zero] using congrArg Matrix.conjTranspose hPH

/-- Support allows the query to be compressed before its actual reading is
taken; the query itself need not preserve the supported subspace. -/
theorem supported_reading_compression (ρ : State ι) {P : Mat ι} (hP : IsProj P)
    (hs : P * ρ.M = ρ.M) (A : Mat ι) : reading ρ A = reading ρ (P * A * P) := by
  have hr : ρ.M * P = ρ.M := by
    simpa only [Matrix.conjTranspose_mul, hP.isHermitian.eq, ρ.isHermitian.eq] using
      congrArg Matrix.conjTranspose hs
  unfold reading
  calc
    (ρ.M * A).trace = (P * (ρ.M * A)).trace := by rw [← Matrix.mul_assoc, hs]
    _ = ((ρ.M * A) * P).trace := Matrix.trace_mul_comm _ _
    _ = (ρ.M * (P * A * P)).trace := by simp only [← Matrix.mul_assoc, hr]

/-- A support certificate can fix a conditional query even when the state is
not tomographically fixed. The denominator must be nonzero. -/
theorem conditional_from_compressed_identity (ρ : State ι) {P G D : Mat ι}
    (hP : IsProj P) (hs : P * ρ.M = ρ.M) (α : ℂ)
    (hquery : P * (G - α • D) * P = 0) (hD : reading ρ D ≠ 0) :
    reading ρ G / reading ρ D = α := by
  have hz : reading ρ (G - α • D) = 0 := by
    rw [supported_reading_compression ρ hP hs, hquery, reading_zero]
  have he : reading ρ G = α * reading ρ D := by
    simpa only [reading_sub, reading_smul, sub_eq_zero] using hz
  rw [he, mul_div_cancel_right₀ _ hD]

/-- One measured present constraint may be included in the certificate. This
is essential when a surviving multi-dimensional support has fixed component
weights but still undetermined coherences. -/
theorem conditional_from_present_constraint (ρ : State ι) {P G D F : Mat ι}
    (hP : IsProj P) (hs : P * ρ.M = ρ.M) (α β f : ℂ)
    (hF : reading ρ F = f)
    (hquery : P * (G - α • D - β • (F - f • 1)) * P = 0)
    (hD : reading ρ D ≠ 0) : reading ρ G / reading ρ D = α := by
  have hz : reading ρ (G - α • D - β • (F - f • 1)) = 0 := by
    rw [supported_reading_compression ρ hP hs, hquery, reading_zero]
  have he : reading ρ G = α * reading ρ D := by
    simpa only [reading_sub, reading_smul, reading_one, hF, mul_one,
      sub_self, mul_zero, sub_zero, sub_eq_zero] using hz
  rw [he, mul_div_cancel_right₀ _ hD]

section Qutrit

abbrev QutritPair := Fin 3 × Fin 3

def qutritA : ℂ := 2 / (Real.sqrt 6 : ℂ)
def qutritB : ℂ := (Real.sqrt 2 : ℂ) / (Real.sqrt 6 : ℂ)

/-- The retained two-dimensional subspace: its first vector is
(2|00>+sqrt(2)|11>)/sqrt(6), and its second vector is |22>. -/
def qutritFiber : Matrix QutritPair Bool ℂ := fun p b =>
  if b then (if p = (2, 2) then 1 else 0)
  else if p = (0, 0) then qutritA else if p = (1, 1) then qutritB else 0

/-- Orthogonal coherence penalty within the |00>,|11> matching block. -/
def qutritEdge : QutritPair → ℂ := fun p =>
  if p = (0, 0) then qutritB else if p = (1, 1) then -qutritA else 0

/-- Present unequal-label matching penalty, followed by the coherence penalty. -/
def qutritMismatch : Mat QutritPair := fun p q =>
  if p = q ∧ p.1 ≠ p.2 then 1 else 0

def qutritPenalty : Mat QutritPair :=
  qutritMismatch + Matrix.vecMulVec qutritEdge (star qutritEdge)

private theorem qutrit_coeff_star : star qutritA = qutritA ∧ star qutritB = qutritB := by
  simp [qutritA, qutritB]

private theorem qutrit_coeff_conj :
    starRingEnd ℂ qutritA = qutritA ∧ starRingEnd ℂ qutritB = qutritB := qutrit_coeff_star

private theorem qutrit_coeff_norm : qutritA ^ 2 + qutritB ^ 2 = 1 := by
  have h6 : (Real.sqrt 6 : ℂ) ^ 2 = 6 := by
    exact_mod_cast Real.sq_sqrt (show (0 : ℝ) ≤ 6 by norm_num)
  have h2 : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
    exact_mod_cast Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  rw [qutritA, qutritB, div_pow, div_pow, h6, h2]
  norm_num

theorem qutritFiber_isometry : qutritFiberᴴ * qutritFiber = 1 := by
  ext a b
  cases a <;> cases b <;>
    norm_num [qutritFiber, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_three,
      Matrix.conjTranspose_apply, Matrix.one_apply,
      qutrit_coeff_conj.1, qutrit_coeff_conj.2]
  linear_combination qutrit_coeff_norm

/-- The full kernel is derived from matching and coherence constraints. -/
theorem qutritPenalty_complement : qutritPenalty = 1 - qutritFiber * qutritFiberᴴ := by
  ext ⟨i, j⟩ ⟨k, l⟩
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    norm_num [qutritPenalty, qutritMismatch, qutritFiber, qutritEdge,
      Matrix.mul_apply, Fintype.sum_bool, Matrix.conjTranspose_apply,
      Matrix.vecMulVec_apply, Matrix.one_apply,
      qutrit_coeff_star.1, qutrit_coeff_star.2,
      qutrit_coeff_conj.1, qutrit_coeff_conj.2] <;>
    ring_nf <;> linear_combination qutrit_coeff_norm

theorem qutritPenalty_posSemidef : qutritPenalty.PosSemidef := by
  rw [qutritPenalty_complement]
  apply one_sub_posSemidef
    (Matrix.posSemidef_self_mul_conjTranspose qutritFiber).isHermitian
  calc
    (qutritFiber * qutritFiberᴴ) * (qutritFiber * qutritFiberᴴ) =
      qutritFiber * (qutritFiberᴴ * qutritFiber) * qutritFiberᴴ := by
        simp only [Matrix.mul_assoc]
    _ = qutritFiber * qutritFiberᴴ := by rw [qutritFiber_isometry]; simp


private theorem qutrit_coeff_product : qutritA * qutritB = (Real.sqrt 2 : ℂ) / 3 := by
  have h6 : (Real.sqrt 6 : ℂ) ^ 2 = 6 := by
    exact_mod_cast Real.sq_sqrt (show (0 : ℝ) ≤ 6 by norm_num)
  calc
    qutritA * qutritB = (2 * (Real.sqrt 2 : ℂ)) / (Real.sqrt 6 : ℂ) ^ 2 := by
      unfold qutritA qutritB
      ring
    _ = _ := by rw [h6]; ring

def phaseVector (u v : ℂ) : Fin 3 → ℂ := ![1, u, v]

/-- A Fourier-seed clock effect with supplied unit-modulus phases. -/
def clockEffect (u v : ℂ) : Mat (Fin 3) :=
  (1 / 3 : ℂ) • Matrix.vecMulVec (phaseVector u v) (star (phaseVector u v))

private theorem clockEffect_apply (u v : ℂ) (i j : Fin 3) :
    clockEffect u v i j = (1 / 3 : ℂ) * (phaseVector u v i * star (phaseVector u v j)) := rfl

def receiverEffect : Mat (Fin 3) := fun i j => if i ≠ 2 ∧ j ≠ 2 then 1 / 2 else 0

def fiberFirst : Mat Bool := Matrix.diagonal (fun b => if b then 0 else 1)

def queryCoefficient (u : ℂ) : ℂ := 1 / 6 + (Real.sqrt 2 : ℂ) * (u + star u) / 18

theorem clockEffect_isProj (u v : ℂ) (hu : u * star u = 1) (hv : v * star v = 1) :
    IsProj (clockEffect u v) := by
  have hp : (clockEffect u v).PosSemidef :=
    (Matrix.posSemidef_vecMulVec_self_star (phaseVector u v)).smul (by norm_num [Complex.nonneg_iff])
  refine ⟨hp.1, ?_⟩
  have hsum : ∑ k, star (phaseVector u v k) * phaseVector u v k = 3 := by
    simp only [Fin.sum_univ_three]
    change star (1 : ℂ) * 1 + star u * u + star v * v = 3
    rw [mul_comm (star u), hu, mul_comm (star v), hv]
    norm_num
  ext i j
  simp only [clockEffect, Matrix.mul_apply, Matrix.smul_apply, Matrix.vecMulVec_apply,
    Pi.star_apply, smul_eq_mul]
  calc
    ∑ k, (1 / 3 * (phaseVector u v i * star (phaseVector u v k))) *
        (1 / 3 * (phaseVector u v k * star (phaseVector u v j))) =
      (1 / 9 * (phaseVector u v i * star (phaseVector u v j))) *
        (∑ k, star (phaseVector u v k) * phaseVector u v k) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      ring
    _ = _ := by rw [hsum]; ring

theorem receiverEffect_isProj : IsProj receiverEffect := by
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;> norm_num [receiverEffect, Matrix.conjTranspose_apply]
  · ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [receiverEffect, Matrix.mul_apply, Fin.sum_univ_three]

/-- The clock-event denominator is constant on the entire retained support. -/
theorem qutrit_denominator_compression (u v : ℂ)
    (hu : u * star u = 1) (hv : v * star v = 1) :
    qutritFiberᴴ * (clockEffect u v ⊗ₖ (1 : Mat (Fin 3))) * qutritFiber =
      (1 / 3 : ℂ) • (1 : Mat Bool) := by
  simp only [Complex.star_def] at hu hv
  ext a b
  cases a <;> cases b <;>
    norm_num [qutritFiber, clockEffect_apply, phaseVector, Matrix.mul_apply,
      Fintype.sum_prod_type, Fin.sum_univ_three, Matrix.conjTranspose_apply,
      Matrix.kroneckerMap_apply, Matrix.one_apply, Complex.star_def,
      show starRingEnd ℂ qutritA = qutritA from qutrit_coeff_star.1,
      show starRingEnd ℂ qutritB = qutritB from qutrit_coeff_star.2]
  · linear_combination (1 / 3 : ℂ) * qutrit_coeff_norm +
      (qutritB ^ 2 / 3) * (hu - (by rfl : (1 : ℂ) = 1))
  · exact hv

/-- The query sees only the saturated 0–1 component; its dependence on the
undetermined coherence with |22> vanishes by a proved matrix identity. -/
theorem qutrit_numerator_compression (u v : ℂ) (hu : u * star u = 1) :
    qutritFiberᴴ * (clockEffect u v ⊗ₖ receiverEffect) * qutritFiber =
      queryCoefficient u • fiberFirst := by
  simp only [Complex.star_def] at hu
  ext a b
  cases a <;> cases b <;>
    norm_num [qutritFiber, clockEffect_apply, phaseVector, receiverEffect, fiberFirst,
      queryCoefficient, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_three,
      Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply,
      Matrix.diagonal_apply, Complex.star_def,
      show starRingEnd ℂ qutritA = qutritA from qutrit_coeff_star.1,
      show starRingEnd ℂ qutritB = qutritB from qutrit_coeff_star.2]
  linear_combination (1 / 6 : ℂ) * qutrit_coeff_norm +
    (qutritB ^ 2 / 6) * (hu - (by rfl : (1 : ℂ) = 1)) +
    ((u + starRingEnd ℂ u) / 6) * qutrit_coeff_product

def qutritProjector : Mat QutritPair := qutritFiber * qutritFiberᴴ

/-- Present probability of the clock labels 0 or 1. -/
def qutritComponent : Mat QutritPair :=
  Matrix.diagonal (fun i : Fin 3 => if i ≠ 2 then (1 : ℂ) else 0) ⊗ₖ (1 : Mat (Fin 3))

theorem qutritProjector_isProj : IsProj qutritProjector :=
  AutonomousProgram.embedding_projection qutritFiber qutritFiber_isometry

theorem qutrit_zero_penalty_support (ρ : State QutritPair)
    (hz : reading ρ qutritPenalty = 0) : qutritProjector * ρ.M = ρ.M := by
  have hs := (zero_positive_reading_support ρ qutritPenalty_posSemidef hz).1
  rw [qutritPenalty_complement, Matrix.sub_mul, Matrix.one_mul] at hs
  exact (sub_eq_zero.mp hs).symm

theorem qutrit_component_compression :
    qutritFiberᴴ * qutritComponent * qutritFiber = fiberFirst := by
  ext a b
  cases a <;> cases b <;>
    norm_num [qutritFiber, qutritComponent, fiberFirst, Matrix.mul_apply,
      Fintype.sum_prod_type, Fin.sum_univ_three, Matrix.conjTranspose_apply,
      Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.diagonal_apply,
      show starRingEnd ℂ qutritA = qutritA from qutrit_coeff_star.1,
      show starRingEnd ℂ qutritB = qutritB from qutrit_coeff_star.2]
  linear_combination qutrit_coeff_norm

private theorem fiber_sandwich_zero (A : Mat QutritPair)
    (h : qutritFiberᴴ * A * qutritFiber = 0) :
    qutritProjector * A * qutritProjector = 0 := by
  change (qutritFiber * qutritFiberᴴ) * A * (qutritFiber * qutritFiberᴴ) = 0
  calc
    (qutritFiber * qutritFiberᴴ) * A * (qutritFiber * qutritFiberᴴ) =
      qutritFiber * (qutritFiberᴴ * A * qutritFiber) * qutritFiberᴴ := by
        simp only [Matrix.mul_assoc]
    _ = 0 := by rw [h]; simp

/-- A proved operator certificate uses only the present component weight in
addition to the positive support certificate; no full state reconstruction. -/
theorem qutrit_query_certificate (u v : ℂ) (hu : u * star u = 1) (hv : v * star v = 1) :
    qutritProjector *
      (clockEffect u v ⊗ₖ receiverEffect -
        ((18 / 7 : ℂ) * queryCoefficient u) • (clockEffect u v ⊗ₖ (1 : Mat (Fin 3))) -
        queryCoefficient u • (qutritComponent - (6 / 7 : ℂ) • 1)) * qutritProjector = 0 := by
  apply fiber_sandwich_zero
  simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]
  rw [qutrit_numerator_compression u v hu, qutrit_denominator_compression u v hu hv,
    qutrit_component_compression, qutritFiber_isometry]
  module

private theorem qutrit_denominator_sandwich (u v : ℂ)
    (hu : u * star u = 1) (hv : v * star v = 1) :
    qutritProjector * (clockEffect u v ⊗ₖ (1 : Mat (Fin 3))) * qutritProjector =
      (1 / 3 : ℂ) • qutritProjector := by
  unfold qutritProjector
  calc
    qutritFiber * qutritFiberᴴ * (clockEffect u v ⊗ₖ (1 : Mat (Fin 3))) *
        (qutritFiber * qutritFiberᴴ) =
      qutritFiber * (qutritFiberᴴ * (clockEffect u v ⊗ₖ (1 : Mat (Fin 3))) * qutritFiber) *
        qutritFiberᴴ := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [qutrit_denominator_compression u v hu hv]; simp

/-- Every actual state satisfying the two present relations has the same
nonconstant conditional phase law, while coherence with |22> can remain free. -/
theorem qutrit_relations_determine_query (ρ : State QutritPair)
    (hz : reading ρ qutritPenalty = 0) (hweight : reading ρ qutritComponent = 6 / 7)
    (u v : ℂ) (hu : u * star u = 1) (hv : v * star v = 1) :
    reading ρ (clockEffect u v ⊗ₖ (1 : Mat (Fin 3))) = 1 / 3 ∧
      ConditionalClock.conditionalReading ρ.M (clockEffect u v) receiverEffect =
        3 / 7 + (Real.sqrt 2 : ℂ) * (u + star u) / 7 := by
  have hs := qutrit_zero_penalty_support ρ hz
  have hden : reading ρ (clockEffect u v ⊗ₖ (1 : Mat (Fin 3))) = 1 / 3 :=
    RootSelection.supported_reading_of_compression qutritProjector_isProj ρ hs
      (qutrit_denominator_sandwich u v hu hv)
  refine ⟨hden, ?_⟩
  have hne : reading ρ (clockEffect u v ⊗ₖ (1 : Mat (Fin 3))) ≠ 0 := by rw [hden]; norm_num
  have h := conditional_from_present_constraint ρ qutritProjector_isProj hs
    ((18 / 7 : ℂ) * queryCoefficient u) (queryCoefficient u) (6 / 7) hweight
    (qutrit_query_certificate u v hu hv) hne
  change reading ρ (clockEffect u v ⊗ₖ receiverEffect) /
    reading ρ (clockEffect u v ⊗ₖ (1 : Mat (Fin 3))) = _
  rw [h]
  unfold queryCoefficient
  ring

def scalarPhase (θ : ℝ) : ℂ := (Real.cos θ : ℂ) + Complex.I * (Real.sin θ : ℂ)

private theorem scalarPhase_unit (θ : ℝ) : scalarPhase θ * star (scalarPhase θ) = 1 := by
  have htrig : (Real.cos θ : ℂ) ^ 2 + (Real.sin θ : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.cos_sq_add_sin_sq θ
  simp only [scalarPhase, star_add, star_mul, Complex.star_def, Complex.conj_ofReal,
    Complex.conj_I]
  linear_combination htrig - (Real.sin θ : ℂ) ^ 2 * Complex.I_sq

/-- The Fourier-phase law. Substituting θ=t log 2 gives the displayed temporal
Fourier profile. O.63 uses the two-level event below. -/
theorem qutrit_conditional_cosine (ρ : State QutritPair)
    (hz : reading ρ qutritPenalty = 0) (hweight : reading ρ qutritComponent = 6 / 7) (θ : ℝ) :
    ConditionalClock.conditionalReading ρ.M
      (clockEffect (scalarPhase θ) (scalarPhase (2 * θ))) receiverEffect =
        3 / 7 + (2 * (Real.sqrt 2 : ℂ) / 7) * (Real.cos θ : ℂ) := by
  rw [(qutrit_relations_determine_query ρ hz hweight _ _
    (scalarPhase_unit θ) (scalarPhase_unit (2 * θ))).2]
  simp only [scalarPhase, star_add, star_mul, Complex.star_def, Complex.conj_ofReal,
    Complex.conj_I]
  ring

/-- O.63. For a unit phase u this projects onto (1,u,0)/√2. The third
coordinate is zero, unlike the Fourier event on all three clock levels. -/
def alignedClock (u : ℂ) : Mat (Fin 3) := (3 / 2 : ℂ) • clockEffect u 0

theorem alignedClock_isProj (u : ℂ) (hu : u * star u = 1) : IsProj (alignedClock u) := by
  have hp : (alignedClock u).PosSemidef := by
    unfold alignedClock clockEffect
    exact ((Matrix.posSemidef_vecMulVec_self_star _).smul
      (by norm_num [Complex.nonneg_iff] : (0 : ℂ) ≤ 1 / 3)).smul (by norm_num [Complex.nonneg_iff])
  refine ⟨hp.1, ?_⟩
  have hsum : ∑ k, star (phaseVector u 0 k) * phaseVector u 0 k = 2 := by
    simp only [Fin.sum_univ_three]
    change star (1 : ℂ) * 1 + star u * u + star (0 : ℂ) * 0 = 2
    rw [mul_comm (star u), hu]
    norm_num
  ext i j
  simp only [alignedClock, Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, clockEffect_apply]
  calc
    _ = (1 / 4 * (phaseVector u 0 i * star (phaseVector u 0 j))) *
        (∑ k, star (phaseVector u 0 k) * phaseVector u 0 k) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro k _
          ring
    _ = _ := by rw [hsum]; ring

theorem alignedClock_compression (u : ℂ) (hu : u * star u = 1) :
    qutritFiberᴴ * (alignedClock u ⊗ₖ (1 : Mat (Fin 3))) * qutritFiber =
      (1 / 2 : ℂ) • fiberFirst := by
  simp only [Complex.star_def] at hu
  ext a b
  cases a <;> cases b <;>
    norm_num [qutritFiber, alignedClock, clockEffect_apply, phaseVector, fiberFirst,
      Matrix.diagonal_apply, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_three,
      Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, Complex.star_def,
      show starRingEnd ℂ qutritA = qutritA from qutrit_coeff_star.1,
      show starRingEnd ℂ qutritB = qutritB from qutrit_coeff_star.2]
  linear_combination (1 / 2 : ℂ) * qutrit_coeff_norm + (qutritB ^ 2 / 2) * hu

/-- The O.63 weight and conditional law hold on the entire positive fibre.
The relative clock phase is u, so the two signs use u = ±exp(−iθ). -/
theorem alignedClock_reading (ρ : State QutritPair)
    (hz : reading ρ qutritPenalty = 0) (hw : reading ρ qutritComponent = 6 / 7)
    (u : ℂ) (hu : u * star u = 1) :
    reading ρ (alignedClock u ⊗ₖ (1 : Mat (Fin 3))) = 3 / 7 ∧
    ConditionalClock.conditionalReading ρ.M (alignedClock u) receiverEffect =
      1 / 2 + (Real.sqrt 2 : ℂ) * (u + star u) / 6 := by
  have hs := qutrit_zero_penalty_support ρ hz
  have hd : reading ρ (alignedClock u ⊗ₖ (1 : Mat (Fin 3))) = 3 / 7 := by
    have h := fiber_sandwich_zero
      (alignedClock u ⊗ₖ (1 : Mat (Fin 3)) - (1 / 2 : ℂ) • qutritComponent) (by
        simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
          alignedClock_compression u hu, qutrit_component_compression, sub_self])
    have he := supported_reading_compression ρ qutritProjector_isProj hs
      (alignedClock u ⊗ₖ (1 : Mat (Fin 3)) - (1 / 2 : ℂ) • qutritComponent)
    rw [h, reading_zero, reading_sub, reading_smul, hw, sub_eq_zero] at he
    rw [he]; norm_num
  refine ⟨hd, ?_⟩
  have hne : reading ρ (alignedClock u ⊗ₖ (1 : Mat (Fin 3))) ≠ 0 := by rw [hd]; norm_num
  change reading ρ (alignedClock u ⊗ₖ receiverEffect) /
    reading ρ (alignedClock u ⊗ₖ (1 : Mat (Fin 3))) = _
  apply conditional_from_compressed_identity ρ qutritProjector_isProj hs _ _ hne
  apply fiber_sandwich_zero
  simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
    alignedClock_compression u hu]
  rw [alignedClock, Matrix.smul_kronecker, Matrix.mul_smul, Matrix.smul_mul,
    qutrit_numerator_compression u 0 hu]
  unfold queryCoefficient
  module

theorem alignedClock_cosine (ρ : State QutritPair)
    (hz : reading ρ qutritPenalty = 0) (hw : reading ρ qutritComponent = 6 / 7) (θ : ℝ) :
    ConditionalClock.conditionalReading ρ.M (alignedClock (scalarPhase (-θ))) receiverEffect =
      1 / 2 + (Real.sqrt 2 : ℂ) * (Real.cos θ : ℂ) / 3 := by
  rw [(alignedClock_reading ρ hz hw _ (scalarPhase_unit (-θ))).2]
  simp only [scalarPhase, Real.cos_neg, Complex.star_def, map_add, map_mul, Complex.conj_ofReal,
    Complex.conj_I]
  ring

open AutonomousProgram

def fiberDiagonalMatrix : Mat Bool :=
  Matrix.diagonal (fun b => if b then (1 / 7 : ℂ) else 6 / 7)

def fiberCoherentMatrix : Mat Bool :=
  (5 / 7 : ℂ) • Matrix.diagonal (fun b : Bool => if b then (0 : ℂ) else 1) +
    (1 / 7 : ℂ) • Matrix.vecMulVec (fun _ : Bool => (1 : ℂ)) (star (fun _ : Bool => (1 : ℂ)))

def fiberDiagonalState : State Bool where
  M := fiberDiagonalMatrix
  posSemidef := by
    apply Matrix.PosSemidef.diagonal
    intro b
    cases b <;> norm_num [Complex.nonneg_iff]
  trace_one := by norm_num [fiberDiagonalMatrix, Matrix.trace, Matrix.diag, Fintype.sum_bool]

def fiberCoherentState : State Bool where
  M := fiberCoherentMatrix
  posSemidef := by
    apply Matrix.PosSemidef.add
    · apply Matrix.PosSemidef.smul
      · apply Matrix.PosSemidef.diagonal
        intro b
        cases b <;> norm_num
      · norm_num [Complex.nonneg_iff]
    · apply Matrix.PosSemidef.smul
      · exact Matrix.posSemidef_vecMulVec_self_star _
      · norm_num [Complex.nonneg_iff]
  trace_one := by
    norm_num [fiberCoherentMatrix, Matrix.trace, Matrix.diag, Fintype.sum_bool,
      Matrix.vecMulVec_apply]

theorem fiber_witness_diagonals :
    fiberDiagonalState.M false false = 6 / 7 ∧
    fiberDiagonalState.M true true = 1 / 7 ∧
    fiberCoherentState.M false false = 6 / 7 ∧
    fiberCoherentState.M true true = 1 / 7 := by
  norm_num [fiberDiagonalState, fiberDiagonalMatrix, fiberCoherentState,
    fiberCoherentMatrix, Matrix.vecMulVec_apply]

theorem fiber_witness_distinct : fiberDiagonalState ≠ fiberCoherentState := by
  intro heq
  have hentry := congrArg (fun ρ : State Bool => ρ.M false true) heq
  norm_num [fiberDiagonalState, fiberDiagonalMatrix, fiberCoherentState,
    fiberCoherentMatrix, Matrix.vecMulVec_apply] at hentry


def qutritState (σ : State Bool) : State QutritPair :=
  embeddedState qutritFiber qutritFiber_isometry σ

private theorem qutritState_reading (σ : State Bool) (A : Mat QutritPair) :
    reading (qutritState σ) A = reading σ (qutritFiberᴴ * A * qutritFiber) := by
  unfold reading qutritState embeddedState
  rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.trace_mul_comm qutritFiber]
  simp only [Matrix.mul_assoc]

/-- Every represented input with the specified component weight satisfies
both explicit present relations, without a selected future-query premise. -/
theorem qutritState_relations (σ : State Bool) (hσ : σ.M false false = 6 / 7) :
    reading (qutritState σ) qutritPenalty = 0 ∧
      reading (qutritState σ) qutritComponent = 6 / 7 := by
  constructor
  · have hHV : qutritPenalty * qutritFiber = 0 := by
      rw [qutritPenalty_complement, Matrix.sub_mul, Matrix.one_mul,
        Matrix.mul_assoc, qutritFiber_isometry, Matrix.mul_one, sub_self]
    rw [qutritState_reading, Matrix.mul_assoc, hHV, Matrix.mul_zero, reading,
      Matrix.mul_zero, Matrix.trace_zero]
  · rw [qutritState_reading, qutrit_component_compression]
    simpa [reading, fiberFirst, Matrix.trace, Matrix.diag, Fintype.sum_bool] using hσ

/-- An isometric embedding retains the entire input matrix, including its
coherences, so distinct input states give distinct actual qutrit states. -/
theorem qutritState_injective : Function.Injective qutritState := by
  have hpull (σ : State Bool) : qutritFiberᴴ * (qutritState σ).M * qutritFiber = σ.M := by
    change qutritFiberᴴ * (qutritFiber * σ.M * qutritFiberᴴ) * qutritFiber = σ.M
    calc
      qutritFiberᴴ * (qutritFiber * σ.M * qutritFiberᴴ) * qutritFiber =
        (qutritFiberᴴ * qutritFiber) * σ.M * (qutritFiberᴴ * qutritFiber) := by
          simp only [Matrix.mul_assoc]
      _ = σ.M := by rw [qutritFiber_isometry]; simp
  intro σ τ heq
  apply State.ext
  calc
    σ.M = qutritFiberᴴ * (qutritState σ).M * qutritFiber := (hpull σ).symm
    _ = qutritFiberᴴ * (qutritState τ).M * qutritFiber := by rw [heq]
    _ = τ.M := hpull τ

/-- Two explicitly positive, normalized states share the present constraints
while differing in retained coherence. Thus the constraint set is nonempty and
is not a singleton even though the formal query theorem fixes its answer. -/
theorem qutrit_relations_do_not_determine_state :
    ∃ ρ τ : State QutritPair, ρ ≠ τ ∧
      (reading ρ qutritPenalty = 0 ∧ reading ρ qutritComponent = 6 / 7) ∧
      (reading τ qutritPenalty = 0 ∧ reading τ qutritComponent = 6 / 7) := by
  refine ⟨qutritState fiberDiagonalState, qutritState fiberCoherentState, ?_, ?_, ?_⟩
  · exact fun h => fiber_witness_distinct (qutritState_injective h)
  · exact qutritState_relations fiberDiagonalState fiber_witness_diagonals.1
  · exact qutritState_relations fiberCoherentState fiber_witness_diagonals.2.2.1


end Qutrit

end

end DistinctionsDynamics.RelationalPrediction
