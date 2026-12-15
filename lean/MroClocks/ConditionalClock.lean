import MroRecords.CorrelationFlow

/-! # Conditional clock readings and unchanged receiver marginals

These finite matrix identities separate changing conditional readings from
changing an unconditional receiver state. No occurrence rule or propagation
law is imposed. The first tensor factor is the clock and the second the receiver.

DiR's `History.readWith_carried` already proves pure-state conditional transport;
this module supplies complementary partial-trace and numerator identities.
-/

namespace DistinctionsDynamics.ConditionalClock

open DistinctionsCore Matrix
open scoped Kronecker ComplexOrder MatrixOrder

variable {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]

/-- Conjugating only the clock cannot change the unconditional receiver matrix. -/
theorem receiver_marginal_invariant (ρ : Mat (α × β)) (U : Mat α)
    (hU : U ∈ unitary (Mat α)) :
    ptraceLeft ((U ⊗ₖ (1 : Mat β)) * ρ * (U ⊗ₖ (1 : Mat β))ᴴ) =
      ptraceLeft ρ := by
  rw [Matrix.mul_assoc, CorrelationFlow.ptraceLeft_traced_mul,
    kronecker_one_conjTranspose, Matrix.mul_assoc, kronecker_mul]
  have hu : Uᴴ * U = 1 := Unitary.star_mul_self_of_mem hU
  rw [hu, Matrix.one_mul, Matrix.one_kronecker_one, Matrix.mul_one]

/-- Joint event numerator; positive states and effects give its probability meaning. -/
noncomputable def jointWeight (ρ : Mat (α × β)) (B : Mat α) (A : Mat β) : ℂ :=
  (ρ * (B ⊗ₖ A)).trace

/-- The conditioning event's own weight. -/
noncomputable def clockWeight (ρ : Mat (α × β)) (B : Mat α) : ℂ :=
  jointWeight ρ B (1 : Mat β)

/-- The ratio is interpreted as a conditional reading only when its denominator is nonzero. -/
noncomputable def conditionalReading (ρ : Mat (α × β)) (B : Mat α) (A : Mat β) : ℂ :=
  jointWeight ρ B A / clockWeight ρ B

theorem clockWeight_eq_marginal (ρ : Mat (α × β)) (B : Mat α) :
    clockWeight ρ B = (ptraceRight ρ * B).trace :=
  trace_mul_kronecker_one ρ B

/-- Moving the clock effect is exactly equivalent to the opposite conjugation
of the joint state inside the conditional numerator. No purity premise is needed. -/
theorem jointWeight_pullback (ρ : Mat (α × β)) (U B : Mat α) (A : Mat β) :
    jointWeight ρ (U * B * Uᴴ) A =
      jointWeight ((Uᴴ ⊗ₖ (1 : Mat β)) * ρ * (U ⊗ₖ (1 : Mat β))) B A := by
  unfold jointWeight
  have hk : (U * B * Uᴴ) ⊗ₖ A =
      (U ⊗ₖ (1 : Mat β)) * (B ⊗ₖ A) * (Uᴴ ⊗ₖ (1 : Mat β)) := by
    rw [kronecker_mul, kronecker_mul, Matrix.one_mul, Matrix.mul_one]
  rw [hk]
  simp only [← Matrix.mul_assoc]
  rw [Matrix.trace_mul_comm _ (Uᴴ ⊗ₖ (1 : Mat β))]
  simp only [Matrix.mul_assoc]

/-- A marginal-commuting clock motion preserves each transported event's weight. -/
theorem clockWeight_conj (ρ : Mat (α × β)) (U B : Mat α)
    (hU : U ∈ unitary (Mat α)) (hc : Commute (ptraceRight ρ) U) :
    clockWeight ρ (U * B * Uᴴ) = clockWeight ρ B := by
  rw [clockWeight_eq_marginal, clockWeight_eq_marginal]
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hc.eq]
  rw [Matrix.mul_assoc U, Matrix.mul_assoc U, Matrix.trace_mul_comm U]
  have hu : Uᴴ * U = 1 := Unitary.star_mul_self_of_mem hU
  rw [Matrix.mul_assoc (ptraceRight ρ * B), hu, Matrix.mul_one]

/-- Conditional numerator transport retains the same denominator under a
marginal-commuting unitary; it need not retain the same numerator. -/
theorem conditionalReading_pullback (ρ : Mat (α × β)) (U B : Mat α) (A : Mat β)
    (hU : U ∈ unitary (Mat α)) (hc : Commute (ptraceRight ρ) U) :
    conditionalReading ρ (U * B * Uᴴ) A =
      jointWeight ((Uᴴ ⊗ₖ (1 : Mat β)) * ρ * (U ⊗ₖ (1 : Mat β))) B A /
        clockWeight ρ B := by
  rw [conditionalReading, jointWeight_pullback, clockWeight_conj ρ U B hU hc]

theorem jointWeight_product (C B : Mat α) (R A : Mat β) :
    jointWeight (C ⊗ₖ R) B A = (C * B).trace * (R * A).trace := by
  rw [jointWeight, kronecker_mul, Matrix.trace_kronecker]

/-- For an uncorrelated state, conditioning on a nonzero-weight clock event
cannot alter the normalized receiver reading. -/
theorem conditionalReading_product (C B : Mat α) (R A : Mat β)
    (hR : R.trace = 1) (hB : (C * B).trace ≠ 0) :
    conditionalReading (C ⊗ₖ R) B A = (R * A).trace := by
  rw [conditionalReading, clockWeight, jointWeight_product, jointWeight_product,
    Matrix.mul_one, hR, mul_one]
  exact mul_div_cancel_left₀ _ hB

/-- The clock's actual marginal-log unitary, not an independently supplied generator. -/
noncomputable def marginalLogUnitary (ρ : Mat (α × β)) (t : ℝ) : Mat α :=
  expI (cfc Real.log (ptraceRight ρ)) t

theorem marginalLogUnitary_mem_unitary (ρ : Mat (α × β)) (t : ℝ) :
    marginalLogUnitary ρ t ∈ unitary (Mat α) :=
  expI_mem_unitary (Matrix.isHermitian_iff_isSelfAdjoint.mpr (cfc_predicate _ _)) t

theorem marginal_commutes_logUnitary (ρ : Mat (α × β)) (t : ℝ) :
    Commute (ptraceRight ρ) (marginalLogUnitary ρ t) :=
  commute_expI ((Commute.refl (ptraceRight ρ)).cfc_real Real.log).symm t

theorem marginalLogUnitary_receiver_invariant (ρ : Mat (α × β)) (t : ℝ) :
    ptraceLeft ((marginalLogUnitary ρ t ⊗ₖ (1 : Mat β)) * ρ *
      (marginalLogUnitary ρ t ⊗ₖ (1 : Mat β))ᴴ) = ptraceLeft ρ :=
  receiver_marginal_invariant ρ _ (marginalLogUnitary_mem_unitary ρ t)

theorem marginalLogUnitary_clockWeight (ρ : Mat (α × β)) (B : Mat α) (t : ℝ) :
    clockWeight ρ (marginalLogUnitary ρ t * B * (marginalLogUnitary ρ t)ᴴ) =
      clockWeight ρ B :=
  clockWeight_conj ρ _ B (marginalLogUnitary_mem_unitary ρ t)
    (marginal_commutes_logUnitary ρ t)

/-! ## Exact witness: an unchanged receiver does not force constant conditioning

The normalized vector is `3/5 |00⟩ + 4/5 |11⟩`. The two clock projectors
are exchanged by a diagonal phase flip which commutes with the clock marginal.
The receiver's fixed plus projector has conditional probabilities `49/50` and
`1/50`, with clock-event weight `1/2` in both cases. This finite algebra witness
does not itself identify a native logarithmic extent realizing the phase flip.
-/

noncomputable def biasedVector (i : Fin 2 × Fin 2) : ℂ :=
  if i.1 = i.2 then if i.1 = 0 then 3 / 5 else 4 / 5 else 0

noncomputable def biasedDensity : Mat (Fin 2 × Fin 2) :=
  Matrix.vecMulVec biasedVector (star biasedVector)

noncomputable def plusProjector : Mat (Fin 2) := !![1/2, 1/2; 1/2, 1/2]

noncomputable def minusProjector : Mat (Fin 2) := !![1/2, -(1/2); -(1/2), 1/2]

noncomputable def phaseFlip : Mat (Fin 2) := !![1, 0; 0, -1]

theorem biasedDensity_posSemidef : biasedDensity.PosSemidef :=
  Matrix.posSemidef_vecMulVec_self_star _

theorem biasedDensity_trace : biasedDensity.trace = 1 := by
  norm_num [biasedDensity, biasedVector, Matrix.trace, Matrix.diag,
    Matrix.vecMulVec, Fintype.sum_prod_type, Fin.sum_univ_two, map_ofNat]

theorem biasedDensity_idempotent : biasedDensity * biasedDensity = biasedDensity := by
  ext ⟨i, k⟩ ⟨j, l⟩
  fin_cases i <;> fin_cases k <;> fin_cases j <;> fin_cases l <;>
    norm_num [biasedDensity, biasedVector, Matrix.mul_apply, Matrix.vecMulVec,
      Fintype.sum_prod_type, Fin.sum_univ_two, map_ofNat]

theorem plusProjector_gram : plusProjectorᴴ * plusProjector = plusProjector := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [plusProjector, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, map_ofNat]

theorem minusProjector_gram : minusProjectorᴴ * minusProjector = minusProjector := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [minusProjector, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, map_ofNat]

theorem plusProjector_posSemidef : plusProjector.PosSemidef := by
  rw [← plusProjector_gram]
  exact Matrix.posSemidef_conjTranspose_mul_self _

theorem minusProjector_posSemidef : minusProjector.PosSemidef := by
  rw [← minusProjector_gram]
  exact Matrix.posSemidef_conjTranspose_mul_self _

theorem projectors_complementary : plusProjector + minusProjector = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [plusProjector, minusProjector, Matrix.one_apply]

theorem phaseFlip_mem_unitary : phaseFlip ∈ unitary (Mat (Fin 2)) := by
  apply Unitary.mem_iff.mpr
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    norm_num [phaseFlip, Matrix.mul_apply, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_apply, Fin.sum_univ_two, Matrix.one_apply]

theorem phaseFlip_transports_projector :
    phaseFlip * plusProjector * phaseFlipᴴ = minusProjector := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [phaseFlip, plusProjector, minusProjector, Matrix.mul_apply,
      Matrix.conjTranspose_apply, Fin.sum_univ_two]

theorem biasedDensity_clock_marginal :
    ptraceRight biasedDensity = !![9/25, 0; 0, 16/25] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [ptraceRight_apply, biasedDensity, biasedVector, Matrix.vecMulVec, Fin.sum_univ_two, map_ofNat]

theorem biasedDensity_receiver_marginal :
    ptraceLeft biasedDensity = !![9/25, 0; 0, 16/25] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [ptraceLeft_apply, biasedDensity, biasedVector, Matrix.vecMulVec, Fin.sum_univ_two, map_ofNat]

theorem phaseFlip_commutes_clock_marginal : Commute (ptraceRight biasedDensity) phaseFlip := by
  rw [biasedDensity_clock_marginal]
  change _ * _ = _ * _
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [phaseFlip, Matrix.mul_apply, Fin.sum_univ_two]

theorem witness_clock_weights :
    clockWeight biasedDensity plusProjector = 1/2 ∧
      clockWeight biasedDensity minusProjector = 1/2 := by
  simp only [clockWeight_eq_marginal, biasedDensity_clock_marginal]
  norm_num [plusProjector, minusProjector, Matrix.trace, Matrix.diag, Matrix.mul_apply,
    Fin.sum_univ_two]

theorem witness_conditional_readings :
    conditionalReading biasedDensity plusProjector plusProjector = 49/50 ∧
      conditionalReading biasedDensity minusProjector plusProjector = 1/50 := by
  simp only [conditionalReading, witness_clock_weights.1, witness_clock_weights.2]
  norm_num [jointWeight, biasedDensity, biasedVector, plusProjector, minusProjector,
    Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.vecMulVec,
    Matrix.kroneckerMap_apply, Fintype.sum_prod_type, Fin.sum_univ_two, map_ofNat]

theorem witness_receiver_invariant :
    ptraceLeft ((phaseFlip ⊗ₖ (1 : Mat (Fin 2))) * biasedDensity *
      (phaseFlip ⊗ₖ (1 : Mat (Fin 2)))ᴴ) = ptraceLeft biasedDensity :=
  receiver_marginal_invariant _ _ phaseFlip_mem_unitary

/-- An exact counterexample to inferring constant conditional readings from
unitarity, clock-marginal commutation, and an unchanged receiver marginal. -/
theorem witness_conditional_readings_differ :
    conditionalReading biasedDensity (phaseFlip * plusProjector * phaseFlipᴴ)
      plusProjector ≠ conditionalReading biasedDensity plusProjector plusProjector := by
  rw [phaseFlip_transports_projector, witness_conditional_readings.1,
    witness_conditional_readings.2]
  norm_num

end DistinctionsDynamics.ConditionalClock
