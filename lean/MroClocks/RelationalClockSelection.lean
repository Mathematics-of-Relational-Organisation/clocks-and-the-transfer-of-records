import MroClocks.RelationalPrediction

/-! # Conditional readings at a fixed relational clock event

Positive matrix certificates control actual event probabilities. A relative
Loewner error certificate bounds conditional error without an artificial inverse
small-event penalty. Exact finite states later witness shared clock weights and
different conditional receiver readings. Native generation of their phase
matrices and physical/self-triggered clock interpretation are separate results.
-/

namespace DistinctionsDynamics.RelationalClockSelection
open Matrix DistinctionsCore
open scoped BigOperators ComplexOrder MatrixOrder
noncomputable section
variable {D : Type*} [Fintype D] [DecidableEq D]

/-- The real probability weight of a supplied positive event. -/
def eventWeight (ρ : State D) (A : Mat D) : ℝ := (reading ρ A).re

/-- Interpreted only when the clock-event denominator is positive. -/
def conditionalEvent (ρ : State D) (H A : Mat D) : ℝ :=
  eventWeight ρ A / eventWeight ρ H

/-- Positivity and domination give the actual joint-event probability bound. -/
theorem dominated_event_bounds (ρ : State D) {H A : Mat D}
    (hA : A.PosSemidef) (hHA : (H-A).PosSemidef) :
    0 ≤ eventWeight ρ A ∧ eventWeight ρ A ≤ eventWeight ρ H := by
  have ha := (Complex.nonneg_iff.mp (trace_mul_nonneg ρ.posSemidef hA)).1
  have hd := (Complex.nonneg_iff.mp (trace_mul_nonneg ρ.posSemidef hHA)).1
  change 0 ≤ eventWeight ρ A at ha
  simp only [Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re] at hd
  exact ⟨ha, by exact sub_nonneg.mp hd⟩

/-- A zero clock event has zero actual positive numerator; no conditional law
is asserted on that branch. -/
theorem zero_clock_numerator (ρ : State D) {H A : Mat D}
    (hA : A.PosSemidef) (hHA : (H-A).PosSemidef)
    (hz : eventWeight ρ H = 0) : reading ρ A = 0 := by
  have hb := dominated_event_bounds ρ hA hHA
  have hr : (reading ρ A).re = 0 := by change eventWeight ρ A = 0; linarith
  exact Complex.ext hr (reading_im ρ hA.1)

/-- Zero weight annihilates the complete state and its support, not merely one
scalar receiver query. -/
theorem zero_clock_support (ρ : State D) {H : Mat D} (hH : H.PosSemidef)
    (hz : eventWeight ρ H = 0) : H * ρ.M = 0 ∧ H * suppProj ρ.M = 0 := by
  apply RelationalPrediction.zero_positive_reading_support ρ hH
  exact Complex.ext hz (reading_im ρ hH.1)

theorem conditional_event_bounds (ρ : State D) {H A : Mat D}
    (hA : A.PosSemidef) (hHA : (H-A).PosSemidef)
    (hp : 0 < eventWeight ρ H) :
    0 ≤ conditionalEvent ρ H A ∧ conditionalEvent ρ H A ≤ 1 := by
  have hb := dominated_event_bounds ρ hA hHA
  exact ⟨div_nonneg hb.1 hp.le, (div_le_one hp).mpr hb.2⟩

/-- Projective clock filtering supplies a positive dominated joint event even
when the receiver effect does not commute with the clock projection. -/
theorem projective_joint_effect (C E : Mat D) (hC : IsProj C)
    (hE : E.PosSemidef) (hEc : (1-E).PosSemidef) :
    (C * E * C).PosSemidef ∧ (C-C*E*C).PosSemidef := by
  constructor
  · simpa only [hC.isHermitian.eq] using hE.conjTranspose_mul_mul_same C
  · have h := hEc.conjTranspose_mul_mul_same C
    simpa only [hC.isHermitian.eq, Matrix.mul_sub, Matrix.sub_mul,
      Matrix.mul_one, hC.2] using h

/-- For commuting queries the filtered event is the ordinary joint product. -/
theorem projective_joint_eq_product (C E : Mat D) (hC : IsProj C)
    (hcomm : Commute C E) : C * E * C = C * E := by
  rw [Matrix.mul_assoc, ← hcomm.eq, ← Matrix.mul_assoc, hC.2]

/-- Matching a clock event is not sufficient: with the same positive clock
weight, conditional agreement is exactly agreement of the joint numerators. -/
theorem matched_clock_conditionals_iff (ρ σ : State D) (H A B : Mat D)
    (hp : 0 < eventWeight ρ H) (hclock : eventWeight ρ H = eventWeight σ H) :
    conditionalEvent ρ H A = conditionalEvent σ H B ↔
      eventWeight ρ A = eventWeight σ B := by
  simp only [conditionalEvent, ← hclock]
  exact div_left_inj₀ (ne_of_gt hp)

/-- A support-compressed operator certificate determines the conditional law
for every actual state satisfying that support constraint. -/
theorem conditional_from_support_certificate (ρ : State D) {P H A : Mat D}
    (hP : IsProj P) (hs : P * ρ.M = ρ.M) (α : ℝ)
    (hcertificate : P * (A-(α : ℂ) • H) * P = 0)
    (hp : 0 < eventWeight ρ H) : conditionalEvent ρ H A = α := by
  have hz : reading ρ (A-(α : ℂ) • H) = 0 := by
    rw [RelationalPrediction.supported_reading_compression ρ hP hs,
      hcertificate, reading_zero]
  have hr := congrArg Complex.re hz
  simp only [reading_sub, reading_smul, Complex.sub_re, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Complex.zero_re] at hr
  have he : eventWeight ρ A = α * eventWeight ρ H := by
    change (reading ρ A).re = α * (reading ρ H).re
    linarith
  rw [conditionalEvent, he, mul_div_cancel_right₀ _ (ne_of_gt hp)]

/-- Relative order error is the relevant conditional certificate. Unlike an
absolute numerator error, it does not require division by a lower mass bound. -/
theorem conditional_relative_error (ρ : State D) (H A B : Mat D) (ε : ℝ)
    (hp : 0 < eventWeight ρ H)
    (hupper : ((ε : ℂ) • H-(A-B)).PosSemidef)
    (hlower : ((ε : ℂ) • H+(A-B)).PosSemidef) :
    |conditionalEvent ρ H A-conditionalEvent ρ H B| ≤ ε := by
  have hu := (Complex.nonneg_iff.mp (trace_mul_nonneg ρ.posSemidef hupper)).1
  have hl := (Complex.nonneg_iff.mp (trace_mul_nonneg ρ.posSemidef hlower)).1
  change 0 ≤ (reading ρ ((ε : ℂ) • H-(A-B))).re at hu
  change 0 ≤ (reading ρ ((ε : ℂ) • H+(A-B))).re at hl
  simp only [reading_sub, reading_add, reading_smul, Complex.sub_re, Complex.add_re,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at hu hl
  have he : |eventWeight ρ A-eventWeight ρ B| ≤ ε * eventWeight ρ H := by
    apply abs_le.mpr
    constructor <;> dsimp [eventWeight] <;> linarith
  rw [conditionalEvent, conditionalEvent, ← sub_div, abs_div, abs_of_pos hp]
  exact (div_le_iff₀ hp).mpr he

section ExactWitness

/-- Integer edge vectors give an explicit positive decomposition of the
faithful two-qubit source; no matrix positivity is assumed. -/
def sourceEdges : Fin 4 → Fin 4 → ℂ :=
  ![![1,1,0,0], ![1,0,0,1], ![0,1,1,0], ![0,0,1,-1]]

def sourceMatrix : Mat (Fin 4) :=
  (1/20 : ℂ) • (Matrix.diagonal ![5,3,3,1] +
    ∑ j, Matrix.vecMulVec (sourceEdges j) (star (sourceEdges j)))

theorem sourceMatrix_closed : sourceMatrix =
    !![7/20,1/20,0,1/20; 1/20,1/4,1/20,0;
       0,1/20,1/4,-1/20; 1/20,0,-1/20,3/20] := by
  ext i j
  simp only [sourceMatrix, Matrix.smul_apply, smul_eq_mul, Matrix.add_apply,
    Matrix.sum_apply, Matrix.vecMulVec_apply, Pi.star_apply]
  fin_cases i <;> fin_cases j <;>
    norm_num [sourceEdges, Fin.sum_univ_four, Matrix.diagonal_apply]

def source : State (Fin 4) where
  M := sourceMatrix
  posSemidef := by
    apply Matrix.PosSemidef.smul
    · apply Matrix.PosSemidef.add
      · apply Matrix.PosSemidef.diagonal
        intro i
        fin_cases i <;> norm_num [Complex.nonneg_iff]
      · exact Matrix.posSemidef_sum _ fun j _ =>
          Matrix.posSemidef_vecMulVec_self_star (sourceEdges j)
    · norm_num [Complex.nonneg_iff]
  trace_one := by
    rw [sourceMatrix_closed]
    norm_num [Matrix.trace, Matrix.diag, Fin.sum_univ_four]

/-- The shared nontrivial clock event is the complement of the even Bell
projector. Its rank exceeds one, allowing a separate admitted receiver query. -/
def clockEvent : Mat (Fin 4) :=
  !![1/2,0,0,-1/2; 0,1,0,0; 0,0,1,0; -1/2,0,0,1/2]

def receiverEvent : Mat (Fin 4) :=
  !![0,0,0,0; 0,1/2,1/2,0; 0,1/2,1/2,0; 0,0,0,0]

theorem clockEvent_isProj : IsProj clockEvent := by
  constructor
  · ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [clockEvent, Matrix.conjTranspose_apply]
  · ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [clockEvent, Matrix.mul_apply, Fin.sum_univ_four]

theorem receiverEvent_isProj : IsProj receiverEvent := by
  constructor
  · ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [receiverEvent, Matrix.conjTranspose_apply]
  · ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [receiverEvent, Matrix.mul_apply, Fin.sum_univ_four]

/-- Receiver success lies entirely within clock admission; the complementary
admitted event is positive as well. -/
theorem receiverEvent_admitted : clockEvent * receiverEvent = receiverEvent ∧
    receiverEvent * clockEvent = receiverEvent ∧
    (clockEvent-receiverEvent).PosSemidef := by
  have hleft : clockEvent * receiverEvent = receiverEvent := by
    ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [clockEvent, receiverEvent, Matrix.mul_apply, Fin.sum_univ_four]
  have hright : receiverEvent * clockEvent = receiverEvent := by
    simpa only [Matrix.conjTranspose_mul, clockEvent_isProj.1.eq,
      receiverEvent_isProj.1.eq] using congrArg Matrix.conjTranspose hleft
  exact ⟨hleft, hright, (clockEvent_isProj.sub receiverEvent_isProj hleft).posSemidef⟩

/-- The fixed clock changes between the common source and both endpoints;
the source also supplies the baseline receiver probability. -/
theorem source_event_weights : eventWeight source clockEvent = 7/10 ∧
    eventWeight source receiverEvent = 3/10 := by
  constructor <;> unfold eventWeight reading source <;>
    change (sourceMatrix * _).trace.re = _ <;>
    rw [sourceMatrix_closed] <;>
    norm_num [clockEvent, receiverEvent, Matrix.trace, Matrix.diag,
      Matrix.mul_apply, Fin.sum_univ_four]

/-- The two phase matrices are the explicit endpoint representatives. Their
identification with the local native-flow parameters is analytical, not assumed
as a theorem in this module. -/
def phase (unequalWeights : Bool) : ℂ :=
  if unequalWeights then 1/2 + (Real.sqrt 3 : ℂ)/2 * Complex.I else 1

def phaseMatrix (unequalWeights : Bool) : Mat (Fin 4) :=
  Matrix.diagonal ![Complex.I, phase unequalWeights,
    star (phase unequalWeights), -Complex.I]

private theorem phase_norm (b : Bool) : star (phase b) * phase b = 1 := by
  have hs : (Real.sqrt 3 : ℂ)^2 = 3 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
  cases b <;> simp only [phase, Bool.false_eq_true, ↓reduceIte, star_one,
    star_add, star_div₀, star_ofNat, star_mul, Complex.star_def,
    Complex.conj_ofReal, Complex.conj_I]
  · norm_num
  · ring_nf
    norm_num [hs]

theorem phaseMatrix_gram (b : Bool) : (phaseMatrix b)ᴴ * phaseMatrix b = 1 := by
  have hz : (starRingEnd ℂ) (phase b) * phase b = 1 := phase_norm b
  have hz' : phase b * (starRingEnd ℂ) (phase b) = 1 := by rw [mul_comm, hz]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [phaseMatrix, Matrix.mul_apply, Fin.sum_univ_four, hz, hz']

def endpoint (b : Bool) : State (Fin 4) where
  M := phaseMatrix b * source.M * (phaseMatrix b)ᴴ
  posSemidef := source.posSemidef.mul_mul_conjTranspose_same (phaseMatrix b)
  trace_one := by
    rw [Matrix.trace_mul_cycle, phaseMatrix_gram, Matrix.one_mul, source.trace_one]

theorem endpoint_clock_weight (b : Bool) : eventWeight (endpoint b) clockEvent = 4/5 := by
  have hs := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
  unfold eventWeight reading endpoint
  change ((phaseMatrix b * sourceMatrix * (phaseMatrix b)ᴴ * clockEvent).trace).re = _
  rw [sourceMatrix_closed]
  cases b <;> norm_num [phaseMatrix, phase, clockEvent, Matrix.trace, Matrix.diag,
    Matrix.mul_apply, Fin.sum_univ_four]
  nlinarith

theorem endpoint_receiver_weight (b : Bool) :
    eventWeight (endpoint b) receiverEvent = if b then 9/40 else 3/10 := by
  have hs := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
  unfold eventWeight reading endpoint
  change ((phaseMatrix b * sourceMatrix * (phaseMatrix b)ᴴ * receiverEvent).trace).re = _
  rw [sourceMatrix_closed]
  cases b <;> norm_num [phaseMatrix, phase, receiverEvent, Matrix.trace, Matrix.diag,
    Matrix.mul_apply, Fin.sum_univ_four]
  nlinarith

/-- The same fixed, commuting clock and receiver yield different conditional
laws on two explicitly positive states with exactly the same clock weight. -/
theorem endpoint_conditional_laws (b : Bool) :
    conditionalEvent (endpoint b) clockEvent receiverEvent =
      if b then 9/32 else 3/8 := by
  rw [conditionalEvent, endpoint_clock_weight, endpoint_receiver_weight]
  cases b <;> norm_num

theorem matched_clock_does_not_determine_receiver :
    eventWeight (endpoint true) clockEvent = eventWeight (endpoint false) clockEvent ∧
    conditionalEvent (endpoint true) clockEvent receiverEvent ≠
      conditionalEvent (endpoint false) clockEvent receiverEvent := by
  rw [endpoint_clock_weight, endpoint_clock_weight, endpoint_conditional_laws,
    endpoint_conditional_laws]
  norm_num

end ExactWitness
end
end DistinctionsDynamics.RelationalClockSelection
