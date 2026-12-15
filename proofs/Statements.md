# Selected Lean statements

Volume VI · Clocks and the Transfer of Records

The types expose implicit arguments. Each axiom list includes transitive dependencies. Paths start in the directory containing the sibling packages.

## Chapter 1 · DistinctionsDynamics.RelationalClosure

Prerequisite source in Volume III · `native-dynamics-and-reachability/lean/DistinctionsDynamics/RelationalClosure.lean`

§1.4, after Theorem 1.6. Given perfect registration on the list, this bounds the total weight of reports outside it. The Gram matrix estimate of Theorem 1.7 is proved in the text.

~~~lean
@DistinctionsDynamics.RelationalClosure.aggregate_reliability : ∀ {ι : Type u_1} [inst : Fintype ι]
  [inst_1 : DecidableEq ι] {n : ℕ} {N : StarSubalgebra ℂ (DistinctionsCore.Mat ι)} {ρ : DistinctionsCore.State ι}
  {q r : Fin n → DistinctionsCore.Mat ι} {τ : ℝ},
  DistinctionsCore.IsCounter N ρ q τ →
    Distinctions.Registration.RegistersCounter N ρ q r →
      have d := 2 * Real.pi / (↑n * τ);
      have B := ↑n * Real.sinh d / Real.sinh (↑n * d);
      (1 - B) * (DistinctionsCore.reading ρ (∑ i, r i)).re ≤ (DistinctionsCore.reading ρ ((1 - ∑ j, q j) * ∑ i, r i)).re
~~~

Logical axioms · Classical.choice, Quot.sound, propext

## Chapter 2 · MroClocks.OperationalIdentification

[Source](../lean/MroClocks/OperationalIdentification.lean) · `clocks-and-the-transfer-of-records/lean/MroClocks/OperationalIdentification.lean`

§2.2. Matrix realisations of prefix events and binary endpoint laws. The chronological construction in Theorem 2.2 requires a separate argument.

~~~lean
@DistinctionsDynamics.OperationalIdentification.finiteRecordLaw_matrix_bridge : ∀ {A : Type u_1} [inst : Fintype A]
  [inst_1 : DecidableEq A] (p : A → ℝ) (hp : ∀ (a : A), 0 ≤ p a) (hs : ∑ a, p a = 1) (label : A → ℕ → Bool)
  (h : List Bool),
  DistinctionsCore.reading (DistinctionsDynamics.OperationalIdentification.lawState p hp hs)
      (DistinctionsDynamics.OperationalIdentification.eventProjection
        (DistinctionsDynamics.OperationalIdentification.prefixSet label h)) =
    ↑((DistinctionsDynamics.OperationalIdentification.finiteRecordLaw p hp hs label).weight h)
~~~

Logical axioms · Classical.choice, Quot.sound, propext

~~~lean
DistinctionsDynamics.OperationalIdentification.complete_binary_law_matrix_realization : ∀ (n : ℕ)
  (p : (Fin n → Bool) → ℝ),
  (∀ (w : Fin n → Bool), 0 ≤ p w) →
    ∑ w, p w = 1 →
      ∃ ρ,
        ρ.IsPure ∧
          DistinctionsCore.stageCost ρ = Real.log ↑(DistinctionsCore.dim (Fin n → Bool)) ∧
            ∀ (w : Fin n → Bool),
              DistinctionsCore.reading ρ
                  (DistinctionsDynamics.OperationalIdentification.eventProjection
                    (DistinctionsDynamics.OperationalIdentification.prefixSet
                      DistinctionsDynamics.OperationalIdentification.wordLabel (List.ofFn w))) =
                ↑(p w)
~~~

Logical axioms · Classical.choice, Quot.sound, propext

## 2.2 · MroClocks.OperationalIdentification

[Source](../lean/MroClocks/OperationalIdentification.lean) · `clocks-and-the-transfer-of-records/lean/MroClocks/OperationalIdentification.lean`

Multiplying the branch probabilities recovers the prefix mass. The text constructs and counts the native acts that realise the law.

~~~lean
@DistinctionsDynamics.OperationalIdentification.branchProduct_eq_prefixWeight : ∀ {A : Type u_1} [inst : Fintype A]
  (p : A → ℝ),
  (∀ (a : A), 0 ≤ p a) →
    ∑ a, p a = 1 →
      ∀ (label : A → ℕ → Bool) (h : List Bool),
        DistinctionsDynamics.OperationalIdentification.branchProduct p label h =
          DistinctionsDynamics.OperationalIdentification.prefixWeight p label h
~~~

Logical axioms · Classical.choice, Quot.sound, propext

## Chapter 2 · MroClocks.OperationalIdentification

[Source](../lean/MroClocks/OperationalIdentification.lean) · `clocks-and-the-transfer-of-records/lean/MroClocks/OperationalIdentification.lean`

Related calculation on recording. Overlap of a binary pure preparation with its dephased density.

~~~lean
@DistinctionsDynamics.OperationalIdentification.binary_unread_record_overlap : ∀ {q : ℝ} (hq : 0 ≤ q ∧ q ≤ 1),
  have ρ :=
    DistinctionsDynamics.OperationalIdentification.lawState
      (DistinctionsDynamics.OperationalIdentification.binaryWeights q) ⋯ ⋯;
  (ρ.M * DistinctionsCore.dephase ρ.M).trace = ↑(q ^ 2 + (1 - q) ^ 2)
~~~

Logical axioms · Classical.choice, Quot.sound, propext

## 3.1 · MroClocks.RelationalPrediction

[Source](../lean/MroClocks/RelationalPrediction.lean) · `clocks-and-the-transfer-of-records/lean/MroClocks/RelationalPrediction.lean`

A positive operator of zero expectation annihilates the support. The graph completion and the criterion for a common profile are proved in the text.

~~~lean
@DistinctionsDynamics.RelationalPrediction.zero_positive_reading_support : ∀ {ι : Type u_1} [inst : Fintype ι]
  [inst_1 : DecidableEq ι] (ρ : DistinctionsCore.State ι) {H : DistinctionsCore.Mat ι},
  Matrix.PosSemidef H → DistinctionsCore.reading ρ H = 0 → H * ρ.M = 0 ∧ H * DistinctionsCore.suppProj ρ.M = 0
~~~

Logical axioms · Classical.choice, Quot.sound, propext

## 3.2 · MroClocks.RelationalPrediction

[Source](../lean/MroClocks/RelationalPrediction.lean) · `clocks-and-the-transfer-of-records/lean/MroClocks/RelationalPrediction.lean`

Two compatible three-level states, the two-level clock projection, its weight 3/7, the Fourier weight 1/3 and the conditional cosine readings. The conversion from extent to phase is written.

~~~lean
DistinctionsDynamics.RelationalPrediction.qutrit_relations_do_not_determine_state : ∃ ρ τ,
  ρ ≠ τ ∧
    (DistinctionsCore.reading ρ DistinctionsDynamics.RelationalPrediction.qutritPenalty = 0 ∧
        DistinctionsCore.reading ρ DistinctionsDynamics.RelationalPrediction.qutritComponent = 6 / 7) ∧
      DistinctionsCore.reading τ DistinctionsDynamics.RelationalPrediction.qutritPenalty = 0 ∧
        DistinctionsCore.reading τ DistinctionsDynamics.RelationalPrediction.qutritComponent = 6 / 7
~~~

Logical axioms · Classical.choice, Quot.sound, propext

~~~lean
DistinctionsDynamics.RelationalPrediction.alignedClock_isProj : ∀ (u : ℂ),
  u * star u = 1 → DistinctionsCore.IsProj (DistinctionsDynamics.RelationalPrediction.alignedClock u)
~~~

Logical axioms · Classical.choice, Quot.sound, propext

~~~lean
DistinctionsDynamics.RelationalPrediction.alignedClock_compression : ∀ (u : ℂ),
  u * star u = 1 →
    DistinctionsDynamics.RelationalPrediction.qutritFiber.conjTranspose *
          Matrix.kroneckerMap (fun x1 x2 => x1 * x2) (DistinctionsDynamics.RelationalPrediction.alignedClock u) 1 *
        DistinctionsDynamics.RelationalPrediction.qutritFiber =
      (1 / 2) • DistinctionsDynamics.RelationalPrediction.fiberFirst
~~~

Logical axioms · Classical.choice, Quot.sound, propext

~~~lean
DistinctionsDynamics.RelationalPrediction.alignedClock_reading : ∀
  (ρ : DistinctionsCore.State DistinctionsDynamics.RelationalPrediction.QutritPair),
  DistinctionsCore.reading ρ DistinctionsDynamics.RelationalPrediction.qutritPenalty = 0 →
    DistinctionsCore.reading ρ DistinctionsDynamics.RelationalPrediction.qutritComponent = 6 / 7 →
      ∀ (u : ℂ),
        u * star u = 1 →
          DistinctionsCore.reading ρ
                (Matrix.kroneckerMap (fun x1 x2 => x1 * x2) (DistinctionsDynamics.RelationalPrediction.alignedClock u)
                  1) =
              3 / 7 ∧
            DistinctionsDynamics.ConditionalClock.conditionalReading ρ.M
                (DistinctionsDynamics.RelationalPrediction.alignedClock u)
                DistinctionsDynamics.RelationalPrediction.receiverEffect =
              1 / 2 + ↑√2 * (u + star u) / 6
~~~

Logical axioms · Classical.choice, Quot.sound, propext

~~~lean
DistinctionsDynamics.RelationalPrediction.alignedClock_cosine : ∀
  (ρ : DistinctionsCore.State DistinctionsDynamics.RelationalPrediction.QutritPair),
  DistinctionsCore.reading ρ DistinctionsDynamics.RelationalPrediction.qutritPenalty = 0 →
    DistinctionsCore.reading ρ DistinctionsDynamics.RelationalPrediction.qutritComponent = 6 / 7 →
      ∀ (θ : ℝ),
        DistinctionsDynamics.ConditionalClock.conditionalReading ρ.M
            (DistinctionsDynamics.RelationalPrediction.alignedClock
              (DistinctionsDynamics.RelationalPrediction.scalarPhase (-θ)))
            DistinctionsDynamics.RelationalPrediction.receiverEffect =
          1 / 2 + ↑√2 * ↑(Real.cos θ) / 3
~~~

Logical axioms · Classical.choice, Quot.sound, propext

~~~lean
DistinctionsDynamics.RelationalPrediction.qutrit_relations_determine_query : ∀
  (ρ : DistinctionsCore.State DistinctionsDynamics.RelationalPrediction.QutritPair),
  DistinctionsCore.reading ρ DistinctionsDynamics.RelationalPrediction.qutritPenalty = 0 →
    DistinctionsCore.reading ρ DistinctionsDynamics.RelationalPrediction.qutritComponent = 6 / 7 →
      ∀ (u v : ℂ),
        u * star u = 1 →
          v * star v = 1 →
            DistinctionsCore.reading ρ
                  (Matrix.kroneckerMap (fun x1 x2 => x1 * x2)
                    (DistinctionsDynamics.RelationalPrediction.clockEffect u v) 1) =
                1 / 3 ∧
              DistinctionsDynamics.ConditionalClock.conditionalReading ρ.M
                  (DistinctionsDynamics.RelationalPrediction.clockEffect u v)
                  DistinctionsDynamics.RelationalPrediction.receiverEffect =
                3 / 7 + ↑√2 * (u + star u) / 7
~~~

Logical axioms · Classical.choice, Quot.sound, propext

~~~lean
DistinctionsDynamics.RelationalPrediction.qutrit_conditional_cosine : ∀
  (ρ : DistinctionsCore.State DistinctionsDynamics.RelationalPrediction.QutritPair),
  DistinctionsCore.reading ρ DistinctionsDynamics.RelationalPrediction.qutritPenalty = 0 →
    DistinctionsCore.reading ρ DistinctionsDynamics.RelationalPrediction.qutritComponent = 6 / 7 →
      ∀ (θ : ℝ),
        DistinctionsDynamics.ConditionalClock.conditionalReading ρ.M
            (DistinctionsDynamics.RelationalPrediction.clockEffect
              (DistinctionsDynamics.RelationalPrediction.scalarPhase θ)
              (DistinctionsDynamics.RelationalPrediction.scalarPhase (2 * θ)))
            DistinctionsDynamics.RelationalPrediction.receiverEffect =
          3 / 7 + 2 * ↑√2 / 7 * ↑(Real.cos θ)
~~~

Logical axioms · Classical.choice, Quot.sound, propext

## 3.3 · DistinctionsDynamics.ClockRecovery

Prerequisite source in Volume III · `native-dynamics-and-reachability/lean/DistinctionsDynamics/ClockRecovery.lean`

Controlled recovery on the stated branches and its unread-state mean. The qutrit induction and resource count need the construction.

~~~lean
@DistinctionsDynamics.ClockRecovery.compilerReflection_transports : ∀ {D : Type u_1} [inst : Fintype D]
  [inst_1 : DecidableEq D] {s v : D → ℂ} {β : ℝ},
  star s ⬝ᵥ s = 1 →
    star v ⬝ᵥ s = ↑β → β ≠ 1 → Matrix.mulVec (DistinctionsDynamics.ClockRecovery.compilerReflection s v β) s = v
~~~

Logical axioms · Classical.choice, Quot.sound, propext

~~~lean
@DistinctionsDynamics.ClockRecovery.compiled_recovery_mean : ∀ {D : Type u_1} [inst : Fintype D]
  [inst_1 : DecidableEq D] {B : Type u_2} [inst_2 : Fintype B] [inst_3 : DecidableEq B] (s v : B → D → ℂ) (β : B → ℝ)
  (hs : ∀ (b : B), star (s b) ⬝ᵥ s b = 1),
  (∀ (b : B), star (v b) ⬝ᵥ v b = 1) →
    (∀ (b : B), star (v b) ⬝ᵥ s b = ↑(β b)) →
      (∀ (b : B), β b ≠ 1 ∨ s b = v b) →
        ∀ (σ : DistinctionsCore.State B),
          DistinctionsCore.likeness (DistinctionsDynamics.ClockRecovery.recordedState s hs σ)
              (DistinctionsDynamics.ClockRecovery.compiledRecovery s v β) =
            DistinctionsDynamics.ClockRecovery.nativeDiagonalMean σ β
~~~

Logical axioms · Classical.choice, Quot.sound, propext

~~~lean
@DistinctionsDynamics.ClockRecovery.controlled_compiler : ∀ {D : Type u_1} [inst : Fintype D] [inst_1 : DecidableEq D]
  {B : Type u_2} [inst_2 : Fintype B] [inst_3 : DecidableEq B] (s v : B → D → ℂ) (β : B → ℝ),
  (∀ (b : B), star (s b) ⬝ᵥ s b = 1) →
    (∀ (b : B), star (v b) ⬝ᵥ v b = 1) →
      (∀ (b : B), star (v b) ⬝ᵥ s b = ↑(β b)) →
        (∀ (b : B), β b ≠ 1 ∨ s b = v b) →
          Matrix.IsHermitian (DistinctionsDynamics.ClockRecovery.compiledRecovery s v β) ∧
            DistinctionsDynamics.ClockRecovery.compiledRecovery s v β *
                  DistinctionsDynamics.ClockRecovery.compiledRecovery s v β =
                1 ∧
              DistinctionsDynamics.ClockRecovery.compiledRecovery s v β *
                    DistinctionsDynamics.ClockRecovery.branchEmbedding s =
                  DistinctionsDynamics.ClockRecovery.branchEmbedding v ∧
                (DistinctionsDynamics.ClockRecovery.branchEmbedding s).conjTranspose *
                      DistinctionsDynamics.ClockRecovery.compiledRecovery s v β *
                    DistinctionsDynamics.ClockRecovery.branchEmbedding s =
                  Matrix.diagonal fun b => ↑(β b)
~~~

Logical axioms · Classical.choice, Quot.sound, propext

~~~lean
@DistinctionsDynamics.ClockRecovery.controlled_preserves_records : ∀ {D : Type u_1} [inst : Fintype D]
  [inst_1 : DecidableEq D] {B : Type u_2} [inst_2 : Fintype B] [inst_3 : DecidableEq B] (H : B → DistinctionsCore.Mat D)
  (f : B → ℂ), Commute (DistinctionsDynamics.ClockRecovery.controlled H) (Matrix.diagonal fun x => f x.1)
~~~

Logical axioms · Classical.choice, Quot.sound, propext

## 1.1 · MroClocks.SignalTiming

[Source](../lean/MroClocks/SignalTiming.lean) · `clocks-and-the-transfer-of-records/lean/MroClocks/SignalTiming.lean`

Timing ambiguity, positive allocations and the extra symmetry condition.

~~~lean
DistinctionsDynamics.SignalTiming.distinct_arrivals_same_endpoints : ∀ (N d₁ d₂ : ℕ),
  0 < d₁ →
    ∀ (h₁ : d₁ < d₂) (h₂ : d₂ ≤ N),
      DistinctionsDynamics.SignalTiming.arrivalTrace N d₁ ⟨0, ⋯⟩ =
          DistinctionsDynamics.SignalTiming.arrivalTrace N d₂ ⟨0, ⋯⟩ ∧
        DistinctionsDynamics.SignalTiming.arrivalTrace N d₁ ⟨N, ⋯⟩ =
            DistinctionsDynamics.SignalTiming.arrivalTrace N d₂ ⟨N, ⋯⟩ ∧
          (DistinctionsDynamics.SignalTiming.arrivalTrace N d₁ ⟨d₁, ⋯⟩).received ≠
            (DistinctionsDynamics.SignalTiming.arrivalTrace N d₂ ⟨d₁, ⋯⟩).received
~~~

Logical axioms · Quot.sound, propext

~~~lean
DistinctionsDynamics.SignalTiming.positive_allocations_iff : ∀ (e : DistinctionsDynamics.SignalTiming.EchoRecord)
  (remote offset : ℝ),
  0 < e.outward remote offset ∧ 0 < e.inward remote offset ↔
    e.emission - remote < offset ∧ offset < e.reception - remote
~~~

Logical axioms · Classical.choice, Quot.sound, propext

~~~lean
DistinctionsDynamics.SignalTiming.symmetric_allocation_iff : ∀ (e : DistinctionsDynamics.SignalTiming.EchoRecord)
  (remote offset : ℝ),
  e.outward remote offset = e.inward remote offset ↔ remote + offset = (e.emission + e.reception) / 2
~~~

Logical axioms · Classical.choice, Quot.sound, propext

## 1.2 · MroClocks.ConditionalClock

[Source](../lean/MroClocks/ConditionalClock.lean) · `clocks-and-the-transfer-of-records/lean/MroClocks/ConditionalClock.lean`

Pullback of a conditional reading when the clock unitary commutes with the clock marginal. The Schmidt argument and the characterisation of nonconstant histories use the cited result.

~~~lean
@DistinctionsDynamics.ConditionalClock.conditionalReading_pullback : ∀ {α : Type u_1} {β : Type u_2} [inst : Fintype α]
  [inst_1 : DecidableEq α] [inst_2 : Fintype β] [inst_3 : DecidableEq β] (ρ : DistinctionsCore.Mat (α × β))
  (U B : DistinctionsCore.Mat α) (A : DistinctionsCore.Mat β),
  U ∈ unitary (DistinctionsCore.Mat α) →
    Commute (DistinctionsCore.ptraceRight ρ) U →
      DistinctionsDynamics.ConditionalClock.conditionalReading ρ (U * B * Matrix.conjTranspose U) A =
        DistinctionsDynamics.ConditionalClock.jointWeight
            (Matrix.kroneckerMap (fun x1 x2 => x1 * x2) (Matrix.conjTranspose U) 1 * ρ *
              Matrix.kroneckerMap (fun x1 x2 => x1 * x2) U 1)
            B A /
          DistinctionsDynamics.ConditionalClock.clockWeight ρ B
~~~

Logical axioms · Classical.choice, Quot.sound, propext

## Chapter 1 · MroClocks.ConditionalClock

[Source](../lean/MroClocks/ConditionalClock.lean) · `clocks-and-the-transfer-of-records/lean/MroClocks/ConditionalClock.lean`

§1.2. Invariance of the unread marginal under a local clock unitary and a numerical example of distinct conditional readings.

~~~lean
@DistinctionsDynamics.ConditionalClock.marginalLogUnitary_receiver_invariant : ∀ {α : Type u_1} {β : Type u_2}
  [inst : Fintype α] [inst_1 : DecidableEq α] [inst_2 : Fintype β] [inst_3 : DecidableEq β]
  (ρ : DistinctionsCore.Mat (α × β)) (t : ℝ),
  DistinctionsCore.ptraceLeft
      (Matrix.kroneckerMap (fun x1 x2 => x1 * x2) (DistinctionsDynamics.ConditionalClock.marginalLogUnitary ρ t) 1 * ρ *
        (Matrix.kroneckerMap (fun x1 x2 => x1 * x2) (DistinctionsDynamics.ConditionalClock.marginalLogUnitary ρ t)
            1).conjTranspose) =
    DistinctionsCore.ptraceLeft ρ
~~~

Logical axioms · Classical.choice, Quot.sound, propext

~~~lean
DistinctionsDynamics.ConditionalClock.witness_conditional_readings : DistinctionsDynamics.ConditionalClock.conditionalReading
      DistinctionsDynamics.ConditionalClock.biasedDensity DistinctionsDynamics.ConditionalClock.plusProjector
      DistinctionsDynamics.ConditionalClock.plusProjector =
    49 / 50 ∧
  DistinctionsDynamics.ConditionalClock.conditionalReading DistinctionsDynamics.ConditionalClock.biasedDensity
      DistinctionsDynamics.ConditionalClock.minusProjector DistinctionsDynamics.ConditionalClock.plusProjector =
    1 / 50
~~~

Logical axioms · Classical.choice, Quot.sound, propext

## Chapter 2 · MroClocks.RelationalClockSelection

[Source](../lean/MroClocks/RelationalClockSelection.lean) · `clocks-and-the-transfer-of-records/lean/MroClocks/RelationalClockSelection.lean`

A sufficient condition for a fixed conditional ratio on a given support. Proposition 2.5 uses a common denominator and is proved in the text.

~~~lean
@DistinctionsDynamics.RelationalClockSelection.conditional_from_support_certificate : ∀ {D : Type u_1}
  [inst : Fintype D] [inst_1 : DecidableEq D] (ρ : DistinctionsCore.State D) {P H A : DistinctionsCore.Mat D},
  DistinctionsCore.IsProj P →
    P * ρ.M = ρ.M →
      ∀ (α : ℝ),
        P * (A - ↑α • H) * P = 0 →
          0 < DistinctionsDynamics.RelationalClockSelection.eventWeight ρ H →
            DistinctionsDynamics.RelationalClockSelection.conditionalEvent ρ H A = α
~~~

Logical axioms · Classical.choice, Quot.sound, propext

## 2.7 · MroClocks.RelationalClockSelection

[Source](../lean/MroClocks/RelationalClockSelection.lean) · `clocks-and-the-transfer-of-records/lean/MroClocks/RelationalClockSelection.lean`

The two operator inequalities imply the conditional error bound on every input of positive event weight. The sharp converse uses the cited result.

~~~lean
@DistinctionsDynamics.RelationalClockSelection.conditional_relative_error : ∀ {D : Type u_1} [inst : Fintype D]
  [inst_1 : DecidableEq D] (ρ : DistinctionsCore.State D) (H A B : DistinctionsCore.Mat D) (ε : ℝ),
  0 < DistinctionsDynamics.RelationalClockSelection.eventWeight ρ H →
    Matrix.PosSemidef (↑ε • H - (A - B)) →
      Matrix.PosSemidef (↑ε • H + (A - B)) →
        |DistinctionsDynamics.RelationalClockSelection.conditionalEvent ρ H A -
              DistinctionsDynamics.RelationalClockSelection.conditionalEvent ρ H B| ≤
          ε
~~~

Logical axioms · Classical.choice, Quot.sound, propext

## 2.6 · MroClocks.RelationalClockSelection

[Source](../lean/MroClocks/RelationalClockSelection.lean) · `clocks-and-the-transfer-of-records/lean/MroClocks/RelationalClockSelection.lean`

The two endpoint tables have equal clock weight and conditional probabilities 9/32 and 3/8. The native evolution and writers are derived in the text.

~~~lean
DistinctionsDynamics.RelationalClockSelection.matched_clock_does_not_determine_receiver : DistinctionsDynamics.RelationalClockSelection.eventWeight
      (DistinctionsDynamics.RelationalClockSelection.endpoint true)
      DistinctionsDynamics.RelationalClockSelection.clockEvent =
    DistinctionsDynamics.RelationalClockSelection.eventWeight
      (DistinctionsDynamics.RelationalClockSelection.endpoint false)
      DistinctionsDynamics.RelationalClockSelection.clockEvent ∧
  DistinctionsDynamics.RelationalClockSelection.conditionalEvent
      (DistinctionsDynamics.RelationalClockSelection.endpoint true)
      DistinctionsDynamics.RelationalClockSelection.clockEvent
      DistinctionsDynamics.RelationalClockSelection.receiverEvent ≠
    DistinctionsDynamics.RelationalClockSelection.conditionalEvent
      (DistinctionsDynamics.RelationalClockSelection.endpoint false)
      DistinctionsDynamics.RelationalClockSelection.clockEvent
      DistinctionsDynamics.RelationalClockSelection.receiverEvent
~~~

Logical axioms · Classical.choice, Quot.sound, propext

~~~lean
DistinctionsDynamics.RelationalClockSelection.endpoint_conditional_laws : ∀ (b : Bool),
  DistinctionsDynamics.RelationalClockSelection.conditionalEvent
      (DistinctionsDynamics.RelationalClockSelection.endpoint b)
      DistinctionsDynamics.RelationalClockSelection.clockEvent
      DistinctionsDynamics.RelationalClockSelection.receiverEvent =
    if b = true then 9 / 32 else 3 / 8
~~~

Logical axioms · Classical.choice, Quot.sound, propext

## 3.4 · MroClocks.RecordCapacity

[Source](../lean/MroClocks/RecordCapacity.lean) · `clocks-and-the-transfer-of-records/lean/MroClocks/RecordCapacity.lean`

Bounds on the number of perfectly decoded labels and on success given a bound on the largest prior. The sharper sum over the largest priors uses the cited result.

~~~lean
@DistinctionsDynamics.RecordCapacity.perfect_decoding_cardinality : ∀ {D : Type u_1} {H : Type u_2} [inst : Fintype D]
  [inst_1 : DecidableEq D] [inst_2 : Fintype H] [DecidableEq H] (p : H → ℝ) (ρ : H → DistinctionsCore.State D)
  (E : H → DistinctionsCore.Mat D),
  (∀ (h : H), Matrix.PosSemidef (E h)) →
    ∑ h, E h = 1 →
      (∀ (h : H), 0 < p h) →
        ∑ h, p h = 1 → DistinctionsDynamics.RecordCapacity.decodingSuccess p ρ E = 1 → Fintype.card H ≤ Fintype.card D
~~~

Logical axioms · Classical.choice, Quot.sound, propext

~~~lean
@DistinctionsDynamics.RecordCapacity.decodingSuccess_le_maxPrior_dimension : ∀ {D : Type u_1} {H : Type u_2}
  [inst : Fintype D] [inst_1 : DecidableEq D] [inst_2 : Fintype H] [DecidableEq H] (p : H → ℝ)
  (ρ : H → DistinctionsCore.State D) (E : H → DistinctionsCore.Mat D),
  (∀ (h : H), Matrix.PosSemidef (E h)) →
    ∑ h, E h = 1 →
      ∀ (q : ℝ),
        0 ≤ q → (∀ (h : H), p h ≤ q) → DistinctionsDynamics.RecordCapacity.decodingSuccess p ρ E ≤ q * ↑(Fintype.card D)
~~~

Logical axioms · Classical.choice, Quot.sound, propext

~~~lean
@DistinctionsDynamics.RecordCapacity.sequence_decoding_capacity : ∀ {D : Type u_1} {H : Type u_2} [inst : Fintype D]
  [inst_1 : DecidableEq D] [inst_2 : Fintype H] [DecidableEq H] (p : H → ℝ) (ρ : H → DistinctionsCore.State D)
  (E : H → DistinctionsCore.Mat D),
  (∀ (h : H), Matrix.PosSemidef (E h)) →
    ∑ h, E h = 1 →
      ∀ (q δ : ℝ) (N : ℕ),
        0 ≤ q →
          (∀ (h : H), p h ≤ q ^ N) →
            1 - δ ≤ DistinctionsDynamics.RecordCapacity.decodingSuccess p ρ E → 1 - δ ≤ q ^ N * ↑(Fintype.card D)
~~~

Logical axioms · Classical.choice, Quot.sound, propext

## 3.7 · DistinctionsDynamics.AutonomousProgram

Prerequisite source in Volume III · `native-dynamics-and-reachability/lean/DistinctionsDynamics/AutonomousProgram.lean`

Fourier and room identities for the supplied programme. See the text for the compilation argument.

~~~lean
@DistinctionsDynamics.AutonomousProgram.fourierMatrix_gram : ∀ {N : ℕ} [inst : NeZero N],
  (DistinctionsDynamics.AutonomousProgram.fourierMatrix N).conjTranspose *
      DistinctionsDynamics.AutonomousProgram.fourierMatrix N =
    1
~~~

Logical axioms · Classical.choice, Quot.sound, propext

~~~lean
@DistinctionsDynamics.AutonomousProgram.fourier_diagonal_shift : ∀ {N : ℕ} [inst : NeZero N],
  (DistinctionsDynamics.AutonomousProgram.fourierMatrix N * Matrix.diagonal fun j => ZMod.stdAddChar (-j)) *
      (DistinctionsDynamics.AutonomousProgram.fourierMatrix N).conjTranspose =
    fun target position => if target = position + 1 then 1 else 0
~~~

Logical axioms · Classical.choice, Quot.sound, propext

~~~lean
@DistinctionsDynamics.AutonomousProgram.native_room_weight_preserved : ∀ {E : Type u_1} {D : Type u_2}
  [inst : Fintype E] [inst_1 : DecidableEq E] [inst_2 : Fintype D] [inst_3 : DecidableEq D] (U V : Matrix E D ℂ)
  (hU : U.conjTranspose * U = 1) (rho : DistinctionsCore.State D) (c : ℂ),
  V.conjTranspose * U = c • 1 →
    ∀ (family : StarSubalgebra ℂ (DistinctionsCore.Mat E)),
      V * V.conjTranspose ∈ family →
        ∀ (t : ℝ),
          DistinctionsCore.reading
              (DistinctionsCore.actState family (DistinctionsDynamics.AutonomousProgram.embeddedState U hU rho) t)
              (V * V.conjTranspose) =
            c * star c
~~~

Logical axioms · Classical.choice, Quot.sound, propext

## 3.7 · MroClocks.ControllerWindow

[Source](../lean/MroClocks/ControllerWindow.lean) · `clocks-and-the-transfer-of-records/lean/MroClocks/ControllerWindow.lean`

The history isometry, the reduced data mixture and the error in a reading given concentration in the specified window. The text derives the concentration estimate.

~~~lean
@DistinctionsDynamics.ControllerWindow.historyEmbedding_isometry : ∀ {L : Type u_1} {D : Type u_2} [inst : Fintype L]
  [inst_1 : Fintype D] [inst_2 : DecidableEq D] (a : L → ℂ) (U : L → DistinctionsCore.Mat D),
  ∑ l, Complex.normSq (a l) = 1 →
    (∀ (l : L), Matrix.conjTranspose (U l) * U l = 1) →
      (DistinctionsDynamics.ControllerWindow.historyEmbedding a U).conjTranspose *
          DistinctionsDynamics.ControllerWindow.historyEmbedding a U =
        1
~~~

Logical axioms · Classical.choice, Quot.sound, propext

~~~lean
@DistinctionsDynamics.ControllerWindow.history_data_marginal : ∀ {L : Type u_1} {D : Type u_2} [inst : Fintype L]
  [inst_1 : DecidableEq L] [inst_2 : Fintype D] [inst_3 : DecidableEq D] (a : L → ℂ) (U : L → DistinctionsCore.Mat D)
  (ρ : DistinctionsCore.Mat D),
  DistinctionsCore.ptraceLeft
      (DistinctionsDynamics.ControllerWindow.historyEmbedding a U * ρ *
        (DistinctionsDynamics.ControllerWindow.historyEmbedding a U).conjTranspose) =
    ∑ l, ↑(Complex.normSq (a l)) • (U l * ρ * Matrix.conjTranspose (U l))
~~~

Logical axioms · Classical.choice, Quot.sound, propext

~~~lean
@DistinctionsDynamics.ControllerWindow.history_unread_effect_error : ∀ {L : Type u_1} {D : Type u_2} [inst : Fintype L]
  [inst_1 : DecidableEq L] [inst_2 : Fintype D] [inst_3 : DecidableEq D] (a : L → ℂ) (U : L → DistinctionsCore.Mat D)
  (ha : ∑ l, Complex.normSq (a l) = 1) (hU : ∀ (l : L), Matrix.conjTranspose (U l) * U l = 1)
  (ρ : DistinctionsCore.State D) (E : DistinctionsCore.Mat D),
  Matrix.PosSemidef E →
    Matrix.PosSemidef (1 - E) →
      ∀ (good : Finset L) (c : ℝ),
        0 ≤ c ∧ c ≤ 1 →
          (∀ l ∈ good, (U l * ρ.M * Matrix.conjTranspose (U l) * E).trace.re = c) →
            |(DistinctionsCore.ptraceLeft (DistinctionsDynamics.ControllerWindow.historyState a U ha hU ρ).M *
                        E).trace.re -
                  c| ≤
              DistinctionsDynamics.ControllerWindow.outsideMass (fun l => Complex.normSq (a l)) good
~~~

Logical axioms · Classical.choice, Quot.sound, propext

## 6.2 · MroClocks.Receiver

[Source](../lean/MroClocks/Receiver.lean) · `clocks-and-the-transfer-of-records/lean/MroClocks/Receiver.lean`

The contact recurrence, period, fourteen representatives, initial split and separating codes. Both lower bounds are proved in the text.

~~~lean
Organization.Receiver.complete : ∀ (u v w : CfD.History.K),
  Organization.Receiver.record (u, v, w) ∈ Organization.Receiver.records
~~~

Logical axioms · Classical.choice, Quot.sound, propext

~~~lean
Organization.Receiver.size_and_split : Organization.Receiver.records.length = 14 ∧
  (List.filter (fun s => s[0]? == some 0) Organization.Receiver.records).length = 9
~~~

Logical axioms · Classical.choice, Quot.sound, propext

~~~lean
Organization.Receiver.six_fixed : (List.map (List.take 6) Organization.Receiver.records).Nodup
~~~

Logical axioms · Classical.choice, Quot.sound, propext

~~~lean
Organization.Receiver.five_adaptive : (List.map Organization.Receiver.adaptive Organization.Receiver.records).Nodup
~~~

Logical axioms · Classical.choice, Quot.sound, propext

~~~lean
Organization.Receiver.contact : ∀ (i : Bool) (x : CfD.Network.X),
  CfD.Network.triple (CommonDynamics.advance i x) = Organization.Receiver.step (CfD.Network.triple x)
~~~

Logical axioms · Classical.choice, Quot.sound, propext

~~~lean
Organization.Receiver.periodic : ∀ (x : Organization.Receiver.Triple), Organization.Receiver.step^[8] x = x
~~~

Logical axioms · Classical.choice, Quot.sound, propext

## Chapter 6 · Applications.Conditions

[Source](../lean/Applications/Conditions.lean) · `clocks-and-the-transfer-of-records/lean/Applications/Conditions.lean`

Tests at the reference preparation and under a supplied law.

~~~lean
DistinctionsDynamics.Conditions.at_origin : ∀ (q : CfD.Network.X → Bool),
  DistinctionsCore.reading DistinctionsDynamics.Conditions.presentState (Distinctions.BinaryStage.event q) =
    if q CfD.Network.origin = true then 1 else 0
~~~

Logical axioms · Classical.choice, Quot.sound, propext

~~~lean
DistinctionsDynamics.Conditions.split_readings : DistinctionsCore.reading DistinctionsDynamics.Conditions.presentState
      (Distinctions.BinaryStage.event (DistinctionsDynamics.Conditions.receives CfD.Network.Route.F)) =
    0 ∧
  DistinctionsCore.reading DistinctionsDynamics.Conditions.presentState
      (Distinctions.BinaryStage.event (DistinctionsDynamics.Conditions.receives CfD.Network.Route.G)) =
    1
~~~

Logical axioms · Classical.choice, Quot.sound, propext

~~~lean
DistinctionsDynamics.Conditions.genuine : ∀ (i : CfD.Network.Route),
  DistinctionsCore.IsDistinction (Distinctions.BinaryStage.signTest (DistinctionsDynamics.Conditions.receives i))
~~~

Logical axioms · Classical.choice, Quot.sound, propext

~~~lean
DistinctionsDynamics.Conditions.common_event : Distinctions.BinaryStage.event
    (DistinctionsDynamics.Conditions.receives CfD.Network.Route.A) =
  Distinctions.BinaryStage.event (DistinctionsDynamics.Conditions.receives CfD.Network.Route.C)
~~~

Logical axioms · Classical.choice, Quot.sound, propext

~~~lean
DistinctionsDynamics.Conditions.inactive : ∀ (i : CfD.Network.Route),
  ¬DistinctionsCore.IsReader
      (StarAlgebra.adjoin ℂ {Distinctions.BinaryStage.signTest (DistinctionsDynamics.Conditions.receives i)})
      DistinctionsDynamics.Conditions.presentState
~~~

Logical axioms · Classical.choice, Quot.sound, propext

~~~lean
DistinctionsDynamics.Conditions.stationary : ∀ N ≤ DistinctionsCore.diagonals,
  ∀ (t : ℝ),
    DistinctionsCore.actState N DistinctionsDynamics.Conditions.presentState t =
      DistinctionsDynamics.Conditions.presentState
~~~

Logical axioms · Classical.choice, Quot.sound, propext

~~~lean
DistinctionsDynamics.Conditions.supplied_law : ∀ (t : ℝ) (ht : t ∈ Set.Icc 0 1),
  DistinctionsCore.reading (Distinctions.BinaryStage.probabilityState (DistinctionsDynamics.Conditions.weight t) ⋯ ⋯)
      (Distinctions.BinaryStage.event DistinctionsDynamics.Conditions.branch) =
    ↑t
~~~

Logical axioms · Classical.choice, Quot.sound, propext

## Chapter 6 · Applications.NativeContacts

[Source](../lean/Applications/NativeContacts.lean) · `clocks-and-the-transfer-of-records/lean/Applications/NativeContacts.lean`

Native implementation of the specified contacts and discrimination at the selected endpoints.

~~~lean
DistinctionsDynamics.NativeContacts.distinction : ∀ (i : CfD.Network.Edge),
  DistinctionsCore.IsDistinction (DistinctionsDynamics.NativeContacts.gate i)
~~~

Logical axioms · Classical.choice, Quot.sound, propext

~~~lean
DistinctionsDynamics.NativeContacts.mean : ∀ (r : ↑DistinctionsDynamics.NativeContacts.Bias) (x : CfD.Network.X)
  (i : CfD.Network.Edge),
  CfD.Network.hit x i ≠ x →
    DistinctionsCore.likeness (DistinctionsDynamics.NativeContacts.encode r x)
        (DistinctionsDynamics.NativeContacts.gate i) =
      ↑r
~~~

Logical axioms · Classical.choice, Quot.sound, propext

~~~lean
DistinctionsDynamics.NativeContacts.transport : ∀ (r : ↑DistinctionsDynamics.NativeContacts.Bias) (x : CfD.Network.X)
  (i : CfD.Network.Edge),
  DistinctionsDynamics.NativeContacts.gate i * (DistinctionsDynamics.NativeContacts.encode r x).M *
      DistinctionsDynamics.NativeContacts.gate i =
    (DistinctionsDynamics.NativeContacts.encode r (CfD.Network.hit x i)).M
~~~

Logical axioms · Classical.choice, Quot.sound, propext

~~~lean
DistinctionsDynamics.NativeContacts.contact : ∀ (r : ↑DistinctionsDynamics.NativeContacts.Bias) (x : CfD.Network.X)
  (i : CfD.Network.Edge),
  DistinctionsDynamics.NativeContacts.drive r (DistinctionsDynamics.NativeContacts.encode r x) i =
    DistinctionsDynamics.NativeContacts.encode r (CfD.Network.hit x i)
~~~

Logical axioms · Classical.choice, Quot.sound, propext

~~~lean
DistinctionsDynamics.NativeContacts.faithful : ∀ (r : ↑DistinctionsDynamics.NativeContacts.Bias),
  Function.Injective (DistinctionsDynamics.NativeContacts.encode r)
~~~

Logical axioms · Classical.choice, Quot.sound, propext

~~~lean
DistinctionsDynamics.NativeContacts.word_action : ∀ (r : ↑DistinctionsDynamics.NativeContacts.Bias) (x : CfD.Network.X)
  (w : List CfD.Network.Edge),
  List.foldl (DistinctionsDynamics.NativeContacts.drive r) (DistinctionsDynamics.NativeContacts.encode r x) w =
    DistinctionsDynamics.NativeContacts.encode r (CfD.Network.run x w)
~~~

Logical axioms · Classical.choice, Quot.sound, propext

~~~lean
DistinctionsDynamics.NativeContacts.observed : ∀ (r : ↑DistinctionsDynamics.NativeContacts.Bias) (x : CfD.Network.X)
  (i : CfD.Network.Route),
  DistinctionsCore.reading
      (List.foldl (DistinctionsDynamics.NativeContacts.drive r) (DistinctionsDynamics.NativeContacts.encode r x)
        (CfD.Network.word i))
      DistinctionsDynamics.NativeContacts.receiver =
    if DistinctionsDynamics.Conditions.receives i x = true then 1 - ↑↑r else 0
~~~

Logical axioms · Classical.choice, Quot.sound, propext

~~~lean
DistinctionsDynamics.NativeContacts.native_common : ∀ (r : ↑DistinctionsDynamics.NativeContacts.Bias)
  (x : CfD.Network.X),
  DistinctionsCore.reading
      (List.foldl (DistinctionsDynamics.NativeContacts.drive r) (DistinctionsDynamics.NativeContacts.encode r x)
        (CfD.Network.word CfD.Network.Route.A))
      DistinctionsDynamics.NativeContacts.receiver =
    DistinctionsCore.reading
      (List.foldl (DistinctionsDynamics.NativeContacts.drive r) (DistinctionsDynamics.NativeContacts.encode r x)
        (CfD.Network.word CfD.Network.Route.C))
      DistinctionsDynamics.NativeContacts.receiver
~~~

Logical axioms · Classical.choice, Quot.sound, propext

~~~lean
DistinctionsDynamics.NativeContacts.native_split : ∀ (r : ↑DistinctionsDynamics.NativeContacts.Bias),
  DistinctionsCore.reading
        (List.foldl (DistinctionsDynamics.NativeContacts.drive r)
          (DistinctionsDynamics.NativeContacts.encode r CfD.Network.origin) (CfD.Network.word CfD.Network.Route.F))
        DistinctionsDynamics.NativeContacts.receiver =
      0 ∧
    DistinctionsCore.reading
          (List.foldl (DistinctionsDynamics.NativeContacts.drive r)
            (DistinctionsDynamics.NativeContacts.encode r CfD.Network.origin) (CfD.Network.word CfD.Network.Route.G))
          DistinctionsDynamics.NativeContacts.receiver =
        1 - ↑↑r ∧
      0 < DistinctionsDynamics.NativeRecordTransfer.reflectionExtent ↑r
~~~

Logical axioms · Classical.choice, Quot.sound, propext

~~~lean
DistinctionsDynamics.NativeContacts.equal_counts : DistinctionsDynamics.NativeContacts.totals CfD.Network.Route.F =
  DistinctionsDynamics.NativeContacts.totals CfD.Network.Route.G
~~~

Logical axioms · Quot.sound

~~~lean
DistinctionsDynamics.NativeContacts.uniform_error : ∀ (r : ↑DistinctionsDynamics.NativeContacts.Bias)
  (predict : (CfD.Network.Edge → ℕ) → ℂ), (1 - ↑r) / 2 ≤ DistinctionsDynamics.NativeContacts.worst r predict
~~~

Logical axioms · Classical.choice, Quot.sound, propext

~~~lean
DistinctionsDynamics.NativeContacts.midpoint_optimal : ∀ (r : ↑DistinctionsDynamics.NativeContacts.Bias),
  (DistinctionsDynamics.NativeContacts.worst r fun x => ↑((1 - ↑r) / 2)) = (1 - ↑r) / 2
~~~

Logical axioms · Classical.choice, Quot.sound, propext

~~~lean
DistinctionsDynamics.NativeContacts.no_exact_prediction : ∀ (r : ↑DistinctionsDynamics.NativeContacts.Bias),
  ¬∃ predict,
      ∀ (i : CfD.Network.Route),
        predict (DistinctionsDynamics.NativeContacts.totals i) = DistinctionsDynamics.NativeContacts.result r i
~~~

Logical axioms · Classical.choice, Quot.sound, propext

## Chapter 6 · Applications.Routes.History

[Source](../lean/Applications/Routes/History.lean) · `clocks-and-the-transfer-of-records/lean/Applications/Routes/History.lean`

Receiving events, next-attempt comparisons and constraints on the input.

~~~lean
@DistinctionsDynamics.ReceivingTests.trial_eq : ∀ {I : Type} (r : ↑DistinctionsDynamics.NativeContacts.Bias)
  (w : I → List CfD.Network.Edge) (x : CfD.Network.X) (is : List I),
  DistinctionsDynamics.ReceivingTests.trial r w x is =
    DistinctionsDynamics.ReceivingTests.level r (DistinctionsDynamics.ReceivingTests.execute w x is).1
~~~

Logical axioms · Classical.choice, Quot.sound, propext

~~~lean
DistinctionsDynamics.ReceivingTests.gap : ∀ (r : ↑DistinctionsDynamics.NativeContacts.Bias), 1 - ↑↑r ≠ 0
~~~

Logical axioms · Classical.choice, Quot.sound, propext

~~~lean
DistinctionsDynamics.ReceivingTests.level_eq : ∀ (r : ↑DistinctionsDynamics.NativeContacts.Bias) (a b : CfD.History.K),
  DistinctionsDynamics.ReceivingTests.level r a = DistinctionsDynamics.ReceivingTests.level r b ↔ (a = 1 ↔ b = 1)
~~~

Logical axioms · Classical.choice, Quot.sound, propext

~~~lean
DistinctionsDynamics.ReceivingTests.neg_hit : ∀ (x : CfD.Network.X) (i : CfD.Network.Edge),
  CfD.Network.hit (DistinctionsDynamics.ReceivingTests.opposite x) i =
    DistinctionsDynamics.ReceivingTests.opposite (CfD.Network.hit x i)
~~~

Logical axioms · Classical.choice, Quot.sound, propext

~~~lean
DistinctionsDynamics.ReceivingTests.neg_run : ∀ (x : CfD.Network.X) (w : List CfD.Network.Edge),
  CfD.Network.run (DistinctionsDynamics.ReceivingTests.opposite x) w =
    DistinctionsDynamics.ReceivingTests.opposite (CfD.Network.run x w)
~~~

Logical axioms · Classical.choice, Quot.sound, propext

~~~lean
DistinctionsDynamics.ReceivingTests.neg_act : ∀ (x : CfD.Network.X) (is : List CfD.Selection.Index),
  CfD.Selection.act (DistinctionsDynamics.ReceivingTests.opposite x) is =
    DistinctionsDynamics.ReceivingTests.opposite (CfD.Selection.act x is)
~~~

Logical axioms · Classical.choice, Quot.sound, propext

~~~lean
DistinctionsDynamics.ReceivingTests.neg_extra : ∀ (k : CfD.Selection.Extra) (x : CfD.Network.X),
  CfD.Selection.extra k (DistinctionsDynamics.ReceivingTests.opposite x) = -CfD.Selection.extra k x
~~~

Logical axioms · Classical.choice, Quot.sound, propext

~~~lean
DistinctionsDynamics.ReceivingTests.measure : ∀ (r : ↑DistinctionsDynamics.NativeContacts.Bias) (x : CfD.Network.X)
  (is : List CfD.Selection.Index),
  DistinctionsDynamics.ReceivingTests.trial r CfD.Selection.circuit x is =
    DistinctionsDynamics.ReceivingTests.level r (CfD.Selection.act x is).1
~~~

Logical axioms · Classical.choice, Quot.sound, propext

~~~lean
DistinctionsDynamics.ReceivingTests.labels_eq : ∀ (r : ↑DistinctionsDynamics.NativeContacts.Bias) (x y : CfD.Network.X)
  (is : List CfD.Selection.Index),
  (CfD.Selection.act x is).1 = (CfD.Selection.act y is).1 ↔
    DistinctionsDynamics.ReceivingTests.trial r CfD.Selection.circuit x is =
        DistinctionsDynamics.ReceivingTests.trial r CfD.Selection.circuit y is ∧
      DistinctionsDynamics.ReceivingTests.trial r CfD.Selection.circuit (DistinctionsDynamics.ReceivingTests.opposite x)
          is =
        DistinctionsDynamics.ReceivingTests.trial r CfD.Selection.circuit
          (DistinctionsDynamics.ReceivingTests.opposite y) is
~~~

Logical axioms · Classical.choice, Quot.sound, propext

~~~lean
@DistinctionsDynamics.ReceivingTests.neg_live : ∀ {x : CfD.Network.X},
  CfD.Network.inc x ≠ 0 → CfD.Network.inc (DistinctionsDynamics.ReceivingTests.opposite x) ≠ 0
~~~

Logical axioms · Classical.choice, Quot.sound, propext

~~~lean
DistinctionsDynamics.ReceivingTests.variation_iff : ∀ (r : ↑DistinctionsDynamics.NativeContacts.Bias)
  (M : CfD.Selection.Index → Prop), DistinctionsDynamics.ReceivingTests.varies r M ↔ CfD.Selection.Varies M
~~~

Logical axioms · Classical.choice, Quot.sound, propext

~~~lean
DistinctionsDynamics.ReceivingTests.sufficiency_iff : ∀ (r : ↑DistinctionsDynamics.NativeContacts.Bias)
  (M : CfD.Selection.Index → Prop) (k : CfD.Selection.Extra),
  DistinctionsDynamics.ReceivingTests.enough r M k ↔ CfD.Selection.Enough M k
~~~

Logical axioms · Classical.choice, Quot.sound, propext

~~~lean
DistinctionsDynamics.ReceivingTests.native_selection : ∀ (r : ↑DistinctionsDynamics.NativeContacts.Bias)
  (M : CfD.Selection.Index → Prop) (k : CfD.Selection.Extra),
  DistinctionsDynamics.ReceivingTests.varies r M ∧ DistinctionsDynamics.ReceivingTests.enough r M k ↔
    (∀ (i : CfD.Selection.Index), M i ↔ i = 3) ∧ k = 0
~~~

Logical axioms · Classical.choice, Quot.sound, propext

~~~lean
@DistinctionsDynamics.ReceivingTests.encode_recall_iff : ∀ {I : Type} (r : ↑DistinctionsDynamics.NativeContacts.Bias)
  (b : I → CfD.Network.X → CfD.Network.X),
  DistinctionsDynamics.ReceivingTests.encodedRecall r b ↔ CfD.History.Recovers b CfD.Network.inc
~~~

Logical axioms · Classical.choice, Quot.sound, propext

~~~lean
@DistinctionsDynamics.ReceivingTests.encoded_certificate : ∀ {I : Type} (r : ↑DistinctionsDynamics.NativeContacts.Bias)
  {b : I → CfD.Network.X → CfD.Network.X},
  (∀ (i : I), Function.Bijective (b i)) →
    (DistinctionsDynamics.ReceivingTests.encodedRecall r b ↔ ∃ d, CfD.History.Consistent b CfD.Network.inc d)
~~~

Logical axioms · Classical.choice, Quot.sound, propext

~~~lean
@DistinctionsDynamics.ReceivingTests.encoded_switching : ∀ {I : Type} (r : ↑DistinctionsDynamics.NativeContacts.Bias)
  {b : I → CfD.Network.X → CfD.Network.X} (a : I),
  (∀ (i : I), Function.Bijective (b i)) →
    (∀ (i : I), CfD.Switching.Additive (b i)) →
      ∀ {n : ℕ},
        CfD.Switching.Stops (b a) CfD.Network.inc n →
          (DistinctionsDynamics.ReceivingTests.encodedRecall r b ↔ CfD.Switching.Test b a CfD.Network.inc n)
~~~

Logical axioms · Classical.choice, Quot.sound, propext

~~~lean
DistinctionsDynamics.ReceivingTests.reverse_native : ∀ (r : ↑DistinctionsDynamics.NativeContacts.Bias)
  (m : CfD.Network.Route) (x : CfD.Network.X),
  List.foldl (DistinctionsDynamics.NativeContacts.drive r) (DistinctionsDynamics.NativeContacts.encode r x)
      (CfD.Network.word m).reverse =
    DistinctionsDynamics.NativeContacts.encode r (CfD.Network.back m x)
~~~

Logical axioms · Classical.choice, Quot.sound, propext

~~~lean
DistinctionsDynamics.ReceivingTests.determined_iff : ∀ (r : ↑DistinctionsDynamics.NativeContacts.Bias)
  (m n : CfD.Network.Route) (x : CfD.Network.X),
  DistinctionsDynamics.ReceivingTests.determined r m n (DistinctionsDynamics.NativeContacts.encode r x) ↔
    CfD.Network.certain m n x
~~~

Logical axioms · Classical.choice, Quot.sound, propext

~~~lean
DistinctionsDynamics.ReceivingTests.four_native : ∀ (r : ↑DistinctionsDynamics.NativeContacts.Bias),
  (DistinctionsDynamics.ReceivingTests.determined r CfD.Network.Route.A CfD.Network.Route.B
        (DistinctionsDynamics.NativeContacts.encode r CfD.Network.origin) ∧
      DistinctionsDynamics.ReceivingTests.agree r CfD.Network.Route.A CfD.Network.Route.B) ∧
    (DistinctionsDynamics.ReceivingTests.determined r CfD.Network.Route.F CfD.Network.Route.G
          (DistinctionsDynamics.NativeContacts.encode r CfD.Network.origin) ∧
        ¬DistinctionsDynamics.ReceivingTests.agree r CfD.Network.Route.F CfD.Network.Route.G) ∧
      (¬DistinctionsDynamics.ReceivingTests.determined r CfD.Network.Route.A CfD.Network.Route.C
              (DistinctionsDynamics.NativeContacts.encode r CfD.Network.origin) ∧
          DistinctionsDynamics.ReceivingTests.agree r CfD.Network.Route.A CfD.Network.Route.C) ∧
        ¬DistinctionsDynamics.ReceivingTests.determined r CfD.Network.Route.G CfD.Network.Route.D
              (DistinctionsDynamics.NativeContacts.encode r CfD.Network.origin) ∧
          ¬DistinctionsDynamics.ReceivingTests.agree r CfD.Network.Route.G CfD.Network.Route.D
~~~

Logical axioms · Classical.choice, Quot.sound, propext

~~~lean
DistinctionsDynamics.ReceivingTests.every_AB : ∀ (r : ↑DistinctionsDynamics.NativeContacts.Bias) (x : CfD.Network.X)
  (s t : List Bool),
  s.length = t.length →
    DistinctionsDynamics.ReceivingTests.trial r
        (fun i => CfD.Network.word (CfD.Network.pair CfD.Network.Route.A CfD.Network.Route.B i)) x s =
      DistinctionsDynamics.ReceivingTests.trial r
        (fun i => CfD.Network.word (CfD.Network.pair CfD.Network.Route.A CfD.Network.Route.B i)) x t
~~~

Logical axioms · Classical.choice, Quot.sound, propext

~~~lean
DistinctionsDynamics.ReceivingTests.second_visit : ∀ (r : ↑DistinctionsDynamics.NativeContacts.Bias),
  have x := (0, 1, 0, 1, 0);
  DistinctionsDynamics.ReceivingTests.trial r CfD.Network.word x [CfD.Network.Route.A] =
      DistinctionsDynamics.ReceivingTests.trial r CfD.Network.word x [CfD.Network.Route.C] ∧
    DistinctionsDynamics.ReceivingTests.trial r CfD.Network.word x [CfD.Network.Route.A, CfD.Network.Route.A] = 0 ∧
      DistinctionsDynamics.ReceivingTests.trial r CfD.Network.word x [CfD.Network.Route.C, CfD.Network.Route.A] =
          1 - ↑↑r ∧
        DistinctionsDynamics.ReceivingTests.trial r CfD.Network.word x [CfD.Network.Route.A, CfD.Network.Route.A] ≠
          DistinctionsDynamics.ReceivingTests.trial r CfD.Network.word x [CfD.Network.Route.C, CfD.Network.Route.A]
~~~

Logical axioms · Classical.choice, Quot.sound, propext

~~~lean
DistinctionsDynamics.ReceivingTests.AB_local_limit : ∀ (r : ↑DistinctionsDynamics.NativeContacts.Bias),
  DistinctionsDynamics.ReceivingTests.encodedRecall r (CfD.Network.priorMap CfD.Network.Route.A CfD.Network.Route.B) ∧
    ¬∃ a,
        ∀ (x : CfD.Network.X) (p : CfD.History.K),
          CfD.Network.inc x ≠ 0 →
            CfD.History.Prior (CfD.Network.priorMap CfD.Network.Route.A CfD.Network.Route.B) CfD.Network.inc x p →
              (a (x.1, x.2.1) ↔ p + CfD.Network.inc x = 0)
~~~

Logical axioms · Classical.choice, Quot.sound, propext

~~~lean
@DistinctionsDynamics.ReceivingTests.native_profile_iff : ∀ {I : Type} (r : ↑DistinctionsDynamics.NativeContacts.Bias)
  (w : I → List CfD.Network.Edge),
  (∀ (i j : I) (ρ : DistinctionsCore.State CfD.Network.X),
      DistinctionsDynamics.ReceivingTests.profile r w (DistinctionsDynamics.ReceivingTests.step r w i ρ) =
        DistinctionsDynamics.ReceivingTests.profile r w (DistinctionsDynamics.ReceivingTests.step r w j ρ)) ↔
    ∀ (ρ : DistinctionsCore.State CfD.Network.X) (s t : List I),
      s.length = t.length →
        DistinctionsDynamics.ReceivingTests.profile r w ρ s = DistinctionsDynamics.ReceivingTests.profile r w ρ t
~~~

Logical axioms · Classical.choice, Quot.sound, propext

~~~lean
DistinctionsDynamics.ReceivingTests.delivery_edge : CfD.Selection.circuit 3 =
  DistinctionsDynamics.ReceivingTests.approach ++ [CfD.Network.Edge.ae, CfD.Network.Edge.ea]
~~~

Logical axioms · propext

~~~lean
DistinctionsDynamics.ReceivingTests.ready_pair : ∀ (u v w c d : CfD.History.K),
  have z := CfD.Network.run (u, v, w, c, d) DistinctionsDynamics.ReceivingTests.approach;
  z.1 = u ∧ z.2.1 = w
~~~

Logical axioms · Classical.choice, Quot.sound, propext

~~~lean
DistinctionsDynamics.ReceivingTests.delivery_fixed : ∀ (x : CfD.Network.X),
  CfD.Network.hit (CfD.Network.run x DistinctionsDynamics.ReceivingTests.approach) CfD.Network.Edge.ae =
      CfD.Network.run x DistinctionsDynamics.ReceivingTests.approach ↔
    x.1 = x.2.2.1
~~~

Logical axioms · Classical.choice, Quot.sound, propext

~~~lean
DistinctionsDynamics.ReceivingTests.binary_mean : ∀ (r : ↑DistinctionsDynamics.NativeContacts.Bias) (z : CfD.Network.X)
  (i : CfD.Network.Edge),
  DistinctionsCore.likeness (DistinctionsDynamics.NativeContacts.encode r z)
      (DistinctionsDynamics.NativeContacts.gate i) =
    if CfD.Network.hit z i = z then 1 else ↑r
~~~

Logical axioms · Classical.choice, Quot.sound, propext

~~~lean
DistinctionsDynamics.ReceivingTests.delivery_mean : ∀ (r : ↑DistinctionsDynamics.NativeContacts.Bias)
  (x : CfD.Network.X) (p : CfD.History.K),
  CfD.Network.inc x ≠ 0 →
    CfD.History.Prior (CfD.Exchange.previous CfD.Presentation.fourth) CfD.Network.inc x p →
      DistinctionsCore.likeness (DistinctionsDynamics.ReceivingTests.ready r x)
          (DistinctionsDynamics.NativeContacts.gate CfD.Network.Edge.ae) =
        if p + CfD.Network.inc x = 0 then 1 else ↑r
~~~

Logical axioms · Classical.choice, Quot.sound, propext

~~~lean
DistinctionsDynamics.ReceivingTests.delivery_stationary : ∀ (r : ↑DistinctionsDynamics.NativeContacts.Bias)
  (x : CfD.Network.X) (p : CfD.History.K),
  CfD.Network.inc x ≠ 0 →
    CfD.History.Prior (CfD.Exchange.previous CfD.Presentation.fourth) CfD.Network.inc x p →
      (DistinctionsDynamics.NativeContacts.drive r (DistinctionsDynamics.ReceivingTests.ready r x) CfD.Network.Edge.ae =
          DistinctionsDynamics.ReceivingTests.ready r x ↔
        p + CfD.Network.inc x = 0)
~~~

Logical axioms · Classical.choice, Quot.sound, propext

## Chapter 6 · Applications.Routes.Common

[Source](../lean/Applications/Routes/Common.lean) · `clocks-and-the-transfer-of-records/lean/Applications/Routes/Common.lean`

§§6.2–6.3. Common summaries, their evolution and the classification of questions invariant under the choice of order.

~~~lean
CommonDynamics.coordinates : ∀ (i : Bool) (x : CfD.Network.X),
  CfD.Network.triple (CommonDynamics.advance i x) = CfD.Network.turn (CfD.Network.triple x) ∧
    CommonDynamics.charge (CommonDynamics.advance i x) = CommonDynamics.charge x ∧
      CommonDynamics.outer (CommonDynamics.advance i x) =
        CommonDynamics.reflectC i (CfD.Network.triple x) (CommonDynamics.outer x)
~~~

Logical axioms · Classical.choice, Quot.sound, propext

~~~lean
CommonDynamics.fixed_iff : ∀ (t : CommonDynamics.Triple), CfD.Network.turn t = t ↔ t.1 = t.2.1 ∧ t.2.1 = t.2.2
~~~

Logical axioms · Classical.choice, Quot.sound, propext

~~~lean
CommonDynamics.key_step : ∀ (i : Bool) (x : CfD.Network.X),
  CommonDynamics.key (CommonDynamics.advance i x) = CommonDynamics.evolve (CommonDynamics.key x)
~~~

Logical axioms · Classical.choice, Quot.sound, propext

~~~lean
CommonDynamics.key_path : ∀ (is : List Bool) (x : CfD.Network.X),
  CommonDynamics.key (CfD.Network.iterateAB is x) = CommonDynamics.evolve^[is.length] (CommonDynamics.key x)
~~~

Logical axioms · Classical.choice, Quot.sound, propext

~~~lean
@CommonDynamics.same_triple : ∀ {x y : CfD.Network.X},
  CommonDynamics.key x = CommonDynamics.key y → CfD.Network.triple x = CfD.Network.triple y
~~~

Logical axioms · Classical.choice, Quot.sound, propext

~~~lean
@CommonDynamics.coordinates_determine : ∀ {x y : CfD.Network.X},
  CommonDynamics.key x = CommonDynamics.key y → CommonDynamics.outer x = CommonDynamics.outer y → x = y
~~~

Logical axioms · Classical.choice, Quot.sound, propext

~~~lean
CommonDynamics.covers : ∀ (t : CommonDynamics.Triple) (c a : CfD.History.K),
  CfD.Network.turn t ≠ t → ∃ i j k, CommonDynamics.thirdC i j k t c = a
~~~

Logical axioms · Classical.choice, Quot.sound, propext

~~~lean
CommonDynamics.three_outer : ∀ (i j k : Bool) (x : CfD.Network.X),
  CommonDynamics.outer (CfD.Network.iterateAB [i, j, k] x) =
    CommonDynamics.thirdC i j k (CfD.Network.triple x) (CommonDynamics.outer x)
~~~

Logical axioms · Classical.choice, Quot.sound, propext

~~~lean
CommonDynamics.three_reach : ∀ (x y : CfD.Network.X),
  (∃ i j k, CfD.Network.iterateAB [i, j, k] x = y) ↔
    CommonDynamics.key y = CommonDynamics.evolve^[3] (CommonDynamics.key x)
~~~

Logical axioms · Classical.choice, Quot.sound, propext

~~~lean
@CommonDynamics.three_suffice : ∀ {Y : Type u_1} (q : CfD.Network.X → Y),
  CommonDynamics.atThree q ↔ CommonDynamics.descends q
~~~

Logical axioms · Classical.choice, Quot.sound, propext

~~~lean
@CommonDynamics.maximal : ∀ {Y : Type u_1} (q : CfD.Network.X → Y), CommonDynamics.agrees q ↔ CommonDynamics.descends q
~~~

Logical axioms · Classical.choice, Quot.sound, propext

## 6.2 · Applications.Routes.Common

[Source](../lean/Applications/Routes/Common.lean) · `clocks-and-the-transfer-of-records/lean/Applications/Routes/Common.lean`

The ternary recurrence returns each triple after eight steps.

~~~lean
CommonDynamics.eight : ∀ (t : CommonDynamics.Triple), CfD.Network.turn^[8] t = t
~~~

Logical axioms · Classical.choice, Quot.sound, propext

## Chapter 6 · Applications.Routes.Catalogue

[Source](../lean/Applications/Routes/Catalogue.lean) · `clocks-and-the-transfer-of-records/lean/Applications/Routes/Catalogue.lean`

Catalogue membership and multiplicities under the prescribed counts.

~~~lean
CommonDynamics.size : CommonDynamics.catalogue.length = 54
~~~

Logical axioms · none

~~~lean
CommonDynamics.no_repetitions : CommonDynamics.catalogue.Nodup
~~~

Logical axioms · none

~~~lean
CommonDynamics.multiplicities : ∀ (e : CfD.Network.Edge),
  (CommonDynamics.catalogue.all fun g => decide (List.count e g = List.count e CfD.Network.countWord)) = true
~~~

Logical axioms · none

~~~lean
CommonDynamics.members : CfD.Network.word CfD.Network.Route.A ∈ CommonDynamics.catalogue ∧
  CfD.Network.word CfD.Network.Route.B ∈ CommonDynamics.catalogue
~~~

Logical axioms · propext

~~~lean
CommonDynamics.special : CommonDynamics.signature (CfD.Network.word CfD.Network.Route.A) = 70 ∧
  CommonDynamics.signature (CfD.Network.word CfD.Network.Route.B) = 70
~~~

Logical axioms · Classical.choice, Quot.sound, propext

~~~lean
CommonDynamics.checked : CommonDynamics.catalogue.all CommonDynamics.test = true
~~~

Logical axioms · Classical.choice, Quot.sound, propext

## Chapter 6 · Applications.Routes.Selection

[Source](../lean/Applications/Routes/Selection.lean) · `clocks-and-the-transfer-of-records/lean/Applications/Routes/Selection.lean`

Classification on the finite menu and its responsiveness conditions.

~~~lean
CommonDynamics.add_hit : ∀ (x y : CfD.Network.X) (i : CfD.Network.Edge),
  CfD.Network.hit (x + y) i = CfD.Network.hit x i + CfD.Network.hit y i
~~~

Logical axioms · Classical.choice, Quot.sound, propext

~~~lean
CommonDynamics.add_run : ∀ (g : CommonDynamics.Order) (x y : CfD.Network.X),
  CommonDynamics.result g (x + y) = CommonDynamics.result g x + CommonDynamics.result g y
~~~

Logical axioms · Classical.choice, Quot.sound, propext

~~~lean
CommonDynamics.span : ∀ (u v w c d : CfD.History.K),
  (u, v, w, c, d) =
    CommonDynamics.multiple u (1, 0, 0, 0, 0) + CommonDynamics.multiple v (0, 1, 0, 0, 0) +
          CommonDynamics.multiple w (0, 0, 1, 0, 0) +
        CommonDynamics.multiple c (0, 0, 0, 1, 0) +
      CommonDynamics.multiple d (0, 0, 0, 0, 1)
~~~

Logical axioms · Classical.choice, Quot.sound, propext

~~~lean
@CommonDynamics.table_ext : ∀ {Y : Type} [inst : AddCommGroup Y] {f g : CfD.Network.X → Y},
  (∀ (x y : CfD.Network.X), f (x + y) = f x + f y) →
    (∀ (x y : CfD.Network.X), g (x + y) = g x + g y) →
      CommonDynamics.table f = CommonDynamics.table g → ∀ (x : CfD.Network.X), f x = g x
~~~

Logical axioms · Classical.choice, Quot.sound, propext

~~~lean
@CommonDynamics.check_one : ∀ {g : CommonDynamics.Order}, g ∈ CommonDynamics.catalogue → CommonDynamics.test g = true
~~~

Logical axioms · Classical.choice, Quot.sound, propext

~~~lean
@CommonDynamics.class_AB : ∀ {g : CommonDynamics.Order},
  g ∈ CommonDynamics.catalogue →
    CommonDynamics.signature g = 70 →
      g = CfD.Network.word CfD.Network.Route.A ∨ g = CfD.Network.word CfD.Network.Route.B
~~~

Logical axioms · Classical.choice, Quot.sound, propext

~~~lean
@CommonDynamics.class_closed : ∀ {g : CommonDynamics.Order},
  g ∈ CommonDynamics.catalogue →
    CommonDynamics.signature g = 146 →
      ∀ (x : CfD.Network.X), CommonDynamics.front (CommonDynamics.result g x) = CommonDynamics.closedPair x
~~~

Logical axioms · Classical.choice, Quot.sound, propext

~~~lean
@CommonDynamics.other_classes : ∀ {g : CommonDynamics.Order},
  g ∈ CommonDynamics.catalogue →
    CommonDynamics.signature g ≠ 70 →
      CommonDynamics.signature g ≠ 146 →
        ∀ (x : CfD.Network.X),
          CommonDynamics.result g x =
            CommonDynamics.result (CommonDynamics.representative (CommonDynamics.signature g)) x
~~~

Logical axioms · Classical.choice, Quot.sound, propext

~~~lean
@CommonDynamics.closed_unresponsive : ∀ {M : CommonDynamics.Order → Prop},
  CommonDynamics.valid M →
    (∀ (g : CommonDynamics.Order), M g → CommonDynamics.signature g = 146) → ¬CommonDynamics.responsive M
~~~

Logical axioms · Classical.choice, Quot.sound, propext

~~~lean
@CommonDynamics.necessary : ∀ {M : CommonDynamics.Order → Prop},
  CommonDynamics.valid M →
    CommonDynamics.different M → CommonDynamics.responsive M → CommonDynamics.uniform M → CommonDynamics.exactlyAB M
~~~

Logical axioms · Classical.choice, Quot.sound, propext

~~~lean
CommonDynamics.selection : ∀ (M : CommonDynamics.Order → Prop),
  CommonDynamics.valid M ∧ CommonDynamics.different M ∧ CommonDynamics.responsive M ∧ CommonDynamics.uniform M ↔
    CommonDynamics.exactlyAB M
~~~

Logical axioms · Classical.choice, Quot.sound, propext

## Chapter 6 · Applications.Routes.Receiving

[Source](../lean/Applications/Routes/Receiving.lean) · `clocks-and-the-transfer-of-records/lean/Applications/Routes/Receiving.lean`

Criterion on the selected event and comparisons at arbitrary horizons.

~~~lean
CommonDynamics.readout_eq : ∀ (r : ↑DistinctionsDynamics.NativeContacts.Bias) (x y : CfD.Network.X)
  (s t : List CommonDynamics.Order),
  CommonDynamics.readout r x s = CommonDynamics.readout r y t ↔
    CommonDynamics.bit (CommonDynamics.follow s x) = CommonDynamics.bit (CommonDynamics.follow t y)
~~~

Logical axioms · Classical.choice, Quot.sound, propext

~~~lean
@CommonDynamics.probe_uniform : ∀ {r : ↑DistinctionsDynamics.NativeContacts.Bias} {M : CommonDynamics.Order → Prop},
  CommonDynamics.probesAgree r M → CommonDynamics.uniform M
~~~

Logical axioms · Classical.choice, Quot.sound, propext

~~~lean
@CommonDynamics.follow_AB : ∀ {M : CommonDynamics.Order → Prop},
  CommonDynamics.exactlyAB M →
    ∀ (x : CfD.Network.X) (s : List CommonDynamics.Order),
      (∀ g ∈ s, M g) →
        CfD.Network.triple (CommonDynamics.follow s x) = CfD.Network.turn^[s.length] (CfD.Network.triple x)
~~~

Logical axioms · Classical.choice, Quot.sound, propext

~~~lean
@CommonDynamics.prediction : ∀ {M : CommonDynamics.Order → Prop} (r : ↑DistinctionsDynamics.NativeContacts.Bias),
  CommonDynamics.exactlyAB M →
    ∀ (x y : CfD.Network.X) (s t : List CommonDynamics.Order),
      (∀ g ∈ s, M g) →
        (∀ g ∈ t, M g) →
          s.length = t.length →
            CfD.Network.triple x = CfD.Network.triple y → CommonDynamics.readout r x s = CommonDynamics.readout r y t
~~~

Logical axioms · Classical.choice, Quot.sound, propext

~~~lean
@CommonDynamics.to_probes : ∀ {M : CommonDynamics.Order → Prop} {r : ↑DistinctionsDynamics.NativeContacts.Bias},
  CommonDynamics.alwaysAgree r M → CommonDynamics.probesAgree r M
~~~

Logical axioms · Classical.choice, Quot.sound, propext

~~~lean
CommonDynamics.native_criterion : ∀ (r : ↑DistinctionsDynamics.NativeContacts.Bias) (M : CommonDynamics.Order → Prop),
  CommonDynamics.valid M ∧
      CommonDynamics.distinctNative r M ∧ CommonDynamics.variesNative r M ∧ CommonDynamics.probesAgree r M ↔
    CommonDynamics.exactlyAB M
~~~

Logical axioms · Classical.choice, Quot.sound, propext

~~~lean
CommonDynamics.all_horizons : ∀ (r : ↑DistinctionsDynamics.NativeContacts.Bias) (M : CommonDynamics.Order → Prop),
  CommonDynamics.valid M ∧
      CommonDynamics.distinctNative r M ∧ CommonDynamics.variesNative r M ∧ CommonDynamics.alwaysAgree r M ↔
    CommonDynamics.exactlyAB M
~~~

Logical axioms · Classical.choice, Quot.sound, propext

~~~lean
CommonDynamics.reading_at : ∀ (r : ↑DistinctionsDynamics.NativeContacts.Bias) (x : CfD.Network.X) (s : List Bool),
  CommonDynamics.report r x s =
    DistinctionsDynamics.ReceivingTests.level r (CommonDynamics.formAt (CfD.Network.triple x) s.length)
~~~

Logical axioms · Classical.choice, Quot.sound, propext

~~~lean
CommonDynamics.comparison : ∀ (r : ↑DistinctionsDynamics.NativeContacts.Bias) (a b : CommonDynamics.Triple) (i j : ℕ),
  DistinctionsDynamics.ReceivingTests.level r (CommonDynamics.formAt a i) =
      DistinctionsDynamics.ReceivingTests.level r (CommonDynamics.formAt b j) ↔
    CommonDynamics.flag a i = CommonDynamics.flag b j
~~~

Logical axioms · Classical.choice, Quot.sound, propext

~~~lean
CommonDynamics.past_answer : ∀ (x : CfD.Network.X) (p : CfD.History.K),
  CfD.Network.inc x ≠ 0 →
    CfD.History.Prior (CfD.Network.priorMap CfD.Network.Route.A CfD.Network.Route.B) CfD.Network.inc x p →
      (x.1 = x.2.2.1 ↔ p + CfD.Network.inc x = 0)
~~~

Logical axioms · Classical.choice, Quot.sound, propext

~~~lean
CommonDynamics.three_flags : ∀ (t : CommonDynamics.Triple),
  CommonDynamics.flag t 2 = CommonDynamics.flag t 4 ∧ CommonDynamics.flag t 4 = CommonDynamics.flag t 5 ↔ t.1 = t.2.2
~~~

Logical axioms · Classical.choice, Quot.sound, propext

~~~lean
CommonDynamics.history_from_future : ∀ (r : ↑DistinctionsDynamics.NativeContacts.Bias) (x : CfD.Network.X)
  (p : CfD.History.K),
  CfD.Network.inc x ≠ 0 →
    CfD.History.Prior (CfD.Network.priorMap CfD.Network.Route.A CfD.Network.Route.B) CfD.Network.inc x p →
      ∀ (a b c : List Bool),
        a.length = 2 →
          b.length = 4 →
            c.length = 5 →
              (CommonDynamics.report r x a = CommonDynamics.report r x b ∧
                  CommonDynamics.report r x b = CommonDynamics.report r x c ↔
                p + CfD.Network.inc x = 0)
~~~

Logical axioms · Classical.choice, Quot.sound, propext

~~~lean
CommonDynamics.delivery : ∀ (i : Bool),
  CfD.Network.word (CfD.Network.pair CfD.Network.Route.A CfD.Network.Route.B i) =
    CommonDynamics.before i ++ [CfD.Network.Edge.ae, CfD.Network.Edge.ea]
~~~

Logical axioms · none

~~~lean
CommonDynamics.stationary : ∀ (i : Bool) (x : CfD.Network.X),
  CfD.Network.hit (CfD.Network.run x (CommonDynamics.before i)) CfD.Network.Edge.ae =
      CfD.Network.run x (CommonDynamics.before i) ↔
    x.1 = x.2.2.1
~~~

Logical axioms · Classical.choice, Quot.sound, propext

~~~lean
CommonDynamics.return_interaction : ∀ (r : ↑DistinctionsDynamics.NativeContacts.Bias) (i : Bool) (x : CfD.Network.X)
  (p : CfD.History.K),
  CfD.Network.inc x ≠ 0 →
    CfD.History.Prior (CfD.Network.priorMap CfD.Network.Route.A CfD.Network.Route.B) CfD.Network.inc x p →
      (DistinctionsCore.likeness (CommonDynamics.readyAB r i x)
            (DistinctionsDynamics.NativeContacts.gate CfD.Network.Edge.ae) =
          if p + CfD.Network.inc x = 0 then 1 else ↑r) ∧
        (DistinctionsDynamics.NativeContacts.drive r (CommonDynamics.readyAB r i x) CfD.Network.Edge.ae =
            CommonDynamics.readyAB r i x ↔
          p + CfD.Network.inc x = 0)
~~~

Logical axioms · Classical.choice, Quot.sound, propext

## 6.2 · Applications.Routes.Information

[Source](../lean/Applications/Routes/Information.lean) · `clocks-and-the-transfer-of-records/lean/Applications/Routes/Information.lean`

Six readings, the reversal symmetry and identification of a complete binary profile.

~~~lean
CommonDynamics.identifies : ∀ (s t : CommonDynamics.Triple),
  CommonDynamics.traceSix s = CommonDynamics.traceSix t ↔ s = t ∨ s = CommonDynamics.reversed t
~~~

Logical axioms · Classical.choice, Quot.sound, propext

~~~lean
CommonDynamics.commute_reversal : ∀ (t : CommonDynamics.Triple),
  CfD.Network.turn (CommonDynamics.reversed t) = CommonDynamics.reversed (CfD.Network.turn t)
~~~

Logical axioms · Classical.choice, Quot.sound, propext

~~~lean
CommonDynamics.preserved : ∀ (t : CommonDynamics.Triple) (n : ℕ),
  CommonDynamics.flag (CommonDynamics.reversed t) n = CommonDynamics.flag t n
~~~

Logical axioms · Classical.choice, Quot.sound, propext

~~~lean
CommonDynamics.profile_exact : ∀ (r : ↑DistinctionsDynamics.NativeContacts.Bias) (x y : CfD.Network.X),
  (∀ (s t : List Bool), s.length = t.length → CommonDynamics.report r x s = CommonDynamics.report r y t) ↔
    CfD.Network.triple x = CfD.Network.triple y ∨ CfD.Network.triple x = CommonDynamics.reversed (CfD.Network.triple y)
~~~

Logical axioms · Classical.choice, Quot.sound, propext

~~~lean
CommonDynamics.phase : ∀ (t : CommonDynamics.Triple) (n : ℕ), CommonDynamics.flag t n = CommonDynamics.flag t (n % 8)
~~~

Logical axioms · Classical.choice, Quot.sound, propext

## Chapter 6 · Applications.Routes.Information

[Source](../lean/Applications/Routes/Information.lean) · `clocks-and-the-transfer-of-records/lean/Applications/Routes/Information.lean`

§6.3. Two queries can miss both a live return and a live nonreturn. This concerns deciding return alone.

~~~lean
CommonDynamics.two_miss : ∀ (i j : ℕ),
  (∃ s ∈ CommonDynamics.returns, CommonDynamics.misses i j s = true) ∧
    ∃ t ∈ CommonDynamics.others, CommonDynamics.misses i j t = true
~~~

Logical axioms · Classical.choice, Quot.sound, propext

~~~lean
CommonDynamics.genuine : ∀ (t : CommonDynamics.Triple),
  t ∈ CommonDynamics.returns ∨ t ∈ CommonDynamics.others →
    CfD.Network.inc (CommonDynamics.lift t) ≠ 0 ∧
      ∃ p,
        CfD.History.Prior (CfD.Network.priorMap CfD.Network.Route.A CfD.Network.Route.B) CfD.Network.inc
          (CommonDynamics.lift t) p
~~~

Logical axioms · Classical.choice, Quot.sound, propext

~~~lean
CommonDynamics.zero_report : ∀ (r : ↑DistinctionsDynamics.NativeContacts.Bias) (s t : List Bool)
  (u : CommonDynamics.Triple),
  CommonDynamics.misses s.length t.length u = true →
    CommonDynamics.report r (CommonDynamics.lift u) s = 0 ∧ CommonDynamics.report r (CommonDynamics.lift u) t = 0
~~~

Logical axioms · Classical.choice, Quot.sound, propext

~~~lean
CommonDynamics.two_insufficient : ∀ (r : ↑DistinctionsDynamics.NativeContacts.Bias) (s t : List Bool),
  ∃ x y p q,
    CfD.Network.inc x ≠ 0 ∧
      CfD.Network.inc y ≠ 0 ∧
        CfD.History.Prior (CfD.Network.priorMap CfD.Network.Route.A CfD.Network.Route.B) CfD.Network.inc x p ∧
          CfD.History.Prior (CfD.Network.priorMap CfD.Network.Route.A CfD.Network.Route.B) CfD.Network.inc y q ∧
            p + CfD.Network.inc x = 0 ∧
              q + CfD.Network.inc y ≠ 0 ∧
                (CommonDynamics.report r x s = 0 ∧ CommonDynamics.report r x t = 0) ∧
                  CommonDynamics.report r y s = 0 ∧ CommonDynamics.report r y t = 0
~~~

Logical axioms · Classical.choice, Quot.sound, propext

## Chapter 6 · Applications.Routes.Pooling

[Source](../lean/Applications/Routes/Pooling.lean) · `clocks-and-the-transfer-of-records/lean/Applications/Routes/Pooling.lean`

Mixture and recomputation at a shared reference.

~~~lean
Pooled.half_read : ∀ (ρ σ : DistinctionsCore.State CfD.Network.X) (g : DistinctionsCore.Mat CfD.Network.X),
  DistinctionsCore.reading (Pooled.half ρ σ) g = (DistinctionsCore.reading ρ g + DistinctionsCore.reading σ g) / 2
~~~

Logical axioms · Classical.choice, Quot.sound, propext

~~~lean
Pooled.half_mean : ∀ (ρ σ : DistinctionsCore.State CfD.Network.X) (g : DistinctionsCore.Mat CfD.Network.X),
  DistinctionsCore.likeness (Pooled.half ρ σ) g = (DistinctionsCore.likeness ρ g + DistinctionsCore.likeness σ g) / 2
~~~

Logical axioms · Classical.choice, Quot.sound, propext

~~~lean
Pooled.act_sum : ∀ (N : StarSubalgebra ℂ (DistinctionsCore.Mat CfD.Network.X))
  (ρ : DistinctionsCore.State CfD.Network.X) (s t : ℝ),
  DistinctionsCore.actState N ρ (s + t) = DistinctionsCore.actState N (DistinctionsCore.actState N ρ t) s
~~~

Logical axioms · Classical.choice, Quot.sound, propext

~~~lean
Pooled.full_turn : ∀ (ρ : DistinctionsCore.State CfD.Network.X) (i : CfD.Network.Edge) {m : ℝ},
  0 < m →
    m < 1 →
      DistinctionsCore.likeness ρ (DistinctionsDynamics.NativeContacts.gate i) = m →
        DistinctionsCore.actState (StarAlgebra.adjoin ℂ {DistinctionsDynamics.NativeContacts.gate i}) ρ
            (DistinctionsDynamics.NativeRecordTransfer.reflectionExtent m +
              DistinctionsDynamics.NativeRecordTransfer.reflectionExtent m) =
          ρ
~~~

Logical axioms · Classical.choice, Quot.sound, propext

~~~lean
Pooled.immobile : ∀ (ρ : DistinctionsCore.State CfD.Network.X) (i : CfD.Network.Edge),
  DistinctionsDynamics.NativeContacts.gate i * ρ.M * DistinctionsDynamics.NativeContacts.gate i = ρ.M →
    ∀ (r : ↑DistinctionsDynamics.NativeContacts.Bias), DistinctionsDynamics.NativeContacts.drive r ρ i = ρ
~~~

Logical axioms · Classical.choice, Quot.sound, propext

~~~lean
Pooled.extent_twice : DistinctionsDynamics.NativeRecordTransfer.reflectionExtent ↑Pooled.bias =
  DistinctionsDynamics.NativeRecordTransfer.reflectionExtent Pooled.mid +
    DistinctionsDynamics.NativeRecordTransfer.reflectionExtent Pooled.mid
~~~

Logical axioms · Classical.choice, Quot.sound, propext

~~~lean
Pooled.move_both : ∀ (z : Pooled.Labels) (i : CfD.Network.Edge),
  DistinctionsDynamics.NativeContacts.gate i * (Pooled.pool z).M * DistinctionsDynamics.NativeContacts.gate i =
    (Pooled.pool (Pooled.push z i)).M
~~~

Logical axioms · Classical.choice, Quot.sound, propext

~~~lean
Pooled.frozen : ∀ (z : Pooled.Labels) (i : CfD.Network.Edge),
  DistinctionsCore.likeness (Pooled.pool z) (DistinctionsDynamics.NativeContacts.gate i) = Pooled.mid →
    DistinctionsDynamics.NativeContacts.drive Pooled.bias (Pooled.pool z) i = Pooled.pool z
~~~

Logical axioms · Classical.choice, Quot.sound, propext

~~~lean
Pooled.pair_contact : ∀ (z : Pooled.Labels) (i : CfD.Network.Edge),
  DistinctionsDynamics.NativeContacts.drive Pooled.bias (Pooled.pool z) i = Pooled.pool (Pooled.step z i)
~~~

Logical axioms · Classical.choice, Quot.sound, propext

~~~lean
Pooled.pair_action : ∀ (z : Pooled.Labels) (w : List CfD.Network.Edge),
  List.foldl (DistinctionsDynamics.NativeContacts.drive Pooled.bias) (Pooled.pool z) w =
    Pooled.pool (List.foldl Pooled.step z w)
~~~

Logical axioms · Classical.choice, Quot.sound, propext

## Chapter 6 · Applications.Routes.Witness

[Source](../lean/Applications/Routes/Witness.lean) · `clocks-and-the-transfer-of-records/lean/Applications/Routes/Witness.lean`

Admissible alternatives, common first pooling and distinct predictions.

~~~lean
Pooled.actual_branches : CfD.Network.next CfD.Network.Route.A Pooled.start = Pooled.branches.1 ∧
  CfD.Network.next CfD.Network.Route.B Pooled.start = Pooled.branches.2 ∧
    CommonDynamics.key Pooled.branches.1 = CommonDynamics.key Pooled.branches.2 ∧
      CfD.Network.inc Pooled.branches.1 ≠ 0 ∧ CfD.Network.inc Pooled.branches.2 ≠ 0
~~~

Logical axioms · Classical.choice, Quot.sound, propext

~~~lean
Pooled.both_return : ∀ (i : Bool),
  CfD.History.Prior (CfD.Network.priorMap CfD.Network.Route.A CfD.Network.Route.B) CfD.Network.inc
      (CfD.Network.next (CfD.Network.pair CfD.Network.Route.A CfD.Network.Route.B i) Pooled.start)
      (CfD.Network.inc Pooled.start) ∧
    CfD.Network.inc Pooled.start +
        CfD.Network.inc (CfD.Network.next (CfD.Network.pair CfD.Network.Route.A CfD.Network.Route.B i) Pooled.start) =
      0
~~~

Logical axioms · Classical.choice, Quot.sound, propext

~~~lean
Pooled.first_pool_eq : Pooled.firstPool = Pooled.pool Pooled.branches
~~~

Logical axioms · Classical.choice, Quot.sound, propext

~~~lean
Pooled.separate : ∀ (i j : Bool), CommonDynamics.report Pooled.bias Pooled.start [i, j] = 1 - ↑↑Pooled.bias
~~~

Logical axioms · Classical.choice, Quot.sound, propext

~~~lean
Pooled.expectation : ∀ (z : Pooled.Labels) (m : CfD.Network.Route),
  Pooled.probability z m = ↑(Pooled.count (List.foldl Pooled.step z (CfD.Network.word m))) * (1 - ↑↑Pooled.bias) / 2
~~~

Logical axioms · Classical.choice, Quot.sound, propext

~~~lean
Pooled.extremes : ∀ (z : Pooled.Labels) (m n : CfD.Network.Route),
  Pooled.count (List.foldl Pooled.step z (CfD.Network.word m)) = 0 →
    Pooled.count (List.foldl Pooled.step z (CfD.Network.word n)) = 2 →
      Pooled.probability z m = 0 ∧ Pooled.probability z n = 1 - ↑↑Pooled.bias
~~~

Logical axioms · Classical.choice, Quot.sound, propext

~~~lean
Pooled.pooled_endpoints : List.foldl Pooled.step Pooled.branches (CfD.Network.word CfD.Network.Route.A) =
    ((0, 1, 0, 2, 0), 2, 1, 0, 1, 2) ∧
  List.foldl Pooled.step Pooled.branches (CfD.Network.word CfD.Network.Route.B) = ((1, 1, 0, 1, 1), 1, 1, 0, 2, 0)
~~~

Logical axioms · Classical.choice, Quot.sound, propext

~~~lean
Pooled.hidden_choice : DistinctionsCore.reading (Pooled.after CfD.Network.Route.A Pooled.firstPool)
      DistinctionsDynamics.NativeContacts.receiver =
    0 ∧
  DistinctionsCore.reading (Pooled.after CfD.Network.Route.B Pooled.firstPool)
        DistinctionsDynamics.NativeContacts.receiver =
      1 - ↑↑Pooled.bias ∧
    DistinctionsCore.reading (Pooled.after CfD.Network.Route.A Pooled.firstPool)
        DistinctionsDynamics.NativeContacts.receiver ≠
      DistinctionsCore.reading (Pooled.after CfD.Network.Route.B Pooled.firstPool)
        DistinctionsDynamics.NativeContacts.receiver
~~~

Logical axioms · Classical.choice, Quot.sound, propext

~~~lean
Pooled.one_coordinate : have z := ((0, 1, 2, 0, 0), 0, 1, 2, 0, 1);
Pooled.probability z CfD.Network.Route.A = 0 ∧ Pooled.probability z CfD.Network.Route.B = 1 - ↑↑Pooled.bias
~~~

Logical axioms · Classical.choice, Quot.sound, propext

~~~lean
Pooled.pooled_AC : have z := ((0, 1, 0, 0, 1), 0, 1, 1, 0, 0);
Pooled.probability z CfD.Network.Route.C = 0 ∧ Pooled.probability z CfD.Network.Route.A = 1 - ↑↑Pooled.bias
~~~

Logical axioms · Classical.choice, Quot.sound, propext

## Chapter 6 · Applications.Routes.Calibration

[Source](../lean/Applications/Routes/Calibration.lean) · `clocks-and-the-transfer-of-records/lean/Applications/Routes/Calibration.lean`

Transport under the stipulated common calibration.

~~~lean
@Calibrated.conjugate : ∀ {I : Type} [inst : Fintype I] (r : ↑DistinctionsDynamics.NativeContacts.Bias) (p : I → ℝ)
  (pos : ∀ (i : I), 0 < p i) (mass : ∑ i, p i = 1) (x : I → CfD.Network.X) (h : CfD.Network.Edge),
  DistinctionsDynamics.NativeContacts.gate h * (Calibrated.mixture r p pos mass x).M *
      DistinctionsDynamics.NativeContacts.gate h =
    (Calibrated.mixture r p pos mass (Calibrated.move h x)).M
~~~

Logical axioms · Classical.choice, Quot.sound, propext

~~~lean
@Calibrated.read_mix : ∀ {I : Type} [inst : Fintype I] (r : ↑DistinctionsDynamics.NativeContacts.Bias) (p : I → ℝ)
  (pos : ∀ (i : I), 0 < p i) (mass : ∑ i, p i = 1) (x : I → CfD.Network.X) (g : DistinctionsCore.Mat CfD.Network.X),
  DistinctionsCore.reading (Calibrated.mixture r p pos mass x) g =
    ∑ i, ↑(p i) * DistinctionsCore.reading (DistinctionsDynamics.NativeContacts.encode r (x i)) g
~~~

Logical axioms · Classical.choice, Quot.sound, propext

~~~lean
@Calibrated.mean_mix : ∀ {I : Type} [inst : Fintype I] (r : ↑DistinctionsDynamics.NativeContacts.Bias) (p : I → ℝ)
  (pos : ∀ (i : I), 0 < p i) (mass : ∑ i, p i = 1) (x : I → CfD.Network.X) (h : CfD.Network.Edge),
  DistinctionsCore.likeness (Calibrated.mixture r p pos mass x) (DistinctionsDynamics.NativeContacts.gate h) =
    ∑ i, p i * if CfD.Network.hit (x i) h = x i then 1 else ↑r
~~~

Logical axioms · Classical.choice, Quot.sound, propext

~~~lean
@Calibrated.fixed_mix : ∀ {I : Type} [inst : Fintype I] (r : ↑DistinctionsDynamics.NativeContacts.Bias) (p : I → ℝ)
  (pos : ∀ (i : I), 0 < p i) (mass : ∑ i, p i = 1) (x : I → CfD.Network.X) (h : CfD.Network.Edge),
  (∀ (i : I), CfD.Network.hit (x i) h = x i) →
    ∀ (s : ↑DistinctionsDynamics.NativeContacts.Bias),
      DistinctionsDynamics.NativeContacts.drive s (Calibrated.mixture r p pos mass x) h =
        Calibrated.mixture r p pos mass (Calibrated.move h x)
~~~

Logical axioms · Classical.choice, Quot.sound, propext

~~~lean
@Calibrated.sync_step : ∀ {I : Type} [inst : Fintype I] (r : ↑DistinctionsDynamics.NativeContacts.Bias) (p : I → ℝ)
  (pos : ∀ (i : I), 0 < p i) (mass : ∑ i, p i = 1) (x : I → CfD.Network.X) (h : CfD.Network.Edge),
  ((∀ (i : I), CfD.Network.hit (x i) h = x i) ∨ ∀ (i : I), CfD.Network.hit (x i) h ≠ x i) →
    DistinctionsDynamics.NativeContacts.drive r (Calibrated.mixture r p pos mass x) h =
      Calibrated.mixture r p pos mass (Calibrated.move h x)
~~~

Logical axioms · Classical.choice, Quot.sound, propext

~~~lean
@Calibrated.original : ∀ {I : Type} [inst : Fintype I] (r : ↑DistinctionsDynamics.NativeContacts.Bias) (p : I → ℝ)
  (pos : ∀ (i : I), 0 < p i) (mass : ∑ i, p i = 1) (x : I → CfD.Network.X) (w : List CfD.Network.Edge),
  Calibrated.synchronous x w →
    List.foldl (DistinctionsDynamics.NativeContacts.drive r) (Calibrated.mixture r p pos mass x) w =
      Calibrated.mixture r p pos mass fun i => CfD.Network.run (x i) w
~~~

Logical axioms · Classical.choice, Quot.sound, propext

~~~lean
Calibrated.calibrated_action : ∀ (r : ↑DistinctionsDynamics.NativeContacts.Bias)
  (ρ : DistinctionsCore.State CfD.Network.X) (h : CfD.Network.Edge),
  DistinctionsCore.likeness ρ (DistinctionsDynamics.NativeContacts.gate h) ∈ Set.Ioo 0 1 →
    (Calibrated.calibrated r ρ h).M =
      DistinctionsDynamics.NativeContacts.gate h * ρ.M * DistinctionsDynamics.NativeContacts.gate h
~~~

Logical axioms · Classical.choice, Quot.sound, propext

~~~lean
@Calibrated.calibrated_step : ∀ {I : Type} [inst : Fintype I] (r : ↑DistinctionsDynamics.NativeContacts.Bias)
  (p : I → ℝ) (pos : ∀ (i : I), 0 < p i) (mass : ∑ i, p i = 1) (x : I → CfD.Network.X) (h : CfD.Network.Edge),
  Calibrated.calibrated r (Calibrated.mixture r p pos mass x) h = Calibrated.mixture r p pos mass (Calibrated.move h x)
~~~

Logical axioms · Classical.choice, Quot.sound, propext

~~~lean
@Calibrated.transport_all : ∀ {I : Type} [inst : Fintype I] (r : ↑DistinctionsDynamics.NativeContacts.Bias) (p : I → ℝ)
  (pos : ∀ (i : I), 0 < p i) (mass : ∑ i, p i = 1) (x : I → CfD.Network.X) (w : List CfD.Network.Edge),
  List.foldl (Calibrated.calibrated r) (Calibrated.mixture r p pos mass x) w =
    Calibrated.mixture r p pos mass fun i => CfD.Network.run (x i) w
~~~

Logical axioms · Classical.choice, Quot.sound, propext

## Chapter 6 · Applications.Routes.Resonance

[Source](../lean/Applications/Routes/Resonance.lean) · `clocks-and-the-transfer-of-records/lean/Applications/Routes/Resonance.lean`

Resonant extents and comparison of the specified native acts.

~~~lean
Pooled.odd_extent : ∀ (r : ↑DistinctionsDynamics.NativeContacts.Bias) (n : ℕ),
  Pooled.resonant r n →
    DistinctionsDynamics.NativeRecordTransfer.reflectionExtent ↑r =
      ↑(2 * n + 1) * DistinctionsDynamics.NativeRecordTransfer.reflectionExtent (Pooled.midpoint r)
~~~

Logical axioms · Classical.choice, Quot.sound, propext

~~~lean
Pooled.odd_reflection : ∀ (ρ : DistinctionsCore.State CfD.Network.X) (i : CfD.Network.Edge) {m : ℝ},
  0 < m →
    m < 1 →
      DistinctionsCore.likeness ρ (DistinctionsDynamics.NativeContacts.gate i) = m →
        ∀ (n : ℕ),
          (DistinctionsCore.actState (StarAlgebra.adjoin ℂ {DistinctionsDynamics.NativeContacts.gate i}) ρ
                (↑(2 * n + 1) * DistinctionsDynamics.NativeRecordTransfer.reflectionExtent m)).M =
            DistinctionsDynamics.NativeContacts.gate i * ρ.M * DistinctionsDynamics.NativeContacts.gate i
~~~

Logical axioms · Classical.choice, Quot.sound, propext

~~~lean
Pooled.odd_step : ∀ (r : ↑DistinctionsDynamics.NativeContacts.Bias) (n : ℕ),
  Pooled.resonant r n →
    ∀ (z : Pooled.Labels) (i : CfD.Network.Edge),
      DistinctionsDynamics.NativeContacts.drive r (Pooled.duo r z) i = Pooled.duo r (Pooled.push z i)
~~~

Logical axioms · Classical.choice, Quot.sound, propext

~~~lean
Pooled.odd_action : ∀ (r : ↑DistinctionsDynamics.NativeContacts.Bias) (n : ℕ),
  Pooled.resonant r n →
    ∀ (z : Pooled.Labels) (w : List CfD.Network.Edge),
      List.foldl (DistinctionsDynamics.NativeContacts.drive r) (Pooled.duo r z) w =
        Pooled.duo r (CfD.Network.run z.1 w, CfD.Network.run z.2 w)
~~~

Logical axioms · Classical.choice, Quot.sound, propext

~~~lean
Pooled.golden_resonance : Pooled.resonant Pooled.golden 1
~~~

Logical axioms · Classical.choice, Quot.sound, propext

~~~lean
Pooled.equal_pairs : ∀ (x y : CfD.Network.X) (w : List CfD.Network.Edge),
  List.foldl (DistinctionsDynamics.NativeContacts.drive Pooled.golden)
      (Pooled.half (DistinctionsDynamics.NativeContacts.encode Pooled.golden x)
        (DistinctionsDynamics.NativeContacts.encode Pooled.golden y))
      w =
    Pooled.half (DistinctionsDynamics.NativeContacts.encode Pooled.golden (CfD.Network.run x w))
      (DistinctionsDynamics.NativeContacts.encode Pooled.golden (CfD.Network.run y w))
~~~

Logical axioms · Classical.choice, Quot.sound, propext

## Chapter 6 · Applications.Routes.Obstruction

[Source](../lean/Applications/Routes/Obstruction.lean) · `clocks-and-the-transfer-of-records/lean/Applications/Routes/Obstruction.lean`

Arithmetic obstruction to the prescribed common weights.

~~~lean
@FixedExtent.integral_odds : ∀ {q : ℝ} {i j : ℕ},
  1 < i → 1 < j → q ^ (i + j) = q ^ (i + 1) + q ^ (j + 1) + 2 * q + 1 → IsIntegral ℤ q
~~~

Logical axioms · Classical.choice, Quot.sound, propext

~~~lean
@FixedExtent.odd_quotient : ∀ {q : ℝ},
  1 < q → IsIntegral ℤ q → ∀ (n : ℕ), IsIntegral ℤ ((q ^ (2 * n + 1) + 1) / (q + 1))
~~~

Logical axioms · Classical.choice, Quot.sound, propext

~~~lean
FixedExtent.no_majority : ∀ (q : ℝ),
  1 < q →
    ∀ (a : ℚ),
      1 / 2 < a →
        a < 1 → ∀ (n m : ℕ), ↑a * (q ^ (2 * n + 1) + 1) = q + 1 → (1 - ↑a) * (q ^ (2 * m + 1) + 1) = q + 1 → False
~~~

Logical axioms · Classical.choice, Quot.sound, propext

## Chapter 6 · Applications.Routes.Necessity

[Source](../lean/Applications/Routes/Necessity.lean) · `clocks-and-the-transfer-of-records/lean/Applications/Routes/Necessity.lean`

Necessary conditions on the reweighted alternatives.

~~~lean
FixedExtent.reweight_matrix : ∀ (r a : ↑DistinctionsDynamics.NativeContacts.Bias),
  (DistinctionsDynamics.NativeContacts.encode (FixedExtent.reweight r a) CfD.Network.origin).M =
    ↑↑a • (DistinctionsDynamics.NativeContacts.encode r CfD.Network.origin).M +
      (1 - ↑↑a) • (DistinctionsDynamics.NativeContacts.encode r DistinctionsDynamics.NativeContacts.fixed).M
~~~

Logical axioms · Classical.choice, Quot.sound, propext

~~~lean
FixedExtent.needs_zero : ∀ (r m : ↑DistinctionsDynamics.NativeContacts.Bias),
  DistinctionsDynamics.NativeContacts.drive r (DistinctionsDynamics.NativeContacts.encode m CfD.Network.origin)
        CfD.Network.Edge.ab =
      DistinctionsDynamics.NativeContacts.encode m (CfD.Network.hit CfD.Network.origin CfD.Network.Edge.ab) →
    Real.cos (DistinctionsDynamics.NativeRecordTransfer.reflectionExtent ↑r * Real.log (Pooled.odds m) / 2) = 0
~~~

Logical axioms · Classical.choice, Quot.sound, propext

~~~lean
FixedExtent.need_odd : ∀ (r m : ↑DistinctionsDynamics.NativeContacts.Bias),
  DistinctionsDynamics.NativeContacts.drive r (DistinctionsDynamics.NativeContacts.encode m CfD.Network.origin)
        CfD.Network.Edge.ab =
      DistinctionsDynamics.NativeContacts.encode m (CfD.Network.hit CfD.Network.origin CfD.Network.Edge.ab) →
    ∃ n, Pooled.odds m = Pooled.odds r ^ (2 * n + 1)
~~~

Logical axioms · Classical.choice, Quot.sound, propext

~~~lean
FixedExtent.phase_equation : ∀ (r a : ↑DistinctionsDynamics.NativeContacts.Bias),
  FixedExtent.works r a → ∃ n, ↑a * (Pooled.odds r ^ (2 * n + 1) + 1) = Pooled.odds r + 1
~~~

Logical axioms · Classical.choice, Quot.sound, propext

~~~lean
FixedExtent.unequal_weights : ∀ (r : ↑DistinctionsDynamics.NativeContacts.Bias) (a : ℚ),
  1 / 2 < a →
    a < 1 →
      ∀ (s t : ↑DistinctionsDynamics.NativeContacts.Bias),
        ↑s = ↑a → ↑t = 1 - ↑a → ¬(FixedExtent.works r s ∧ FixedExtent.works r t)
~~~

Logical axioms · Classical.choice, Quot.sound, propext

## Chapter 6 · Applications.Routes.Thirteen

[Source](../lean/Applications/Routes/Thirteen.lean) · `clocks-and-the-transfer-of-records/lean/Applications/Routes/Thirteen.lean`

A shorter catalogue under different contact counts.

~~~lean
DistinctionsDynamics.Thirteen.codes : List.map CfD.Network.endpoints (DistinctionsDynamics.Thirteen.route false) =
    CfD.Presentation.printed "0123424123421" ∧
  List.map CfD.Network.endpoints (DistinctionsDynamics.Thirteen.route true) = CfD.Presentation.printed "0124234123421"
~~~

Logical axioms · Classical.choice, Quot.sound, propext

~~~lean
DistinctionsDynamics.Thirteen.counts : ∀ (h : CfD.Network.Edge),
  List.count h (DistinctionsDynamics.Thirteen.route false) = List.count h (DistinctionsDynamics.Thirteen.route true) ∧
    0 < List.count h (DistinctionsDynamics.Thirteen.route true)
~~~

Logical axioms · none

~~~lean
DistinctionsDynamics.Thirteen.different : CfD.Network.run CfD.Network.origin
      (DistinctionsDynamics.Thirteen.route false) =
    (2, 0, 2, 1, 0) ∧
  CfD.Network.run CfD.Network.origin (DistinctionsDynamics.Thirteen.route true) = (2, 0, 2, 0, 1)
~~~

Logical axioms · Classical.choice, Quot.sound, propext

~~~lean
DistinctionsDynamics.Thirteen.step : ∀ (i : Bool) (x : CfD.Network.X),
  DistinctionsDynamics.Thirteen.record (CfD.Network.run x (DistinctionsDynamics.Thirteen.route i)) =
    DistinctionsDynamics.Thirteen.update (DistinctionsDynamics.Thirteen.record x)
~~~

Logical axioms · Classical.choice, Quot.sound, propext

~~~lean
DistinctionsDynamics.Thirteen.repeated : ∀ (s : List Bool) (x : CfD.Network.X),
  DistinctionsDynamics.Thirteen.record
      (DistinctionsDynamics.ReceivingTests.execute DistinctionsDynamics.Thirteen.route x s) =
    DistinctionsDynamics.Thirteen.update^[s.length] (DistinctionsDynamics.Thirteen.record x)
~~~

Logical axioms · Classical.choice, Quot.sound, propext

~~~lean
DistinctionsDynamics.Thirteen.prediction : ∀ (r : ↑DistinctionsDynamics.NativeContacts.Bias) (s t : List Bool)
  (x : CfD.Network.X),
  s.length = t.length →
    DistinctionsDynamics.ReceivingTests.trial r DistinctionsDynamics.Thirteen.route x s =
      DistinctionsDynamics.ReceivingTests.trial r DistinctionsDynamics.Thirteen.route x t
~~~

Logical axioms · Classical.choice, Quot.sound, propext

~~~lean
DistinctionsDynamics.Thirteen.sensitive : ∀ (i : Bool) (r : ↑DistinctionsDynamics.NativeContacts.Bias),
  ∀ z ∈ DistinctionsDynamics.Thirteen.witnesses,
    CfD.Network.inc z.1 ≠ 0 ∧
      CfD.Network.inc z.2 ≠ 0 ∧
        DistinctionsDynamics.ReceivingTests.trial r DistinctionsDynamics.Thirteen.route z.1 [i] ≠
          DistinctionsDynamics.ReceivingTests.trial r DistinctionsDynamics.Thirteen.route z.2 [i]
~~~

Logical axioms · Classical.choice, Quot.sound, propext

~~~lean
DistinctionsDynamics.Thirteen.consistent : CfD.History.Consistent DistinctionsDynamics.Thirteen.prior CfD.Network.inc
  DistinctionsDynamics.Thirteen.held
~~~

Logical axioms · Classical.choice, Quot.sound, propext

~~~lean
DistinctionsDynamics.Thirteen.answer : ∀ (x : CfD.Network.X) (p : CfD.History.K),
  CfD.Network.inc x ≠ 0 →
    CfD.History.Prior DistinctionsDynamics.Thirteen.prior CfD.Network.inc x p →
      (p + CfD.Network.inc x = 0 ↔ DistinctionsDynamics.Thirteen.invariant x = 0)
~~~

Logical axioms · Classical.choice, Quot.sound, propext

## Chapter 6 · Applications.Routes.SharedReference

[Source](../lean/Applications/Routes/SharedReference.lean) · `clocks-and-the-transfer-of-records/lean/Applications/Routes/SharedReference.lean`

Shared invariant preparation and its level weights.

~~~lean
DistinctionsDynamics.SharedReference.along : ∀ (p : CfD.Network.X → ℝ),
  DistinctionsDynamics.SharedReference.stationary p →
    ∀ (x : CfD.Network.X) (s : List Bool), p (CfD.Network.iterateAB s x) = p x
~~~

Logical axioms · Classical.choice, Quot.sound, propext

~~~lean
DistinctionsDynamics.SharedReference.same_key : ∀ (p : CfD.Network.X → ℝ),
  DistinctionsDynamics.SharedReference.stationary p → CommonDynamics.descends p
~~~

Logical axioms · Classical.choice, Quot.sound, propext

~~~lean
DistinctionsDynamics.SharedReference.meet : ∀ (x : CfD.Network.X),
  CfD.Network.inc x ≠ 0 →
    ∃ n,
      CfD.Network.turn^[↑n] (CfD.Network.triple x) = CfD.Network.triple (DistinctionsDynamics.SharedReference.shift x)
~~~

Logical axioms · Classical.choice, Quot.sound, propext

~~~lean
DistinctionsDynamics.SharedReference.same_charge : ∀ (x : CfD.Network.X) (s : List Bool),
  CommonDynamics.charge (CfD.Network.iterateAB s x) = CommonDynamics.charge x
~~~

Logical axioms · Classical.choice, Quot.sound, propext

~~~lean
DistinctionsDynamics.SharedReference.inc_shift : ∀ (x : CfD.Network.X),
  CfD.Network.inc (DistinctionsDynamics.SharedReference.shift x) = CfD.Network.inc x
~~~

Logical axioms · Classical.choice, Quot.sound, propext

~~~lean
DistinctionsDynamics.SharedReference.shift_weight : ∀ (p : CfD.Network.X → ℝ),
  DistinctionsDynamics.SharedReference.stationary p →
    ∀ (x : CfD.Network.X), CfD.Network.inc x ≠ 0 → p (DistinctionsDynamics.SharedReference.shift x) = p x
~~~

Logical axioms · Classical.choice, Quot.sound, propext

~~~lean
DistinctionsDynamics.SharedReference.invariant : ∀ (p : CfD.Network.X → ℝ),
  DistinctionsDynamics.SharedReference.stationary p →
    ∀ (x : CfD.Network.X),
      DistinctionsDynamics.SharedReference.liveWeight p (DistinctionsDynamics.SharedReference.shift x) =
        DistinctionsDynamics.SharedReference.liveWeight p x
~~~

Logical axioms · Classical.choice, Quot.sound, propext

~~~lean
DistinctionsDynamics.SharedReference.sum_shift : ∀ (q : CfD.Network.X → ℝ),
  ∑ x, q (DistinctionsDynamics.SharedReference.shift x) = ∑ x, q x
~~~

Logical axioms · Classical.choice, Quot.sound, propext

~~~lean
@DistinctionsDynamics.SharedReference.level_shift : ∀ {Y : Type u_1} [inst : DecidableEq Y] (p : CfD.Network.X → ℝ),
  DistinctionsDynamics.SharedReference.stationary p →
    ∀ (f : CfD.Network.X → Y),
      (∀ (x y : CfD.Network.X),
          f (DistinctionsDynamics.SharedReference.shift y) = f (DistinctionsDynamics.SharedReference.shift x) ↔
            f y = f x) →
        ∀ (x : CfD.Network.X),
          DistinctionsDynamics.SharedReference.level p f (DistinctionsDynamics.SharedReference.shift x) =
            DistinctionsDynamics.SharedReference.level p f x
~~~

Logical axioms · Classical.choice, Quot.sound, propext

~~~lean
@DistinctionsDynamics.SharedReference.after_contacts : ∀ {Y : Type u_1} [inst : AddCommGroup Y] [inst_1 : DecidableEq Y]
  (p : CfD.Network.X → ℝ),
  DistinctionsDynamics.SharedReference.stationary p →
    ∀ (f : CfD.Network.X →+ Y) (w : List CfD.Network.Edge) (x : CfD.Network.X),
      DistinctionsDynamics.SharedReference.level p (fun y => f (CfD.Network.run y w))
          (DistinctionsDynamics.SharedReference.shift x) =
        DistinctionsDynamics.SharedReference.level p (fun y => f (CfD.Network.run y w)) x
~~~

Logical axioms · Classical.choice, Quot.sound, propext

~~~lean
DistinctionsDynamics.SharedReference.one_in_three : ∀ (x : CfD.Network.X),
  DistinctionsDynamics.SharedReference.returns x +
        DistinctionsDynamics.SharedReference.returns (DistinctionsDynamics.SharedReference.shift x) +
      DistinctionsDynamics.SharedReference.returns
        (DistinctionsDynamics.SharedReference.shift (DistinctionsDynamics.SharedReference.shift x)) =
    1
~~~

Logical axioms · Classical.choice, Quot.sound, propext

~~~lean
DistinctionsDynamics.SharedReference.third : ∀ (p : CfD.Network.X → ℝ),
  DistinctionsDynamics.SharedReference.stationary p →
    ∀ (event : CfD.Network.X → ℝ),
      (∀ (x : CfD.Network.X), event (DistinctionsDynamics.SharedReference.shift x) = event x) →
        3 *
            ∑ x,
              DistinctionsDynamics.SharedReference.returns x *
                (event x * DistinctionsDynamics.SharedReference.liveWeight p x) =
          ∑ x, event x * DistinctionsDynamics.SharedReference.liveWeight p x
~~~

Logical axioms · Classical.choice, Quot.sound, propext

## Chapter 6 · Applications.Routes.Reset

[Source](../lean/Applications/Routes/Reset.lean) · `clocks-and-the-transfer-of-records/lean/Applications/Routes/Reset.lean`

Endpoint equality and obstruction to consecutive resets.

~~~lean
DistinctionsDynamics.Reset.same_completed_map : ∀ (x : CfD.Network.X),
  CfD.Selection.go 3 x = CfD.Network.next CfD.Network.Route.B x
~~~

Logical axioms · Classical.choice, Quot.sound, propext

~~~lean
DistinctionsDynamics.Reset.necessary : ∀ (x : CfD.Network.X), DistinctionsDynamics.Reset.resets x → x.2.1 = x.2.2.1
~~~

Logical axioms · Classical.choice, Quot.sound, propext

~~~lean
DistinctionsDynamics.Reset.two_laps : ∀ (x : CfD.Network.X),
  CfD.Network.inc x ≠ 0 →
    ∀ (i : Bool),
      ¬(DistinctionsDynamics.Reset.resets x ∧ DistinctionsDynamics.Reset.resets (CommonDynamics.advance i x))
~~~

Logical axioms · Classical.choice, Quot.sound, propext

~~~lean
DistinctionsDynamics.Reset.witness : CfD.Network.next CfD.Network.Route.A (0, 1, 0, 0, 1) = (0, 0, 1, 2, 0) ∧
  CfD.Network.next CfD.Network.Route.B (0, 1, 0, 0, 1) = (0, 0, 1, 1, 1)
~~~

Logical axioms · Classical.choice, Quot.sound, propext

## Chapter 6 · Applications.Routes.RelaySignal

[Source](../lean/Applications/Routes/RelaySignal.lean) · `clocks-and-the-transfer-of-records/lean/Applications/Routes/RelaySignal.lean`

Local labels and signal overlap.

~~~lean
DistinctionsDynamics.RelaySignal.reply_blind : ∀
  (g :
    DistinctionsDynamics.RelaySignal.F →
      DistinctionsDynamics.RelaySignal.F → DistinctionsDynamics.RelaySignal.F → Bool),
  ¬∀ (u s w : DistinctionsDynamics.RelaySignal.F), u ≠ s → (g u s (-u - s) = true ↔ u = w)
~~~

Logical axioms · Quot.sound, propext

~~~lean
DistinctionsDynamics.RelaySignal.relay_labels : ∀ (v w p : DistinctionsDynamics.RelaySignal.F),
  have z := -v - w;
  have d := z - p;
  -d - z = z + p ∧
    -z - v = w ∧ -(z + p) - v = w - p ∧ -w - z = v ∧ -(w - p) - (z + p) = v ∧ (v = z ↔ v = w) ∧ (v = z + p ↔ v = w - p)
~~~

Logical axioms · Classical.choice, Quot.sound, propext

~~~lean
DistinctionsDynamics.RelaySignal.overlap : ∀ (i j : DistinctionsDynamics.RelaySignal.F) (a b : ℝ),
  DistinctionsDynamics.RelaySignal.square i j a b = a ^ 2 + b ^ 2 + 2 * a * b * DistinctionsDynamics.RelaySignal.eq i j
~~~

Logical axioms · Classical.choice, Quot.sound, propext

~~~lean
DistinctionsDynamics.RelaySignal.site_b : ∀ (v w p : DistinctionsDynamics.RelaySignal.F) (c s r t : ℝ),
  c ^ 2 + s ^ 2 = 1 →
    r ^ 2 + t ^ 2 = 1 →
      DistinctionsDynamics.RelaySignal.onB v w p c s r t =
        1 / 3 +
          2 * c * s * r * t / 3 *
            (DistinctionsDynamics.RelaySignal.eq v w - DistinctionsDynamics.RelaySignal.eq v (w - p))
~~~

Logical axioms · Classical.choice, Quot.sound, propext

~~~lean
DistinctionsDynamics.RelaySignal.site_a : ∀ (v w p : DistinctionsDynamics.RelaySignal.F) (c s r t : ℝ),
  c ^ 2 + s ^ 2 = 1 →
    r ^ 2 + t ^ 2 = 1 →
      DistinctionsDynamics.RelaySignal.onA v w p c s r t =
        1 / 3 -
          2 * c * s * r * t / 3 *
            (DistinctionsDynamics.RelaySignal.eq v w - DistinctionsDynamics.RelaySignal.eq v (w - p))
~~~

Logical axioms · Classical.choice, Quot.sound, propext

~~~lean
DistinctionsDynamics.RelaySignal.first_walk : ∀ (v w : DistinctionsDynamics.RelaySignal.F),
  DistinctionsDynamics.RelaySignal.eq v w = DistinctionsDynamics.RelaySignal.eq v (-v - w)
~~~

Logical axioms · Classical.choice, Quot.sound, propext

## Chapter 6 · Applications.Routes.RelayLevels

[Source](../lean/Applications/Routes/RelayLevels.lean) · `clocks-and-the-transfer-of-records/lean/Applications/Routes/RelayLevels.lean`

Conditional and mixed readings at the stated levels.

~~~lean
DistinctionsDynamics.RelayLevels.local_from_joint : ∀ (a b c d e : ℝ),
  2 * b + 2 * c + 2 * d - (a + b + 2 * c + 2 * d) = b - a ∧ 2 * a + b + c + d + e - (3 * a + c + d + e) = b - a
~~~

Logical axioms · Classical.choice, Quot.sound, propext

~~~lean
DistinctionsDynamics.RelayLevels.signal_transfer : ∀ (a b c d t z : ℝ),
  0 < t →
    1 / 3 - z / 6 * ((-(a + c + d) / t + 2 * ((-a + 2 * b + c + d) / (2 * t))) / 3) =
      1 / 3 - 2 * z * ((b - a) / (18 * t))
~~~

Logical axioms · Classical.choice, Quot.sound, propext

~~~lean
DistinctionsDynamics.RelayLevels.conditional_gap : ∀ (a b c d t : ℝ),
  0 < t → (-a + 2 * b + c + d) / (2 * t) - -(a + c + d) / t = (a + 2 * b + 3 * c + 3 * d) / (2 * t)
~~~

Logical axioms · Classical.choice, Quot.sound, propext

~~~lean
DistinctionsDynamics.RelayLevels.strict_bounds : ∀ (a b c d e t : ℝ),
  0 < a →
    0 < b →
      0 < c →
        0 < d →
          0 < e →
            t = 2 * (a + b + c + d) + e →
              0 < t ∧
                0 < a + 2 * b + 3 * c + 3 * d ∧
                  a + 2 * b + 3 * c + 3 * d < 3 * t / 2 ∧
                    -(t / 2) < -(a + c + d) ∧ -(a + c + d) < t / 2 ∧ -t < -a + 2 * b + c + d ∧ -a + 2 * b + c + d < t
~~~

Logical axioms · Classical.choice, Quot.sound, propext

~~~lean
DistinctionsDynamics.RelayLevels.mixed_level : ∀ (z k : ℝ), 1 / 3 - z * k / 6 ≠ 1 / 3 ↔ z ≠ 0 ∧ k ≠ 0
~~~

Logical axioms · Classical.choice, Quot.sound, propext

~~~lean
DistinctionsDynamics.RelayLevels.double_angle : ∀ (r t : ℝ), r ^ 2 + t ^ 2 = 1 → -1 ≤ 2 * r * t ∧ 2 * r * t ≤ 1
~~~

Logical axioms · Classical.choice, Quot.sound, propext

~~~lean
DistinctionsDynamics.RelayLevels.reading_range : ∀ (z k : ℝ),
  -1 ≤ z ∧ z ≤ 1 → -(1 / 2) < k ∧ k < 1 / 2 → 1 / 4 < 1 / 3 - z * k / 6 ∧ 1 / 3 - z * k / 6 < 5 / 12
~~~

Logical axioms · Classical.choice, Quot.sound, propext

~~~lean
DistinctionsDynamics.RelayLevels.both_outcomes : ∀ (p q : ℝ),
  1 / 4 < p ∧ p < 5 / 12 → 1 / 4 < q ∧ q < 5 / 12 → p < 2 * q ∧ 1 - p < 2 * (1 - q)
~~~

Logical axioms · Classical.choice, Quot.sound, propext

~~~lean
DistinctionsDynamics.RelayLevels.marked : 1 / 3 - -1 / 120 / 6 = 241 / 720 ∧
  1 / 3 - 1 / 83 / 6 = 55 / 166 ∧
    1 / 3 - -53 / 166 / 6 = 385 / 996 ∧ 1 / 3 - 59 / 332 / 6 = 605 / 1992 ∧ 385 / 996 - 605 / 1992 = 55 / 664
~~~

Logical axioms · Classical.choice, Quot.sound, propext

~~~lean
DistinctionsDynamics.RelayLevels.duration_test : ∀ s < 1, (37 + s) / 120 < 19 / 60
~~~

Logical axioms · Classical.choice, Quot.sound, propext

~~~lean
DistinctionsDynamics.RelayLevels.recover_rates : ∀ (u v r p q : ℝ),
  9 * (v + 2 * u) = 1 →
    p = 1 / 3 - 2 * r →
      q = 1 / 3 + 3 * (v / 2 - r) → r = (1 / 3 - p) / 2 ∧ v = 2 / 3 * (q - 1 / 3) + (1 / 3 - p) ∧ u = (1 / 9 - v) / 2
~~~

Logical axioms · Classical.choice, Quot.sound, propext

## Chapter 6 · Applications.Routes.ResponseLoss

[Source](../lean/Applications/Routes/ResponseLoss.lean) · `clocks-and-the-transfer-of-records/lean/Applications/Routes/ResponseLoss.lean`

Response contrast, displacement and losses under the stated restrictions.

~~~lean
DistinctionsDynamics.ResponseLoss.before : ∀ (w c : DistinctionsDynamics.ResponseLoss.T),
  DistinctionsDynamics.ResponseLoss.hit w w = w ∧
    DistinctionsDynamics.ResponseLoss.hit (DistinctionsDynamics.ResponseLoss.hit w c) c = w
~~~

Logical axioms · Classical.choice, Quot.sound, propext

~~~lean
DistinctionsDynamics.ResponseLoss.flags : ∀ (m w : DistinctionsDynamics.ResponseLoss.T) (f g : Bool),
  have ab := DistinctionsDynamics.ResponseLoss.later m w f g;
  (ab.1 = w ↔ m = w) ∧ (ab.1 = ab.2 ↔ m = w)
~~~

Logical axioms · Classical.choice, Quot.sound, propext

~~~lean
DistinctionsDynamics.ResponseLoss.flags_b : ∀ (m w : DistinctionsDynamics.ResponseLoss.T) (f g : Bool),
  m ≠ w →
    have out := DistinctionsDynamics.ResponseLoss.fromB m w f g;
    (out.1 = w ↔ f = false ∧ g = false) ∧ (out.1 = w → out.2 = (DistinctionsDynamics.ResponseLoss.hit w m, m))
~~~

Logical axioms · Classical.choice, Quot.sound, propext

~~~lean
DistinctionsDynamics.ResponseLoss.retained_b : ∀ (c s r t : ℝ),
  c ^ 2 + s ^ 2 = 1 → r ^ 2 + t ^ 2 = 1 → 2 * c * s * (2 * r * t) ≠ 0 → 0 < 1 - t ^ 2 * c ^ 2
~~~

Logical axioms · Classical.choice, Quot.sound, propext

~~~lean
DistinctionsDynamics.ResponseLoss.displaced : ∀ (v w p : DistinctionsDynamics.ResponseLoss.T),
  have z := DistinctionsDynamics.ResponseLoss.hit v w;
  DistinctionsDynamics.ResponseLoss.hit v (z - p) = w + p ∧
    DistinctionsDynamics.ResponseLoss.hit (w + p) w = w - p ∧ DistinctionsDynamics.ResponseLoss.hit (w + p) (w - p) = w
~~~

Logical axioms · Classical.choice, Quot.sound, propext

~~~lean
DistinctionsDynamics.ResponseLoss.all_pairs : ∀ (i j : DistinctionsDynamics.ResponseLoss.T),
  i ≠ j →
    (∃ v w p, v ≠ w ∧ p ≠ 0 ∧ (w, w - p) = (i, j)) ∧
      ∃ v w p,
        v ≠ w ∧
          p ≠ 0 ∧ (DistinctionsDynamics.ResponseLoss.hit v w, DistinctionsDynamics.ResponseLoss.hit v w + p) = (i, j)
~~~

Logical axioms · Classical.choice, Quot.sound, propext

~~~lean
@DistinctionsDynamics.ResponseLoss.scalar_of_pairs : ∀ {K : Type u_1} [inst : Field K]
  (f : DistinctionsDynamics.ResponseLoss.T → K) (z : K),
  z ≠ 0 →
    (∀ (i j : DistinctionsDynamics.ResponseLoss.T), i ≠ j → z * (f i - f j) = 0) →
      ∀ (i : DistinctionsDynamics.ResponseLoss.T), f i = f 0
~~~

Logical axioms · Classical.choice, Quot.sound, propext

~~~lean
DistinctionsDynamics.ResponseLoss.silent : ∀ (u a : DistinctionsDynamics.ResponseLoss.T),
  DistinctionsDynamics.ResponseLoss.hit a u = u ↔ a = u
~~~

Logical axioms · Classical.choice, Quot.sound, propext

~~~lean
DistinctionsDynamics.ResponseLoss.two_inputs : ∀ (u v w a : DistinctionsDynamics.ResponseLoss.T),
  u ≠ w →
    v ≠ w →
      u ≠ v →
        ((if DistinctionsDynamics.ResponseLoss.hit a u = u then 1 else 0) +
            if DistinctionsDynamics.ResponseLoss.hit a v = v then 1 else 0) =
          if a = w then 0 else 1
~~~

Logical axioms · Classical.choice, Quot.sound, propext

~~~lean
DistinctionsDynamics.ResponseLoss.binary_overlap : ∀ (a b c d : ℝ),
  a ^ 2 + c ^ 2 = 1 → b ^ 2 + d ^ 2 = 1 → (a ^ 2 - b ^ 2) ^ 2 + (a * b + c * d) ^ 2 + (a * c - b * d) ^ 2 = 1
~~~

Logical axioms · Classical.choice, Quot.sound, propext

~~~lean
DistinctionsDynamics.ResponseLoss.loss_formula : ∀ (a b c d : ℝ),
  a ^ 2 + c ^ 2 = 1 →
    b ^ 2 + d ^ 2 = 1 → (1 - ((a + 2 * b) ^ 2 + (c + 2 * d) ^ 2) / 9) / 2 = 2 / 9 * (1 - (a * b + c * d))
~~~

Logical axioms · Classical.choice, Quot.sound, propext

~~~lean
DistinctionsDynamics.ResponseLoss.sharp : ∀ (a b : ℝ), a ^ 2 + b ^ 2 = 1 → (a ^ 2 - b ^ 2) ^ 2 + (2 * a * b) ^ 2 = 1
~~~

Logical axioms · Classical.choice, Quot.sound, propext

~~~lean
DistinctionsDynamics.ResponseLoss.event_gap : ∀ (p q a b : ℝ),
  p * a ^ 2 + (1 - p) * b ^ 2 - (q * a ^ 2 + (1 - q) * b ^ 2) = (p - q) * (a ^ 2 - b ^ 2)
~~~

Logical axioms · Classical.choice, Quot.sound, propext

~~~lean
DistinctionsDynamics.ResponseLoss.frontier : ∀ (a b c d : ℝ),
  a ^ 2 + c ^ 2 = 1 → b ^ 2 + d ^ 2 = 1 → 2 * (1 - √(1 - (a ^ 2 - b ^ 2) ^ 2)) ≤ (a - b) ^ 2 + (c - d) ^ 2
~~~

Logical axioms · Classical.choice, Quot.sound, propext

~~~lean
DistinctionsDynamics.ResponseLoss.attained : ∀ (a b : ℝ),
  a ^ 2 + b ^ 2 = 1 → 0 ≤ a → 0 ≤ b → 2 * (1 - √(1 - (a ^ 2 - b ^ 2) ^ 2)) = (a - b) ^ 2 + (b - a) ^ 2
~~~

Logical axioms · Classical.choice, Quot.sound, propext

~~~lean
DistinctionsDynamics.ResponseLoss.row_estimate : ∀ (x y z : ℝ),
  (x + y + z) ^ 2 / 3 ≤ 5 / 6 * x ^ 2 + 10 / 9 * (y ^ 2 + z ^ 2)
~~~

Logical axioms · Classical.choice, Quot.sound, propext

~~~lean
DistinctionsDynamics.ResponseLoss.residual : ∀ (x y t : ℝ), 0 ≤ x → 0 ≤ y → x ^ 2 ≤ t → y ^ 2 ≤ t → (x - y) ^ 2 ≤ t
~~~

Logical axioms · Classical.choice, Quot.sound, propext

~~~lean
@DistinctionsDynamics.ResponseLoss.combine : ∀ {I : Type u_1} [inst : Fintype I] (x y : I → ℝ),
  (√(∑ i, x i ^ 2) - √(∑ i, y i ^ 2)) ^ 2 ≤ ∑ i, (x i - y i) ^ 2
~~~

Logical axioms · Classical.choice, Quot.sound, propext

~~~lean
@DistinctionsDynamics.ResponseLoss.reading_bound : ∀ {I J : Type} [inst : Fintype I] [inst_1 : Fintype J] (x y : I → ℝ)
  (u v : J → ℝ) (k loss : ℝ),
  0 ≤ k →
    ∑ i, x i ^ 2 + ∑ j, u j ^ 2 = 1 →
      ∑ i, y i ^ 2 + ∑ j, v j ^ 2 = 1 →
        k * (∑ i, (x i - y i) ^ 2 + ∑ j, (u j - v j) ^ 2) ≤ loss →
          2 * k * (1 - √(1 - (∑ i, x i ^ 2 - ∑ i, y i ^ 2) ^ 2)) ≤ loss
~~~

Logical axioms · Classical.choice, Quot.sound, propext

~~~lean
DistinctionsDynamics.ResponseLoss.no_gap : ∀ (gap k : ℝ), 0 < k → k * (1 - √(1 - gap ^ 2)) ≤ 0 → gap = 0
~~~

Logical axioms · Classical.choice, Quot.sound, propext

~~~lean
DistinctionsDynamics.ResponseLoss.marked : 954 / 8964 * (2 / 9) = 53 / 2241 ∧ 2 / 9 * (1 - 4 / 5) = 2 / 45
~~~

Logical axioms · Classical.choice, Quot.sound, propext

~~~lean
DistinctionsDynamics.ResponseLoss.marked_cost : 2 * 18088 / (16 * 8964) = 2261 / 8964 ∧
  2 * 17224 / (16 * 8964) = 2153 / 8964 ∧
    2 * 14474 / (16 * 8964) = 7237 / 35856 ∧ 2 * 16122 / (16 * 8964) = 2687 / 11952
~~~

Logical axioms · Classical.choice, Quot.sound, propext

## Chapter 6 · Applications.Routes.GroupReading

[Source](../lean/Applications/Routes/GroupReading.lean) · `clocks-and-the-transfer-of-records/lean/Applications/Routes/GroupReading.lean`

Matrix units and component tests at a receiving group.

~~~lean
@DistinctionsDynamics.GroupReading.unit_entry : ∀ {X : Type u_1} {I : Type u_2} {H : Type u_3} [inst : Fintype I]
  [inst_1 : NormedAddCommGroup H] [inst_2 : InnerProductSpace ℂ H] (V : X → Submodule ℂ H) (L : I → H →ₗ[ℂ] H)
  (c : X → EuclideanSpace ℂ I),
  (∀ (u v : H), ∑ i, inner ℂ ((L i) u) ((L i) v) = inner ℂ u v) →
    (∀ (x : X) (i : I), ∀ u ∈ V x, (L i) u = (c x).ofLp i • u) →
      ∀ {x y : X}, DistinctionsDynamics.GroupReading.touch V x y → inner ℂ (c x) (c y) = 1
~~~

Logical axioms · Classical.choice, Quot.sound, propext

~~~lean
@DistinctionsDynamics.GroupReading.same_edge : ∀ {X : Type u_1} {I : Type u_2} {H : Type u_3} [inst : Fintype I]
  [inst_1 : NormedAddCommGroup H] [inst_2 : InnerProductSpace ℂ H] (V : X → Submodule ℂ H) (L : I → H →ₗ[ℂ] H)
  (c : X → EuclideanSpace ℂ I),
  (∀ (u v : H), ∑ i, inner ℂ ((L i) u) ((L i) v) = inner ℂ u v) →
    (∀ (x : X) (i : I), ∀ u ∈ V x, (L i) u = (c x).ofLp i • u) →
      ∀ {x y : X}, DistinctionsDynamics.GroupReading.touch V x y → c x = c y
~~~

Logical axioms · Classical.choice, Quot.sound, propext

~~~lean
@DistinctionsDynamics.GroupReading.same_component : ∀ {X : Type u_1} {I : Type u_2} {H : Type u_3} [inst : Fintype I]
  [inst_1 : NormedAddCommGroup H] [inst_2 : InnerProductSpace ℂ H] (V : X → Submodule ℂ H) (L : I → H →ₗ[ℂ] H)
  (c : X → EuclideanSpace ℂ I),
  (∀ (u v : H), ∑ i, inner ℂ ((L i) u) ((L i) v) = inner ℂ u v) →
    (∀ (x : X) (i : I), ∀ u ∈ V x, (L i) u = (c x).ofLp i • u) →
      ∀ {x y : X}, Relation.ReflTransGen (DistinctionsDynamics.GroupReading.touch V) x y → c x = c y
~~~

Logical axioms · Classical.choice, Quot.sound, propext

~~~lean
@DistinctionsDynamics.GroupReading.component_test : ∀ {X : Type u_1} {H : Type u_2} [inst : NormedAddCommGroup H]
  [inst_1 : InnerProductSpace ℂ H] (V : X → Submodule ℂ H) [inst_2 : FiniteDimensional ℂ H] (B : Set X),
  (∀ (x y : X), x ∈ B → DistinctionsDynamics.GroupReading.touch V x y → y ∈ B) →
    ∃ K, ∀ (x : X), ∀ u ∈ V x, (x ∈ B → K.starProjection u = u) ∧ (x ∉ B → K.starProjection u = 0)
~~~

Logical axioms · Classical.choice, Quot.sound, propext

## Chapter 6 · Applications.Routes.LocalLimit

[Source](../lean/Applications/Routes/LocalLimit.lean) · `clocks-and-the-transfer-of-records/lean/Applications/Routes/LocalLimit.lean`

Fixed sectors and limits of local resolution.

~~~lean
@DistinctionsDynamics.LocalLimit.total : ∀ {I : Type u_1} {K : Type u_2} [inst : Fintype I] [inst_1 : Field K]
  (p : I ≃ I) (a b : K) (v : I → K), ∑ x, DistinctionsDynamics.LocalLimit.pulse p a b v x = (a + b) * ∑ x, v x
~~~

Logical axioms · Classical.choice, Quot.sound, propext

~~~lean
@DistinctionsDynamics.LocalLimit.persists : ∀ {I : Type u_1} {K : Type u_2} [inst : Fintype I] [inst_1 : Field K]
  (l : List ((I ≃ I) × K × K)),
  (∀ z ∈ l, z.2.1 + z.2.2 ≠ 0) → ∀ (v : I → K), ∑ x, v x ≠ 0 → ∑ x, DistinctionsDynamics.LocalLimit.applyAll l v x ≠ 0
~~~

Logical axioms · Classical.choice, Quot.sound, propext

~~~lean
@DistinctionsDynamics.LocalLimit.obstruction : ∀ {K : Type u_1} [inst : Field K] {V : Type u_2} (mass : V → K)
  (op : V → V) (k : K),
  (∀ (v : V), mass (op v) = k * mass v) → ∀ (x y : V), mass x ≠ 0 → mass y ≠ 0 → ¬(mass (op x) = 0 ∧ op y = y)
~~~

Logical axioms · Classical.choice, Quot.sound, propext

~~~lean
@DistinctionsDynamics.LocalLimit.scalar_action : ∀ {K : Type u_1} [inst : Field K] {A : Type u_2}
  [inst_1 : DecidableEq A] (k : A → A → K),
  (∀ (i : A), ∃ j, i ≠ j) →
    (∀ (i j : A), i ≠ j → ∃ c, ∀ (r : A), (k r i = if r = i then c else 0) ∧ k r j = if r = j then c else 0) →
      ∀ (base i r : A), k r i = if r = i then k base base else 0
~~~

Logical axioms · Quot.sound, propext

~~~lean
DistinctionsDynamics.LocalLimit.survival : ∀ (p : ℝ), 1 - (p ^ 2 + (1 - p) ^ 2) = 2 * p * (1 - p)
~~~

Logical axioms · Classical.choice, Quot.sound, propext

~~~lean
DistinctionsDynamics.LocalLimit.loss : ∀ (p : ℝ),
  1 / 6 ≤ p → p ≤ 1 / 2 → 5 / 18 ≤ 2 * p * (1 - p) ∧ 2 * p * (1 - p) ≤ 1 / 2
~~~

Logical axioms · Classical.choice, Quot.sound, propext

~~~lean
@DistinctionsDynamics.LocalLimit.fixed_blocks : ∀ {K : Type u_1} [inst : Field K] (p q x y : K),
  p ≠ q → p * x + (1 - p) * y = 0 → q * x + (1 - q) * y = 0 → x = 0 ∧ y = 0
~~~

Logical axioms · Classical.choice, Quot.sound, propext

~~~lean
@DistinctionsDynamics.LocalLimit.same_record : ∀ {K : Type u_1} [inst : Field K] {X : Type u_2} {V : Type u_3}
  (mass : V → K) (op : V → V) (k : K),
  (∀ (v : V), mass (op v) = k * mass v) →
    ∀ (state : X → V) (c : X → K),
      (∀ (x : X), mass (state x) ≠ 0) → (∀ (x : X), mass (op (state x)) = c x * mass (state x)) → ∀ (x : X), c x = k
~~~

Logical axioms · Classical.choice, Quot.sound, propext

## 6.1 · Readings

[Source](../lean/relay/Readings.lean) · `clocks-and-the-transfer-of-records/lean/relay/Readings.lean`

The seed returns after 56 blocks and the two words agree on the exit forms. The decision and memory arguments use LocalCue and MemorySize.

~~~lean
LocalReports.closes : LocalReports.cycle.getLast? = some LocalReports.seed ∧
  LocalReports.inputs.length = 56 ∧
    LocalReports.inputs.Nodup ∧
      List.drop 28 LocalReports.inputs =
        List.map (fun x => List.map (fun i => (3 - i) % 3) x) (List.take 28 LocalReports.inputs)
~~~

Logical axioms · propext

~~~lean
LocalReports.both : (LocalReports.inputs.all fun x =>
    List.foldl LocalReports.tap x LocalReports.wrA == List.foldl LocalReports.tap x LocalReports.wrB) =
  true
~~~

Logical axioms · propext

## Chapter 6 · Readings

[Source](../lean/relay/Readings.lean) · `clocks-and-the-transfer-of-records/lean/relay/Readings.lean`

Related calculations for masked observation streams and windows of past reports. Window lengths refer to this separate observation scheme.

~~~lean
LocalReports.referenceA : LocalReports.counts 1 = [6, 4, 4, 7, 4, 10, 7, 10, 4]
~~~

Logical axioms · propext

~~~lean
LocalReports.referenceD : LocalReports.counts 4 = [6, 4, 4, 10, 4, 7, 10, 7, 4]
~~~

Logical axioms · propext

~~~lean
LocalReports.announcements : LocalReports.checkAll 1 = true ∧ LocalReports.checkAll 4 = true
~~~

Logical axioms · propext

~~~lean
LocalReports.sizes : (LocalReports.ring 1).length = 125 ∧ (LocalReports.ring 4).length = 120
~~~

Logical axioms · propext

~~~lean
LocalReports.separated : LocalReports.apart
    (LocalReports.windows (LocalReports.ring 1) ++ LocalReports.windows (LocalReports.ring 4)) =
  true
~~~

Logical axioms · propext

~~~lean
LocalReports.a_shorter : LocalReports.consistent 23
    ((LocalReports.windows (LocalReports.ring 1)).zip (LocalReports.assignments 1)) =
  true
~~~

Logical axioms · propext

~~~lean
LocalReports.shorter_fails : LocalReports.width 4 5 ≥ 1 ∧
  LocalReports.width 4 6 ≥ 3 ∧
    LocalReports.compatible (LocalReports.window 4 5 0) (LocalReports.window 4 6 2) 26 = true ∧
      LocalReports.width 1 4 ≥ 1 ∧
        LocalReports.width 1 5 ≥ 4 ∧
          LocalReports.compatible (LocalReports.window 1 4 0) (LocalReports.window 1 5 3) 22 = true
~~~

Logical axioms · propext

~~~lean
LocalReports.silent_last : have row := LocalReports.block (LocalReports.inputs[4]?.getD []) LocalReports.wrA 4;
row[5]? = row[6]? ∧ row[6]? = some [0, 2, 1, 2, 2, 0] ∧ row[7]? = some [0, 2, 0, 2, 2, 0]
~~~

Logical axioms · propext

## 4.1 · Sharp

[Source](../lean/relay/Sharp.lean) · `clocks-and-the-transfer-of-records/lean/relay/Sharp.lean`

Scalar inequality used in the two-step speed bound.

~~~lean
Sharp.half : ∀ (x : ℝ), 1 - Real.cos x = 2 * Real.sin (x / 2) ^ 2
~~~

Logical axioms · Classical.choice, Quot.sound, propext

~~~lean
@Sharp.den : ∀ {x : ℝ}, x ∈ Set.Ioo 0 (2 * Real.pi) → 0 < 1 - Real.cos x
~~~

Logical axioms · Classical.choice, Quot.sound, propext

~~~lean
@Sharp.excess : ∀ {x : ℝ}, 0 < x → 0 < x ^ 2 - 2 * (1 - Real.cos x)
~~~

Logical axioms · Classical.choice, Quot.sound, propext

~~~lean
@Sharp.slope : ∀ {x : ℝ},
  x ∈ Set.Ioo 0 (2 * Real.pi) →
    HasDerivAt Sharp.ratio (-Real.sin x * (x ^ 2 - 2 * (1 - Real.cos x)) / (1 - Real.cos x) ^ 2) x
~~~

Logical axioms · Classical.choice, Quot.sound, propext

~~~lean
@Sharp.middle : ∀ {x : ℝ}, x ∈ Set.Ioo 0 (2 * Real.pi) → x ≠ Real.pi → 0 < Sharp.gap x
~~~

Logical axioms · Classical.choice, Quot.sound, propext

~~~lean
@Sharp.positive : ∀ {x : ℝ}, 0 < x → x ≠ Real.pi → 0 < Sharp.gap x
~~~

Logical axioms · Classical.choice, Quot.sound, propext

~~~lean
Sharp.sharp : ∀ (x : ℝ), 0 ≤ Sharp.gap x ∧ (Sharp.gap x = 0 ↔ x = 0 ∨ x = Real.pi ∨ x = -Real.pi)
~~~

Logical axioms · Classical.choice, Quot.sound, propext

## 4.1 · Bound

[Source](../lean/relay/Bound.lean) · `clocks-and-the-transfer-of-records/lean/relay/Bound.lean`

Spectral averages for the supplied scaled energies.

~~~lean
@Bound.residual : ∀ {ι : Type} [inst : Fintype ι] (p z : ι → ℝ),
  ∑ i, p i = 1 →
    Bound.av p z Sharp.gap = Bound.second p z + 2 * Bound.slopePart p z - Real.pi ^ 2 / 2 * (1 - Bound.realPart p z)
~~~

Logical axioms · Classical.choice, Quot.sound, propext

~~~lean
@Bound.speed : ∀ {ι : Type} [inst : Fintype ι] (p z : ι → ℝ),
  ∑ i, p i = 1 →
    (∀ (i : ι), 0 ≤ p i) →
      Bound.realPart p z = 0 →
        Bound.slopePart p z = 0 →
          Real.pi ^ 2 / 2 ≤ Bound.second p z ∧
            (Bound.second p z = Real.pi ^ 2 / 2 ↔ ∀ (i : ι), p i ≠ 0 → z i = 0 ∨ z i = Real.pi ∨ z i = -Real.pi)
~~~

Logical axioms · Classical.choice, Quot.sound, propext

~~~lean
Bound.masses : ∀ (o l r : ℝ),
  o + l + r = 1 → Real.pi * r - Real.pi * l = 0 → o - l - r = 0 → o = 1 / 2 ∧ l = 1 / 4 ∧ r = 1 / 4
~~~

Logical axioms · Classical.choice, Quot.sound, propext

~~~lean
@Bound.support_polynomial : ∀ {s : ℝ}, s = 0 ∨ s = Real.pi ∨ s = -Real.pi → s ^ 3 = Real.pi ^ 2 * s
~~~

Logical axioms · Classical.choice, Quot.sound, propext

## Chapter 4 · Bound

[Source](../lean/relay/Bound.lean) · `clocks-and-the-transfer-of-records/lean/relay/Bound.lean`

§4.1. Spectral estimate with nonzero residuals, used in the miss probability bound after Theorem 4.1.

~~~lean
@Bound.near : ∀ {ι : Type} [inst : Fintype ι] (p z : ι → ℝ),
  ∑ i, p i = 1 →
    (∀ (i : ι), 0 ≤ p i) →
      ∀ (e r : ℝ),
        Bound.realPart p z ≤ e → Bound.slopePart p z ≤ r → Real.pi ^ 2 / 2 * (1 - e) - 2 * r ≤ Bound.second p z
~~~

Logical axioms · Classical.choice, Quot.sound, propext

## 4.3 · Budget

[Source](../lean/relay/Budget.lean) · `clocks-and-the-transfer-of-records/lean/relay/Budget.lean`

Disjoint launch and receipt terms under the delay constraint.

~~~lean
@Budget.cost : ∀ {A T W L R : ℝ},
  0 < A →
    0 < T →
      A ≤ L →
        A ≤ R →
          L + R ≤ W →
            Real.pi ^ 2 / 2 ≤ (A * T) ^ 2 →
              √2 * Real.pi ≤ W * T ∧ (W * T = √2 * Real.pi → (A * T) ^ 2 = Real.pi ^ 2 / 2 ∧ A = L ∧ A = R ∧ L + R = W)
~~~

Logical axioms · Classical.choice, Quot.sound, propext

~~~lean
@Budget.optimum : ∀ {ι : Type} [inst : Fintype ι] (p z : ι → ℝ),
  ∑ i, p i = 1 →
    (∀ (i : ι), 0 ≤ p i) →
      Bound.realPart p z = 0 →
        Bound.slopePart p z = 0 →
          ∀ {A T W L R : ℝ},
            0 < A →
              0 < T →
                A ≤ L →
                  A ≤ R →
                    L + R ≤ W →
                      Bound.second p z = (A * T) ^ 2 →
                        W * T = √2 * Real.pi →
                          A = L ∧ A = R ∧ L + R = W ∧ ∀ (i : ι), p i ≠ 0 → z i = 0 ∨ z i = Real.pi ∨ z i = -Real.pi
~~~

Logical axioms · Classical.choice, Quot.sound, propext

~~~lean
@Budget.one : ∀ {ι : Type} [inst : Fintype ι] (a : ι → ℝ),
  (∀ (i : ι), 0 < a i) → (∑ i, a i) ^ 2 = ∑ i, a i ^ 2 → ∀ (i j : ι), i = j
~~~

Logical axioms · Classical.choice, Quot.sound, propext

## 4.4 · Modes

[Source](../lean/relay/Modes.lean) · `clocks-and-the-transfer-of-records/lean/relay/Modes.lean`

Comparison of driven arms after reduction to the amplitude equations.

~~~lean
@Modes.fall : ∀ {f g : ℝ → ℝ} {L : ℝ},
  0 < L → (∀ t ∈ Set.Icc 0 L, HasDerivAt f (g t) t) → (∀ t ∈ Set.Ioo 0 L, g t < 0) → f L < f 0
~~~

Logical axioms · Classical.choice, Quot.sound, propext

~~~lean
@Modes.driven : ∀ {x u v : ℝ → ℝ} {T b : ℝ},
  Modes.Arm x T b u v →
    ∀ {t : ℝ}, t ∈ Set.Icc 0 T → ∀ (L : ℝ), HasDerivAt (Modes.out b L u v) (x t * Real.cos (b * (L - t))) t
~~~

Logical axioms · Classical.choice, Quot.sound, propext

~~~lean
@Modes.first : ∀ {x d u v : ℝ → ℝ} {T b : ℝ},
  Modes.Arm x T b u v → (∀ t ∈ Set.Icc 0 T, HasDerivAt x (d t) t) → (∀ t ∈ Set.Ioo 0 T, d t < 0) → b * T < Real.pi
~~~

Logical axioms · Classical.choice, Quot.sound, propext

~~~lean
@Modes.exclude : ∀ {x u v r s : ℝ → ℝ} {T b c : ℝ},
  Modes.Arm x T b u v → Modes.Arm x T c r s → 0 < T → (∀ t ∈ Set.Ioo 0 T, 0 < x t) → b * T < Real.pi → ¬c < b
~~~

Logical axioms · Classical.choice, Quot.sound, propext

~~~lean
@Modes.coincide : ∀ {x d u v r s : ℝ → ℝ} {T b c : ℝ},
  Modes.Arm x T b u v →
    Modes.Arm x T c r s →
      0 < T → x T = 0 → (∀ t ∈ Set.Icc 0 T, HasDerivAt x (d t) t) → (∀ t ∈ Set.Ioo 0 T, d t < 0) → b = c
~~~

Logical axioms · Classical.choice, Quot.sound, propext

## 4.1 · Orbit

[Source](../lean/relay/Orbit.lean) · `clocks-and-the-transfer-of-records/lean/relay/Orbit.lean`

Equations, norm, initial and delivered states and periodicity of the three-dimensional equality orbit. The text derives the invariant subspace.

~~~lean
Orbit.flow : ∀ (s : ℝ),
  HasDerivAt Orbit.x (-√2 * Orbit.y s) s ∧
    HasDerivAt Orbit.y (√2 * (Orbit.x s - Orbit.z s)) s ∧ HasDerivAt Orbit.z (√2 * Orbit.y s) s
~~~

Logical axioms · Classical.choice, Quot.sound, propext

~~~lean
Orbit.norm : ∀ (s : ℝ), Orbit.x s ^ 2 + Orbit.y s ^ 2 + Orbit.z s ^ 2 = 1
~~~

Logical axioms · Classical.choice, Quot.sound, propext

~~~lean
Orbit.start : Orbit.x 0 = 1 ∧ Orbit.y 0 = 0 ∧ Orbit.z 0 = 0
~~~

Logical axioms · Classical.choice, Quot.sound, propext

~~~lean
Orbit.delivery : Orbit.x (Real.pi / 2) = 0 ∧ Orbit.y (Real.pi / 2) = 0 ∧ Orbit.z (Real.pi / 2) = 1
~~~

Logical axioms · Classical.choice, Quot.sound, propext

~~~lean
Orbit.periodic : ∀ (s : ℝ),
  Orbit.x (s + Real.pi) = Orbit.x s ∧ Orbit.y (s + Real.pi) = Orbit.y s ∧ Orbit.z (s + Real.pi) = Orbit.z s
~~~

Logical axioms · Classical.choice, Quot.sound, propext

## Chapter 4 · Orbit

[Source](../lean/relay/Orbit.lean) · `clocks-and-the-transfer-of-records/lean/relay/Orbit.lean`

§4.1. Further identities for the orbit, including repeated returns and an estimate near delivery.

~~~lean
Orbit.relation : ∀ (s : ℝ), √(Orbit.x s ^ 2) + √(Orbit.receipt s) = 1
~~~

Logical axioms · Classical.choice, Quot.sound, propext

~~~lean
Orbit.cycles : ∀ (s : ℝ) (n : ℕ),
  Orbit.x (s + ↑n * Real.pi) = Orbit.x s ∧
    Orbit.y (s + ↑n * Real.pi) = Orbit.y s ∧ Orbit.z (s + ↑n * Real.pi) = Orbit.z s
~~~

Logical axioms · Classical.choice, Quot.sound, propext

~~~lean
Orbit.window : ∀ (s : ℝ), 1 - Orbit.receipt (s + Real.pi / 2) ≤ 2 * s ^ 2
~~~

Logical axioms · Classical.choice, Quot.sound, propext

## 4.3 · Orbit

[Source](../lean/relay/Orbit.lean) · `clocks-and-the-transfer-of-records/lean/relay/Orbit.lean`

Scalar implications for positive link strengths once the orbit equations have been reduced to individual arms.

~~~lean
@Orbit.balance : ∀ {a b : ℝ}, 0 < a → 0 < b → a ^ 2 = b ^ 2 → a = b
~~~

Logical axioms · Classical.choice, Quot.sound, propext

~~~lean
@Orbit.match_arms : ∀ {a b A : ℝ}, 0 < a → 0 < b → 0 < A → A ^ 2 * a + a * b ^ 2 = 2 * A ^ 2 * a → b = A
~~~

Logical axioms · Classical.choice, Quot.sound, propext

## 4.2 · Passage

[Source](../lean/relay/Passage.lean) · `clocks-and-the-transfer-of-records/lean/relay/Passage.lean`

Forward and reverse site operations.

~~~lean
Passage.flip : ∀ (p q : Passage.Cell × Passage.Cell), Passage.move p = some q → Passage.move q = some p
~~~

Logical axioms · propext

~~~lean
Passage.copy : ∀ (b : Bool),
  Passage.move (Passage.Cell.live b, Passage.Cell.vacant) = some (Passage.Cell.held b, Passage.Cell.live b) ∧
    Passage.move (Passage.Cell.held b, Passage.Cell.live b) = some (Passage.Cell.live b, Passage.Cell.vacant) ∧
      Passage.move (Passage.Cell.held b, Passage.Cell.live !b) = none
~~~

Logical axioms · none

~~~lean
Passage.adjacent : ∀ (b : Bool),
  Passage.move (Passage.Cell.vacant, Passage.Cell.vacant) = none ∧
    Passage.move (Passage.Cell.vacant, Passage.Cell.live b) = none ∧
      Passage.move (Passage.Cell.live b, Passage.Cell.held b) = none ∧
        Passage.move (Passage.Cell.held b, Passage.Cell.held b) = none ∧
          Passage.move (Passage.Cell.held b, Passage.Cell.vacant) = none ∧
            Passage.move (Passage.Cell.live b, Passage.Cell.live b) = none
~~~

Logical axioms · none

~~~lean
Passage.parity : ∀ (x y a b : Passage.Cell),
  Passage.move (x, y) = some (a, b) →
    Passage.occupied x + Passage.occupied y + 1 = Passage.occupied a + Passage.occupied b ∨
      Passage.occupied a + Passage.occupied b + 1 = Passage.occupied x + Passage.occupied y
~~~

Logical axioms · propext

## Chapter 4 · Passage

[Source](../lean/relay/Passage.lean) · `clocks-and-the-transfer-of-records/lean/relay/Passage.lean`

§4.2. Auxiliary checks on encoding the five site symbols and on products of basis coefficients.

~~~lean
@Passage.minimal : ∀ {C : Type} [inst : Fintype C] (encode : Passage.Cell → C) (read : C → Passage.Cell),
  (∀ (x : Passage.Cell), read (encode x) = x) → 5 ≤ Fintype.card C
~~~

Logical axioms · Classical.choice, Quot.sound, propext

~~~lean
Passage.basis : ∀ (a b c d : ℂ), a * d = 0 → a * c = 0 ∨ b * d = 0
~~~

Logical axioms · Classical.choice, Quot.sound, propext

## 4.2 · Native

[Source](../lean/relay/Native.lean) · `clocks-and-the-transfer-of-records/lean/relay/Native.lean`

Completion of partial flips and their effective strengths.

~~~lean
@Native.complete : ∀ {R : Type} [inst : Ring R] (D : R),
  D * D * D = D → Native.plus D * Native.plus D = 1 ∧ Native.minus D * Native.minus D = 1
~~~

Logical axioms · Quot.sound, propext

~~~lean
@Native.sum : ∀ {R : Type} [inst : Ring R] (D : R) (j : Fin 3),
  Native.family D j + Native.family D (j + 1) + Native.family D (j + 2) = 1 + D + D
~~~

Logical axioms · Classical.choice, Quot.sound, propext

~~~lean
Native.balanced : ∀ (q t : ℝ), (t + (1 - q) + (t - (1 - q)) + 1) / 3 = (1 + 2 * t) / 3
~~~

Logical axioms · Classical.choice, Quot.sound, propext

~~~lean
Native.bias : ∀ (q : ℝ), Plane.gap ((0 + (1 - q) + (0 - (1 - q)) + 1) / 3) = Real.log 2 / 2
~~~

Logical axioms · Classical.choice, Quot.sound, propext

~~~lean
Native.rate : ∀ (w : ℝ),
  0 < w → 0 < 2 * (w / 3) * Plane.gap (1 / 3) ∧ 2 * (w / 3) * Plane.gap (1 / 3) = w * Real.log 2 / 3
~~~

Logical axioms · Classical.choice, Quot.sound, propext

~~~lean
@Native.field : ∀ {ι : Type} [inst : Fintype ι] [inst_1 : DecidableEq ι] (D ρ : Native.Mat ι) (j : Fin 3) (a : ℂ),
  have G := a • (Native.family D j + Native.family D (j + 1) + Native.family D (j + 2));
  G * ρ - ρ * G = (2 * a) • (D * ρ - ρ * D)
~~~

Logical axioms · Classical.choice, Quot.sound, propext

~~~lean
@Native.silent : ∀ {ι : Type} [inst : Fintype ι] (D ρ : Native.Mat ι),
  (∀ (i j : ι), (D i j).im = 0) → (∀ (i j : ι), D i j ≠ 0 → (ρ j i).re = 0) → (D * ρ).trace.re = 0
~~~

Logical axioms · Classical.choice, Quot.sound, propext

## Chapter 6 · Ternary

[Source](../lean/relay/Ternary.lean) · `clocks-and-the-transfer-of-records/lean/relay/Ternary.lean`

Auxiliary spectral obstruction on the alternating six-site orbit.

~~~lean
Ternary.correct : ∀ (a b u v : ℝ), 0 < b → u + v = 1 → a ^ 2 = (a ^ 2 + b ^ 2) * u + (a ^ 2 + b ^ 2) * v → False
~~~

Logical axioms · Classical.choice, Quot.sound, propext

~~~lean
Ternary.inverted : ∀ (a b u v : ℝ), 0 < b → u + v = 1 → a ^ 2 = (a ^ 2 + b ^ 2) * u + a ^ 2 * v → u = 0 ∧ v = 1
~~~

Logical axioms · Classical.choice, Quot.sound, propext

~~~lean
Ternary.residue : ∀ (p q r : ℤ), Ternary.defect (1 + 4 * p) (1 + 4 * q) (1 + 4 * r) ≠ 0
~~~

Logical axioms · Quot.sound, propext

~~~lean
Ternary.spectrum : ∀ (x y z a b c : ℤ),
  x = 1 + 4 * a ∧ y = 1 + 4 * b ∧ z = 1 + 4 * c ∨ -x = 1 + 4 * a ∧ -y = 1 + 4 * b ∧ -z = 1 + 4 * c →
    x * y * z ≠ -(x + y + z) ^ 3
~~~

Logical axioms · Classical.choice, Quot.sound, propext

## 6.1 · LocalCue

[Source](../lean/relay/LocalCue.lean) · `clocks-and-the-transfer-of-records/lean/relay/LocalCue.lean`

Sufficiency of local updates and their outputs.

~~~lean
LocalCue.coverage : LocalCue.starts.length = 57 ∧
  LocalCue.starts.getLast? = some (0, 0) ∧
    ((List.range 56).all fun t => [LocalReports.wrA, LocalReports.wrB].all (LocalCue.score t)) = true
~~~

Logical axioms · Classical.choice, Quot.sound, propext

~~~lean
LocalCue.runs : List.take 9
      (List.drop 3 (LocalCue.samples LocalCue.viewA 9) ++ List.drop 1 (LocalCue.samples LocalCue.viewA 10)) =
    List.map (fun h => (2, 0, h)) [0, 1, 0, 1, 1, 0, 0, 1, 0] ∧
  List.take 3 (List.drop 2 (LocalCue.samples LocalCue.viewD 10)) = List.map (fun h => (1, 2, h)) [0, 1, 0] ∧
    List.take 3 (List.drop 1 (LocalCue.samples LocalCue.viewD 19)) = List.map (fun h => (1, 2, h)) [0, 1, 0]
~~~

Logical axioms · propext

## 6.1 · MemorySize

[Source](../lean/relay/MemorySize.lean) · `clocks-and-the-transfer-of-records/lean/relay/MemorySize.lean`

Memory lower bounds without assuming permutation updates.

~~~lean
@MemorySize.four : ∀ {C : Type} [inst : Fintype C] (step : C → C) (emit : C → Bool) (a : C),
  emit a = false →
    emit (step a) = false → emit (step (step a)) = false → emit (step (step (step a))) = true → 4 ≤ Fintype.card C
~~~

Logical axioms · Classical.choice, Quot.sound, propext

~~~lean
@MemorySize.three : ∀ {C : Type} [inst : Fintype C] (step : C → C) (emit : C → Bool) (a b : C),
  emit a = false → emit (step a) = true → emit b = false → emit (step b) = false → 3 ≤ Fintype.card C
~~~

Logical axioms · Classical.choice, Quot.sound, propext

## Chapter 6 · Handoff

[Source](../lean/relay/Handoff.lean) · `clocks-and-the-transfer-of-records/lean/relay/Handoff.lean`

§6.1, after Proposition 6.1. Reversible port exchanges, the three configurations, rejection and reversal of orientation for a supplied handover opportunity.

~~~lean
Handoff.symmetric : ∀ (p : Handoff.Port) (c : Passage.Cell),
  ((Handoff.edge p c).bind fun z => Handoff.edge z.1 z.2) = Option.map (fun x => (p, c)) (Handoff.edge p c)
~~~

Logical axioms · none

~~~lean
Handoff.path : ∀ (b : Bool),
  Handoff.first (Handoff.initial b) = some (Handoff.relay b) ∧
    Handoff.last (Handoff.initial b) = none ∧
      Handoff.first (Handoff.relay b) = some (Handoff.initial b) ∧
        Handoff.last (Handoff.relay b) = some (Handoff.finalState b) ∧
          Handoff.first (Handoff.finalState b) = none ∧ Handoff.last (Handoff.finalState b) = some (Handoff.relay b)
~~~

Logical axioms · none

~~~lean
Handoff.reject : ∀ (x : Handoff.Port),
  (∀ (b : Bool), x ≠ Handoff.Port.source b) →
    Handoff.first (x, Passage.Cell.vacant, Handoff.Port.empty) = none ∧
      Handoff.last (x, Passage.Cell.vacant, Handoff.Port.empty) = none
~~~

Logical axioms · none

~~~lean
Handoff.orientation : ∀ (a b : Handoff.Port) (m : Passage.Cell),
  Handoff.first (b, m, a) = Option.map (fun s => (s.2.2, s.2.1, s.1)) (Handoff.last (a, m, b))
~~~

Logical axioms · propext

## 6.1 · Handoff

[Source](../lean/relay/Handoff.lean) · `clocks-and-the-transfer-of-records/lean/relay/Handoff.lean`

At an eligible contact both local guards signal and both memories clear.

~~~lean
Handoff.release : ∀ (l : ℕ),
  l = 1 ∨ l = 2 →
    LocalCue.cueA (l, 0, 0) 1 = true ∧
      LocalCue.cueD (3 - l, l, 0) 1 = true ∧
        LocalCue.turnA (l, 0, 0) (l, 0, l) 1 = 0 ∧
          LocalCue.turnD (3 - l, l, 0) (3 - l, l, l) 1 = 0 ∧ (6 - (3 - l) - 0) % 3 = l
~~~

Logical axioms · Classical.choice, Quot.sound, propext

## Chapter 4 · Evidence

[Source](../lean/relay/Evidence.lean) · `clocks-and-the-transfer-of-records/lean/relay/Evidence.lean`

§4.4, after Theorem 4.4. Reset loss for a specified overlap and miss probability from unequal strengths.

~~~lean
Evidence.loss : ∀ (p g : ℝ), 1 - Evidence.reset p g = 2 * (1 - g) * p * (1 - p)
~~~

Logical axioms · Classical.choice, Quot.sound, propext

~~~lean
Evidence.earlier : ∀ (p g : ℝ), 0 < p → p < 1 → g < 1 → Evidence.reset p g < 1
~~~

Logical axioms · Classical.choice, Quot.sound, propext

~~~lean
Evidence.halfway : Evidence.reset (1 / 2) 0 = 1 / 2
~~~

Logical axioms · Classical.choice, Quot.sound, propext

~~~lean
Evidence.error : ∀ (a b : ℝ), 0 < a → 1 - (2 * a * b / (a ^ 2 + b ^ 2)) ^ 2 = ((a ^ 2 - b ^ 2) / (a ^ 2 + b ^ 2)) ^ 2
~~~

Logical axioms · Classical.choice, Quot.sound, propext

~~~lean
Evidence.difference : ∀ (e : ℝ), 0 < e → 0 < 1 - (2 * (1 + e) / (1 + (1 + e) ^ 2)) ^ 2
~~~

Logical axioms · Classical.choice, Quot.sound, propext

## 5.1 · Reflection

[Source](../lean/relay/Reflection.lean) · `clocks-and-the-transfer-of-records/lean/relay/Reflection.lean`

Reflection and return for a reversible flow with the stated symmetry. The proof in the text verifies that symmetry for the native equation.

~~~lean
@Reflection.mirror : ∀ {X : Type} (flow : ℝ → X → X) (J : X → X),
  (∀ (t s : ℝ) (x : X), flow (t + s) x = flow t (flow s x)) →
    (∀ (t : ℝ) (x : X), J (flow t x) = flow (-t) (J x)) →
      ∀ (x : X) (T : ℝ), J (flow T x) = flow T x → ∀ (s : ℝ), J (flow (T - s) x) = flow (T + s) x
~~~

Logical axioms · Classical.choice, Quot.sound, propext

~~~lean
@Reflection.reset : ∀ {X : Type} (flow : ℝ → X → X) (J : X → X),
  (∀ (x : X), flow 0 x = x) →
    (∀ (t s : ℝ) (x : X), flow (t + s) x = flow t (flow s x)) →
      (∀ (t : ℝ) (x : X), J (flow t x) = flow (-t) (J x)) →
        ∀ (x : X) (T : ℝ), J x = x → J (flow T x) = flow T x → flow (2 * T) x = x
~~~

Logical axioms · Classical.choice, Quot.sound, propext

## 5.2 · Reflection

[Source](../lean/relay/Reflection.lean) · `clocks-and-the-transfer-of-records/lean/relay/Reflection.lean`

Changing the sign of a component preserves its squared weight and reverses a nonzero current.

~~~lean
Reflection.current : ∀ (a b c : ℝ), 0 < c → 0 < a * b → 2 * c * a * b ≠ 2 * c * a * -b
~~~

Logical axioms · Classical.choice, Quot.sound, propext

~~~lean
Reflection.invisible : ∀ (a b : ℝ), a ^ 2 + b ^ 2 = a ^ 2 + (-b) ^ 2
~~~

Logical axioms · Classical.choice, Quot.sound, propext

## Chapter 5 · Reflection

[Source](../lean/relay/Reflection.lean) · `clocks-and-the-transfer-of-records/lean/relay/Reflection.lean`

An additional relation between the last occupation and the three link strengths under the stated balance equation.

~~~lean
Reflection.last_fraction : ∀ (a b c p : ℝ),
  0 < b →
    a ^ 2 = (b ^ 2 + c ^ 2) * (1 - p) + c ^ 2 * p → b ^ 2 * p = b ^ 2 + c ^ 2 - a ^ 2 ∧ (p > 0 ↔ a ^ 2 < b ^ 2 + c ^ 2)
~~~

Logical axioms · Classical.choice, Quot.sound, propext

## 5.2 · Current

[Source](../lean/relay/Current.lean) · `clocks-and-the-transfer-of-records/lean/relay/Current.lean`

The four scaled equations and opposite onward derivatives.

~~~lean
Current.derivatives : ∀ (t : ℝ),
  HasDerivAt Current.x (-Current.y t) t ∧
    HasDerivAt Current.y (35 / 3 * Current.x t - Current.z t) t ∧
      HasDerivAt Current.z (256 / 21 * Current.y t - Current.w t) t ∧ HasDerivAt Current.w (15 / 7 * Current.z t) t
~~~

Logical axioms · Classical.choice, Quot.sound, propext

~~~lean
Current.start : Current.x 0 = 1 ∧ Current.y 0 = 0 ∧ Current.z 0 = 0 ∧ Current.w 0 = 0
~~~

Logical axioms · Classical.choice, Quot.sound, propext

~~~lean
@Current.onward : ∀ {t : ℝ},
  Real.cos t ^ 2 = 5 / 8 →
    0 < Real.cos t →
      0 < Real.sin t →
        Current.x t = 0 ∧
          Current.y t = 0 ∧
            Current.z t ^ 2 / (35 / 3 * (256 / 21)) = 25 / 32 ∧
              Current.w t ^ 2 / (6400 / 21) = 7 / 32 ∧
                0 < deriv (fun s => (Current.w ^ 2) s / (6400 / 21)) t ∧ Current.x (2 * t) ^ 2 = 81 / 256
~~~

Logical axioms · Classical.choice, Quot.sound, propext

~~~lean
Current.back : Current.x Real.pi = -1 ∧ Current.y Real.pi = 0 ∧ Current.z Real.pi = 0 ∧ Current.w Real.pi = 0
~~~

Logical axioms · Classical.choice, Quot.sound, propext

## Chapter 4 · Completion

[Source](../lean/relay/Completion.lean) · `clocks-and-the-transfer-of-records/lean/relay/Completion.lean`

§4.2, after Proposition 4.2. Minimal reflection counts and the two completions within the stipulated class.

~~~lean
Completion.least : ∀ (n x y z k h : ℤ),
  0 ≤ x →
    0 ≤ y →
      z ≤ n →
        0 < k →
          0 < h →
            n - 2 * x = k + h →
              n - 2 * y = k → n - 2 * z = k - h → 3 ≤ n ∧ (n = 3 → x = 0 ∧ y = 1 ∧ z = 2 ∧ k = 1 ∧ h = 2)
~~~

Logical axioms · Classical.choice, Quot.sound, propext

~~~lean
Completion.alternatives : ∀ (i p m f : ℕ),
  i + p + m + f = 3 → m + f = 1 → p + m = 2 → i = 1 ∧ p = 1 ∧ m = 1 ∧ f = 0 ∨ i = 0 ∧ p = 2 ∧ m = 0 ∧ f = 1
~~~

Logical axioms · Classical.choice, Quot.sound, propext

~~~lean
@Completion.reflection : ∀ {R : Type} [inst : Ring R] (D : R), D * D * D = D → Completion.sign D * Completion.sign D = 1
~~~

Logical axioms · Quot.sound, propext

~~~lean
@Completion.identical : ∀ {R : Type} [inst : Ring R] (D : R),
  1 + Native.plus D + Native.minus D = 1 + D + D ∧ Completion.sign D + Native.plus D + Native.plus D = 1 + D + D
~~~

Logical axioms · propext

## 5.3 · Applications.Delivery

[Source](../lean/Applications/Delivery.lean) · `clocks-and-the-transfer-of-records/lean/Applications/Delivery.lean`

The pair observable, the compressed response and identification by two readings for a specified continuation. The sector reduction is in the text.

~~~lean
DistinctionsDynamics.Delivery.direction_entries : DistinctionsDynamics.Delivery.direction =
  !![0, -Complex.I; Complex.I, 0]
~~~

Logical axioms · Classical.choice, Quot.sound, propext

~~~lean
DistinctionsDynamics.Delivery.binary : DistinctionsCore.IsDistinction DistinctionsDynamics.Delivery.direction
~~~

Logical axioms · Classical.choice, Quot.sound, propext

~~~lean
DistinctionsDynamics.Delivery.measured : ∀ (ρ : DistinctionsCore.State (Fin 2)) (q h : ℝ),
  ρ.M = DistinctionsDynamics.Delivery.block q h →
    DistinctionsCore.reading ρ DistinctionsDynamics.Delivery.occupation = ↑q ∧
      DistinctionsCore.reading ρ DistinctionsDynamics.Delivery.direction = 2 * ↑h ∧
        DistinctionsCore.reading ρ (DistinctionsCore.plusProj DistinctionsDynamics.Delivery.direction) = 1 / 2 + ↑h
~~~

Logical axioms · Classical.choice, Quot.sound, propext

~~~lean
DistinctionsDynamics.Delivery.compressed : ∀ (ρ : DistinctionsCore.State (Fin 2)) (q h r s : ℝ),
  ρ.M = DistinctionsDynamics.Delivery.block q h →
    DistinctionsCore.reading ρ
        ((DistinctionsDynamics.Delivery.row r s).conjTranspose * DistinctionsDynamics.Delivery.row r s) =
      ↑(DistinctionsDynamics.Delivery.observe r s (q, h))
~~~

Logical axioms · Classical.choice, Quot.sound, propext

~~~lean
DistinctionsDynamics.Delivery.recover : ∀ (r s : ℝ),
  r ≠ 0 →
    s ≠ 0 →
      ∀ (d : ℝ × ℝ),
        (s ^ 2 * (1 - d.1) + r ^ 2 * d.1 - DistinctionsDynamics.Delivery.observe r (-s) d) / (2 * r * s) = d.2
~~~

Logical axioms · Classical.choice, Quot.sound, propext

~~~lean
DistinctionsDynamics.Delivery.blind : ∀ (r s : ℝ),
  r * s = 0 →
    ∀ (q h k : ℝ), DistinctionsDynamics.Delivery.observe r s (q, h) = DistinctionsDynamics.Delivery.observe r s (q, k)
~~~

Logical axioms · Classical.choice, Quot.sound, propext

~~~lean
@DistinctionsDynamics.Delivery.identifies : ∀ {A : Type u_1} (r s : A → ℝ) (start probe : A),
  r start = 1 → s start = 0 → r probe ≠ 0 → s probe ≠ 0 → Function.Injective (DistinctionsDynamics.Delivery.profile r s)
~~~

Logical axioms · Classical.choice, Quot.sound, propext

~~~lean
@DistinctionsDynamics.Delivery.exact_information : ∀ {X : Type u_1} {O : Type u_2} {A : Type u_3} (view : X → O)
  (data : X → ℝ × ℝ) (r s : A → ℝ) (start probe : A),
  r start = 1 →
    s start = 0 →
      r probe ≠ 0 →
        s probe ≠ 0 →
          ((∃ predict, ∀ (x : X), predict ⟨view x, ⋯⟩ = DistinctionsDynamics.Delivery.profile r s (data x)) ↔
            CfD.Profiles.fibres view data)
~~~

Logical axioms · Classical.choice, Quot.sound, propext

~~~lean
DistinctionsDynamics.Delivery.two_readings : ∀ (r s : ℝ),
  r ≠ 0 → s ≠ 0 → Function.Injective fun d => (d.1, DistinctionsDynamics.Delivery.observe r (-s) d)
~~~

Logical axioms · Classical.choice, Quot.sound, propext

## Chapter 5 · Applications.Delivery

[Source](../lean/Applications/Delivery.lean) · `clocks-and-the-transfer-of-records/lean/Applications/Delivery.lean`

§5.2. Reversal, return calibration, the finite forecast error and the two-neighbour counterexample.

~~~lean
DistinctionsDynamics.Delivery.reverse_sample : ∀ (r s : ℝ) (d : ℝ × ℝ),
  DistinctionsDynamics.Delivery.observe r s d =
    2 * (s ^ 2 * (1 - d.1) + r ^ 2 * d.1) - DistinctionsDynamics.Delivery.observe r (-s) d
~~~

Logical axioms · Classical.choice, Quot.sound, propext

~~~lean
@DistinctionsDynamics.Delivery.return_slope : ∀ {u v : ℝ → ℝ} {c : ℝ},
  (∀ (s : ℝ), HasDerivAt u (-c * v s) s) → ∀ (x : ℝ), deriv (fun s => u s ^ 2) x = -2 * c * u x * v x
~~~

Logical axioms · Classical.choice, Quot.sound, propext

~~~lean
@DistinctionsDynamics.Delivery.return_derivatives : ∀ {u v : ℝ → ℝ} {c t l : ℝ},
  (∀ (s : ℝ), HasDerivAt u (-c * v s) s) →
    HasDerivAt v l t →
      have B := fun s => u s ^ 2;
      deriv B t = -2 * c * u t * v t ∧ deriv (deriv B) t = 2 * c ^ 2 * v t ^ 2 - 2 * c * u t * l
~~~

Logical axioms · Classical.choice, Quot.sound, propext

~~~lean
@DistinctionsDynamics.Delivery.launch_calibration : ∀ {u v : ℝ → ℝ} {c : ℝ},
  (∀ (s : ℝ), HasDerivAt u (-c * v s) s) →
    HasDerivAt v c 0 → u 0 = 1 → v 0 = 0 → -deriv (deriv fun s => u s ^ 2) 0 / 2 = c ^ 2
~~~

Logical axioms · Classical.choice, Quot.sound, propext

~~~lean
@DistinctionsDynamics.Delivery.incoming_from_return : ∀ {u v : ℝ → ℝ} {c t l : ℝ},
  c ≠ 0 →
    (∀ (s : ℝ), HasDerivAt u (-c * v s) s) →
      HasDerivAt v l t →
        have B := fun s => u s ^ 2;
        DistinctionsDynamics.Delivery.incoming (c ^ 2) (B t) (deriv B t) (deriv (deriv B) t) = v t ^ 2
~~~

Logical axioms · Classical.choice, Quot.sound, propext

~~~lean
DistinctionsDynamics.Delivery.matched_controls : ∀ (u v : ℝ) (d : ℝ × ℝ),
  DistinctionsDynamics.Delivery.observe u v d =
    2 * DistinctionsDynamics.Delivery.baseline d.1 (v ^ 2) (u ^ 2) - DistinctionsDynamics.Delivery.observe u (-v) d
~~~

Logical axioms · Classical.choice, Quot.sound, propext

~~~lean
@DistinctionsDynamics.Delivery.from_reference : ∀ {u v : ℝ → ℝ} {c t d : ℝ},
  (∀ (s : ℝ), HasDerivAt u (-c * v s) s) →
    deriv (fun s => u s ^ 2) d ≠ 0 →
      ∀ (data : ℝ × ℝ),
        have B := fun s => u s ^ 2;
        DistinctionsDynamics.Delivery.observe (u t) (v t) data =
          DistinctionsDynamics.Delivery.forecast (DistinctionsDynamics.Delivery.baseline data.1 (v t ^ 2) (B t))
            (DistinctionsDynamics.Delivery.baseline data.1 (v d ^ 2) (B d)) (deriv B t) (deriv B d)
            (DistinctionsDynamics.Delivery.observe (u d) (-v d) data)
~~~

Logical axioms · Classical.choice, Quot.sound, propext

~~~lean
@DistinctionsDynamics.Delivery.return_only : ∀ {u v : ℝ → ℝ} {c d : ℝ},
  c ≠ 0 →
    (∀ (s : ℝ), HasDerivAt u (-c * v s) s) →
      Differentiable ℝ v →
        HasDerivAt v c 0 →
          u 0 = 1 →
            v 0 = 0 →
              deriv (fun s => u s ^ 2) d ≠ 0 →
                ∀ (data : ℝ × ℝ) (t : ℝ),
                  DistinctionsDynamics.Delivery.observe (u t) (v t) data =
                    DistinctionsDynamics.Delivery.byReturn (fun s => u s ^ 2) data.1
                      (DistinctionsDynamics.Delivery.observe (u d) (-v d) data) d t
~~~

Logical axioms · Classical.choice, Quot.sound, propext

~~~lean
@DistinctionsDynamics.Delivery.forecast_error : ∀ {a b q l a' b' q' l' ε : ℝ},
  0 ≤ a →
    a ≤ 1 →
      0 ≤ b →
        b ≤ 1 →
          0 ≤ q' →
            q' ≤ 1 →
              |a' - a| ≤ ε →
                |b' - b| ≤ ε →
                  |q' - q| ≤ ε →
                    |l' - l| ≤ ε →
                      |2 * DistinctionsDynamics.Delivery.baseline q' a' b' - l' -
                            (2 * DistinctionsDynamics.Delivery.baseline q a b - l)| ≤
                        5 * ε
~~~

Logical axioms · Classical.choice, Quot.sound, propext

~~~lean
@DistinctionsDynamics.Delivery.two_neighbours : ∀ {x : ℝ},
  x ^ 2 = 1 / 2 →
    DistinctionsDynamics.Delivery.observe x (-(x / 2)) (1 / 2, 0) = 5 / 16 ∧
      DistinctionsDynamics.Delivery.observe x (-(3 * x / 4)) (1 / 2, 5 / 48) = 5 / 16 ∧
        DistinctionsDynamics.Delivery.observe x (x / 2) (1 / 2, 0) = 5 / 16 ∧
          DistinctionsDynamics.Delivery.observe x (3 * x / 4) (1 / 2, 5 / 48) = 15 / 32
~~~

Logical axioms · Classical.choice, Quot.sound, propext

## 5.2 · Applications.Delivery

[Source](../lean/Applications/Delivery.lean) · `clocks-and-the-transfer-of-records/lean/Applications/Delivery.lean`

Equal final occupation and opposite derivatives at the two visits.

~~~lean
DistinctionsDynamics.Delivery.turning : ∀ (t : ℝ),
  DistinctionsDynamics.Delivery.terminal (Real.pi - t) = DistinctionsDynamics.Delivery.terminal t
~~~

Logical axioms · Classical.choice, Quot.sound, propext

~~~lean
DistinctionsDynamics.Delivery.oriented : ∀ (t : ℝ),
  deriv DistinctionsDynamics.Delivery.terminal (Real.pi - t) = -deriv DistinctionsDynamics.Delivery.terminal t
~~~

Logical axioms · Classical.choice, Quot.sound, propext

~~~lean
@DistinctionsDynamics.Delivery.same_reading_opposite_rates : ∀ {t : ℝ},
  Real.cos t ^ 2 = 5 / 8 →
    0 < Real.cos t →
      0 < Real.sin t →
        DistinctionsDynamics.Delivery.terminal t = 7 / 32 ∧
          DistinctionsDynamics.Delivery.terminal (Real.pi - t) = 7 / 32 ∧
            0 < deriv DistinctionsDynamics.Delivery.terminal t ∧
              deriv DistinctionsDynamics.Delivery.terminal (Real.pi - t) < 0
~~~

Logical axioms · Classical.choice, Quot.sound, propext

## 5.4 · Applications.InternalCalibration

[Source](../lean/Applications/InternalCalibration.lean) · `clocks-and-the-transfer-of-records/lean/Applications/InternalCalibration.lean`

Pair effects, labelled readings, cancellation of the writing parameter and prediction from two independent equations. The reader and common response are assumed.

~~~lean
DistinctionsDynamics.InternalCalibration.read_effect : ∀ (ρ : DistinctionsCore.State (Fin 2)) (q h a b x k : ℝ),
  ρ.M = DistinctionsDynamics.Delivery.block q h →
    DistinctionsCore.reading ρ (DistinctionsDynamics.InternalCalibration.form a b x k) =
      ↑(DistinctionsDynamics.InternalCalibration.response a b k q h)
~~~

Logical axioms · Classical.choice, Quot.sound, propext

~~~lean
DistinctionsDynamics.InternalCalibration.terminal_effect : ∀ (u v : ℝ),
  (DistinctionsDynamics.Delivery.row u v).conjTranspose * DistinctionsDynamics.Delivery.row u v =
    DistinctionsDynamics.InternalCalibration.form (v ^ 2) (u ^ 2) 0 (2 * u * v)
~~~

Logical axioms · Classical.choice, Quot.sound, propext

~~~lean
DistinctionsDynamics.InternalCalibration.terminal_reading : ∀ (u v q h : ℝ),
  DistinctionsDynamics.InternalCalibration.response (v ^ 2) (u ^ 2) (2 * u * v) q h =
    DistinctionsDynamics.Delivery.observe u v (q, h)
~~~

Logical axioms · Classical.choice, Quot.sound, propext

~~~lean
DistinctionsDynamics.InternalCalibration.label_compression : ∀ (E P : DistinctionsDynamics.Delivery.Pair) (i j : Fin 2),
  Matrix.kronecker E P (i, i) (j, j) = DistinctionsDynamics.InternalCalibration.labelled E P i j
~~~

Logical axioms · Classical.choice, Quot.sound, propext

~~~lean
DistinctionsDynamics.InternalCalibration.label_readings : ∀ (ρ : DistinctionsCore.State (Fin 2)) (p g a b x k : ℝ),
  ρ.M = DistinctionsDynamics.Delivery.block p g →
    have E := DistinctionsDynamics.InternalCalibration.form a b x k;
    DistinctionsCore.reading ρ
          (DistinctionsDynamics.InternalCalibration.labelled E (1 - DistinctionsDynamics.Delivery.occupation)) =
        (1 - ↑p) * ↑a ∧
      DistinctionsCore.reading ρ
            (DistinctionsDynamics.InternalCalibration.labelled E DistinctionsDynamics.Delivery.occupation) =
          ↑p * ↑b ∧
        DistinctionsCore.reading ρ
            (DistinctionsDynamics.InternalCalibration.labelled E DistinctionsDynamics.Delivery.link) =
          ↑g * ↑k
~~~

Logical axioms · Classical.choice, Quot.sound, propext

~~~lean
DistinctionsDynamics.InternalCalibration.preparation : ∀ (t : ℝ),
  have p := Real.sin t ^ 2;
  have g := Real.cos t * Real.sin t;
  1 - p = Real.cos t ^ 2 ∧ g ^ 2 = p * (1 - p)
~~~

Logical axioms · Classical.choice, Quot.sound, propext

~~~lean
DistinctionsDynamics.InternalCalibration.cancel_write : ∀ (a b k q h g : ℝ),
  g ≠ 0 →
    DistinctionsDynamics.InternalCalibration.response a b k q h =
      DistinctionsDynamics.InternalCalibration.calibrated a b (g * k) q (h / g)
~~~

Logical axioms · Classical.choice, Quot.sound, propext

~~~lean
@DistinctionsDynamics.InternalCalibration.identifiable_reading : ∀ {p g : ℝ},
  p ≠ 0 →
    1 - p ≠ 0 →
      g ≠ 0 →
        ∀ (q h a b k : ℝ),
          DistinctionsDynamics.InternalCalibration.response a b k q h =
            DistinctionsDynamics.InternalCalibration.calibrated ((1 - p) * a / (1 - p)) (p * b / p) (g * k) q (h / g)
~~~

Logical axioms · Classical.choice, Quot.sound, propext

~~~lean
@DistinctionsDynamics.InternalCalibration.recover_populations : ∀ {p : ℝ},
  p ≠ 0 → 1 - p ≠ 0 → ∀ (a b : ℝ), (1 - p) * a / (1 - p) = a ∧ p * b / p = b
~~~

Logical axioms · Classical.choice, Quot.sound, propext

~~~lean
DistinctionsDynamics.InternalCalibration.conditional : ∀ (N C : DistinctionsDynamics.InternalCalibration.Test)
  (p q z : ℝ),
  0 < DistinctionsDynamics.InternalCalibration.weight C q z →
    (DistinctionsDynamics.InternalCalibration.weight N q z / DistinctionsDynamics.InternalCalibration.weight C q z = p ↔
      DistinctionsDynamics.InternalCalibration.holds (DistinctionsDynamics.InternalCalibration.constraint N C p) q z)
~~~

Logical axioms · Classical.choice, Quot.sound, propext

~~~lean
@DistinctionsDynamics.InternalCalibration.solve_pair : ∀ {L R : DistinctionsDynamics.InternalCalibration.Equation}
  {q z : ℝ},
  DistinctionsDynamics.InternalCalibration.holds L q z →
    DistinctionsDynamics.InternalCalibration.holds R q z →
      DistinctionsDynamics.InternalCalibration.det L R ≠ 0 →
        DistinctionsDynamics.InternalCalibration.population L R = q ∧
          DistinctionsDynamics.InternalCalibration.ratio L R = z
~~~

Logical axioms · Classical.choice, Quot.sound, propext

~~~lean
DistinctionsDynamics.InternalCalibration.forecast_two : ∀
  (N₁ C₁ N₂ C₂ N₃ C₃ : DistinctionsDynamics.InternalCalibration.Test) (p₁ p₂ q z : ℝ),
  0 < DistinctionsDynamics.InternalCalibration.weight C₁ q z →
    0 < DistinctionsDynamics.InternalCalibration.weight C₂ q z →
      0 < DistinctionsDynamics.InternalCalibration.weight C₃ q z →
        DistinctionsDynamics.InternalCalibration.weight N₁ q z /
              DistinctionsDynamics.InternalCalibration.weight C₁ q z =
            p₁ →
          DistinctionsDynamics.InternalCalibration.weight N₂ q z /
                DistinctionsDynamics.InternalCalibration.weight C₂ q z =
              p₂ →
            DistinctionsDynamics.InternalCalibration.det (DistinctionsDynamics.InternalCalibration.constraint N₁ C₁ p₁)
                  (DistinctionsDynamics.InternalCalibration.constraint N₂ C₂ p₂) ≠
                0 →
              have L := DistinctionsDynamics.InternalCalibration.constraint N₁ C₁ p₁;
              have R := DistinctionsDynamics.InternalCalibration.constraint N₂ C₂ p₂;
              0 <
                  DistinctionsDynamics.InternalCalibration.weight C₃
                    (DistinctionsDynamics.InternalCalibration.population L R)
                    (DistinctionsDynamics.InternalCalibration.ratio L R) ∧
                DistinctionsDynamics.InternalCalibration.prediction L R N₃ C₃ =
                  DistinctionsDynamics.InternalCalibration.weight N₃ q z /
                    DistinctionsDynamics.InternalCalibration.weight C₃ q z
~~~

Logical axioms · Classical.choice, Quot.sound, propext

## 5.6 · Applications.InternalCalibration

[Source](../lean/Applications/InternalCalibration.lean) · `clocks-and-the-transfer-of-records/lean/Applications/InternalCalibration.lean`

Finite clock moments, sharpness on the first sweep, the one-link recurrence and uniqueness for finite exponential sums. The text relates the frequency bound to the generator.

~~~lean
DistinctionsDynamics.InternalCalibration.clock_moments : ∀ (p : ℝ),
  DistinctionsDynamics.InternalCalibration.source p + DistinctionsDynamics.InternalCalibration.middle p +
        DistinctionsDynamics.InternalCalibration.last p =
      1 ∧
    DistinctionsDynamics.InternalCalibration.middle p / 2 + DistinctionsDynamics.InternalCalibration.last p = p ∧
      DistinctionsDynamics.InternalCalibration.last p = p ^ 2
~~~

Logical axioms · Classical.choice, Quot.sound, propext

~~~lean
@DistinctionsDynamics.InternalCalibration.variance : ∀ {ι : Type} [inst : Fintype ι] (w x : ι → ℝ),
  ∑ i, w i = 1 →
    (DistinctionsDynamics.InternalCalibration.avg w fun i => DistinctionsDynamics.InternalCalibration.last (x i)) -
        ((DistinctionsDynamics.InternalCalibration.avg w fun i =>
                DistinctionsDynamics.InternalCalibration.middle (x i)) /
              2 +
            DistinctionsDynamics.InternalCalibration.avg w fun i =>
              DistinctionsDynamics.InternalCalibration.last (x i)) ^
          2 =
      ∑ i, w i * (x i - DistinctionsDynamics.InternalCalibration.avg w x) ^ 2
~~~

Logical axioms · Classical.choice, Quot.sound, propext

~~~lean
@DistinctionsDynamics.InternalCalibration.sharp_clock : ∀ {ι : Type} [inst : Fintype ι] (w x : ι → ℝ),
  ∑ i, w i = 1 →
    (∀ (i : ι), 0 < w i) →
      ((DistinctionsDynamics.InternalCalibration.avg w fun i => DistinctionsDynamics.InternalCalibration.last (x i)) =
          ((DistinctionsDynamics.InternalCalibration.avg w fun i =>
                  DistinctionsDynamics.InternalCalibration.middle (x i)) /
                2 +
              DistinctionsDynamics.InternalCalibration.avg w fun i =>
                DistinctionsDynamics.InternalCalibration.last (x i)) ^
            2 ↔
        ∀ (i : ι), x i = DistinctionsDynamics.InternalCalibration.avg w x)
~~~

Logical axioms · Classical.choice, Quot.sound, propext

~~~lean
@DistinctionsDynamics.InternalCalibration.sharp_phase : ∀ {x y : ℝ},
  0 ≤ x → x ≤ Real.pi / 2 → 0 ≤ y → y ≤ Real.pi / 2 → Real.sin x ^ 2 = Real.sin y ^ 2 → x = y
~~~

Logical axioms · Classical.choice, Quot.sound, propext

~~~lean
@DistinctionsDynamics.InternalCalibration.binary_ambiguity : ∀ {a x b : ℝ},
  a < x → x < b → ∃ w, 0 < w ∧ w < 1 ∧ x = (1 - w) * a + w * b
~~~

Logical axioms · Classical.choice, Quot.sound, propext

~~~lean
DistinctionsDynamics.InternalCalibration.centred_signal : ∀ (q h t : ℝ),
  2 * DistinctionsDynamics.Delivery.observe (Real.cos t) (Real.sin t) (q, h) - 1 =
    DistinctionsDynamics.InternalCalibration.wave (2 * q - 1) (2 * h) (2 * t)
~~~

Logical axioms · Classical.choice, Quot.sound, propext

~~~lean
DistinctionsDynamics.InternalCalibration.symmetric_wave : ∀ (a b t d : ℝ),
  DistinctionsDynamics.InternalCalibration.wave a b (t + d) +
      DistinctionsDynamics.InternalCalibration.wave a b (t - d) =
    2 * Real.cos d * DistinctionsDynamics.InternalCalibration.wave a b t
~~~

Logical axioms · Classical.choice, Quot.sound, propext

~~~lean
DistinctionsDynamics.InternalCalibration.next_reading : ∀ (a b t d : ℝ),
  DistinctionsDynamics.InternalCalibration.wave a b t ≠ 0 →
    DistinctionsDynamics.InternalCalibration.wave a b (t + d + d) =
      (DistinctionsDynamics.InternalCalibration.wave a b (t + d) +
              DistinctionsDynamics.InternalCalibration.wave a b (t - d)) *
            DistinctionsDynamics.InternalCalibration.wave a b (t + d) /
          DistinctionsDynamics.InternalCalibration.wave a b t -
        DistinctionsDynamics.InternalCalibration.wave a b t
~~~

Logical axioms · Classical.choice, Quot.sound, propext

~~~lean
DistinctionsDynamics.InternalCalibration.shift : ∀ (z : ℂ) (s : DistinctionsDynamics.InternalCalibration.Spectrum)
  (n : ℕ),
  DistinctionsDynamics.InternalCalibration.sample (DistinctionsDynamics.InternalCalibration.eliminate z s) n =
    DistinctionsDynamics.InternalCalibration.sample s (n + 1) - z * DistinctionsDynamics.InternalCalibration.sample s n
~~~

Logical axioms · Classical.choice, Quot.sound, propext

~~~lean
DistinctionsDynamics.InternalCalibration.vanish : ∀ (s : DistinctionsDynamics.InternalCalibration.Spectrum),
  (∀ n < List.length s, DistinctionsDynamics.InternalCalibration.sample s n = 0) →
    ∀ (n : ℕ), DistinctionsDynamics.InternalCalibration.sample s n = 0
~~~

Logical axioms · Classical.choice, Quot.sound, propext

~~~lean
DistinctionsDynamics.InternalCalibration.identify_spectrum : ∀
  (s t : DistinctionsDynamics.InternalCalibration.Spectrum),
  (∀ n < List.length s + List.length t,
      DistinctionsDynamics.InternalCalibration.sample s n = DistinctionsDynamics.InternalCalibration.sample t n) →
    DistinctionsDynamics.InternalCalibration.sample s = DistinctionsDynamics.InternalCalibration.sample t
~~~

Logical axioms · Classical.choice, Quot.sound, propext

~~~lean
DistinctionsDynamics.InternalCalibration.finite_decoder : ∀ (r : ℕ),
  let S := { s // List.length s ≤ r };
  have read := fun s n => DistinctionsDynamics.InternalCalibration.sample ↑s ↑n;
  ∃ decode, ∀ (s : S), decode ⟨read s, ⋯⟩ = DistinctionsDynamics.InternalCalibration.sample ↑s
~~~

Logical axioms · Classical.choice, Quot.sound, propext

~~~lean
DistinctionsDynamics.InternalCalibration.fold : ∀ (t : ℝ),
  Real.sin (Real.pi - t) ^ 2 = Real.sin t ^ 2 ∧
    DistinctionsDynamics.InternalCalibration.wave 0 1 (2 * (Real.pi - t)) =
      -DistinctionsDynamics.InternalCalibration.wave 0 1 (2 * t)
~~~

Logical axioms · Classical.choice, Quot.sound, propext

## 5.5 · Applications.InternalCalibration

[Source](../lean/Applications/InternalCalibration.lean) · `clocks-and-the-transfer-of-records/lean/Applications/InternalCalibration.lean`

Ordered clock weights, the sine determinant and the withheld prediction under the sampling hypotheses.

~~~lean
@DistinctionsDynamics.InternalCalibration.clock_order : ∀ {x y : ℝ},
  0 < x →
    y < 1 →
      x < y →
        0 <
            DistinctionsDynamics.InternalCalibration.source x * DistinctionsDynamics.InternalCalibration.middle y -
              DistinctionsDynamics.InternalCalibration.source y * DistinctionsDynamics.InternalCalibration.middle x ∧
          0 <
              DistinctionsDynamics.InternalCalibration.middle x * DistinctionsDynamics.InternalCalibration.last y -
                DistinctionsDynamics.InternalCalibration.middle y * DistinctionsDynamics.InternalCalibration.last x ∧
            0 <
              DistinctionsDynamics.InternalCalibration.source x * DistinctionsDynamics.InternalCalibration.last y -
                DistinctionsDynamics.InternalCalibration.source y * DistinctionsDynamics.InternalCalibration.last x
~~~

Logical axioms · Classical.choice, Quot.sound, propext

~~~lean
@DistinctionsDynamics.InternalCalibration.pair_sum : ∀ {ι : Type} [inst : Fintype ι] (a b φ : ι → ℝ),
  ∑ i, ∑ j, (a i * b j - a j * b i) * Real.sin (φ j - φ i) =
    2 *
      (DistinctionsDynamics.InternalCalibration.cosineSum a φ * DistinctionsDynamics.InternalCalibration.sineSum b φ -
        DistinctionsDynamics.InternalCalibration.cosineSum b φ * DistinctionsDynamics.InternalCalibration.sineSum a φ)
~~~

Logical axioms · Classical.choice, Quot.sound, propext

~~~lean
@DistinctionsDynamics.InternalCalibration.ordered_bins : ∀ {ι : Type} [inst : Fintype ι] (a b φ : ι → ℝ),
  (∀ (i j : ι), φ i < φ j → a j * b i < a i * b j) →
    (∀ (i j : ι), φ j - φ i < Real.pi) →
      (∃ i j, φ i < φ j) →
        0 <
          DistinctionsDynamics.InternalCalibration.cosineSum a φ *
              DistinctionsDynamics.InternalCalibration.sineSum b φ -
            DistinctionsDynamics.InternalCalibration.cosineSum b φ *
              DistinctionsDynamics.InternalCalibration.sineSum a φ
~~~

Logical axioms · Classical.choice, Quot.sound, propext

~~~lean
DistinctionsDynamics.InternalCalibration.holdout_example : have one :=
  { x := 64 / 107, y := 3 / 10 * (371 / 535), rhs := 1121 / 2140 - 43 / 214 };
have two := { x := 0, y := 3 / 10 * (179 / 215), rhs := 609 / 860 - 1 / 2 };
DistinctionsDynamics.InternalCalibration.det one two ≠ 0 ∧
  DistinctionsDynamics.InternalCalibration.population one two = 1 / 4 ∧
    DistinctionsDynamics.InternalCalibration.ratio one two = 5 / 6 ∧
      DistinctionsDynamics.InternalCalibration.prediction one two
          { a := 171 / 214, b := 43 / 214, d := 3 / 10 * (371 / 535) } { a := 1, b := 1, d := 0 } =
        1761 / 2140
~~~

Logical axioms · Classical.choice, Quot.sound, propext

~~~lean
DistinctionsDynamics.InternalCalibration.from_orbit : ∀ (t : ℝ),
  Orbit.x t ^ 2 = DistinctionsDynamics.InternalCalibration.source (Real.sin t ^ 2) ∧
    Orbit.y t ^ 2 = DistinctionsDynamics.InternalCalibration.middle (Real.sin t ^ 2) ∧
      Orbit.z t ^ 2 = DistinctionsDynamics.InternalCalibration.last (Real.sin t ^ 2)
~~~

Logical axioms · Classical.choice, Quot.sound, propext

~~~lean
@DistinctionsDynamics.InternalCalibration.weighted_order : ∀ {i j a b c d : ℝ},
  0 < i → 0 < j → 0 < a * d - b * c → j * b * (i * c) < i * a * (j * d)
~~~

Logical axioms · Classical.choice, Quot.sound, propext

~~~lean
@DistinctionsDynamics.InternalCalibration.conditional_det : ∀ {ι : Type} [inst : Fintype ι] {a b φ : ι → ℝ} {g u v : ℝ},
  g ≠ 0 →
    0 < u →
      0 < v →
        (∀ (i j : ι), φ i < φ j → a j * b i < a i * b j) →
          (∀ (i j : ι), φ j - φ i < Real.pi) →
            (∃ i j, φ i < φ j) →
              DistinctionsDynamics.InternalCalibration.cosineSum a φ / u *
                    (g * DistinctionsDynamics.InternalCalibration.sineSum b φ / v) -
                  DistinctionsDynamics.InternalCalibration.cosineSum b φ / v *
                    (g * DistinctionsDynamics.InternalCalibration.sineSum a φ / u) ≠
                0
~~~

Logical axioms · Classical.choice, Quot.sound, propext

## Chapter 5 · Applications.InternalCalibration

[Source](../lean/Applications/InternalCalibration.lean) · `clocks-and-the-transfer-of-records/lean/Applications/InternalCalibration.lean`

§5.3. Two orders agree on one input column and differ on the other.

~~~lean
@DistinctionsDynamics.InternalCalibration.column_failure : ∀ {c : ℝ},
  c ^ 2 = 1 / 2 →
    DistinctionsDynamics.InternalCalibration.routeOne c (0, 0, 0, 1) =
        DistinctionsDynamics.InternalCalibration.routeTwo c (0, 0, 0, 1) ∧
      (DistinctionsDynamics.InternalCalibration.routeOne c (0, 0, 1, 0)).2.2.2 ^ 2 = 1 / 4 ∧
        (DistinctionsDynamics.InternalCalibration.routeTwo c (0, 0, 1, 0)).2.2.2 ^ 2 = 0
~~~

Logical axioms · Classical.choice, Quot.sound, propext

## 5.7 · Applications.InternalCalibration

[Source](../lean/Applications/InternalCalibration.lean) · `clocks-and-the-transfer-of-records/lean/Applications/InternalCalibration.lean`

The writer polynomial, binary completions, motion on the blank input and cancellation of a positive success factor. Access to the pointer levels is supplied.

~~~lean
@DistinctionsDynamics.InternalCalibration.writer_square : ∀ {ι : Type} [inst : Fintype ι] {V : Type}
  [inst_1 : AddCommGroup V] [inst_2 : Module ℂ V] [inst_3 : DecidableEq ι] (P : ι → Module.End ℂ V),
  (∀ (x : V), ∑ i, (P i) x = x) →
    (∀ (i j : ι) (x : V), (P i) ((P j) x) = if i = j then (P i) x else 0) →
      ∀ (x : V) (y : ι → V),
        (DistinctionsDynamics.InternalCalibration.writer P)
            ((DistinctionsDynamics.InternalCalibration.writer P) (x, y)) =
          (x, fun i => (P i) (y i))
~~~

Logical axioms · Classical.choice, Quot.sound, propext

~~~lean
@DistinctionsDynamics.InternalCalibration.writer_cubic : ∀ {ι : Type} [inst : Fintype ι] {V : Type}
  [inst_1 : AddCommGroup V] [inst_2 : Module ℂ V] [inst_3 : DecidableEq ι] (P : ι → Module.End ℂ V),
  (∀ (x : V), ∑ i, (P i) x = x) →
    (∀ (i j : ι) (x : V), (P i) ((P j) x) = if i = j then (P i) x else 0) →
      DistinctionsDynamics.InternalCalibration.writer P * DistinctionsDynamics.InternalCalibration.writer P *
          DistinctionsDynamics.InternalCalibration.writer P =
        DistinctionsDynamics.InternalCalibration.writer P
~~~

Logical axioms · Classical.choice, Quot.sound, propext

~~~lean
@DistinctionsDynamics.InternalCalibration.binary_writer : ∀ {ι : Type} [inst : Fintype ι] {V : Type}
  [inst_1 : AddCommGroup V] [inst_2 : Module ℂ V] [inst_3 : DecidableEq ι] (P : ι → Module.End ℂ V),
  (∀ (x : V), ∑ i, (P i) x = x) →
    (∀ (i j : ι) (x : V), (P i) ((P j) x) = if i = j then (P i) x else 0) →
      have D := DistinctionsDynamics.InternalCalibration.writer P;
      Native.plus D * Native.plus D = 1 ∧ Native.minus D * Native.minus D = 1
~~~

Logical axioms · Classical.choice, Quot.sound, propext

~~~lean
@DistinctionsDynamics.InternalCalibration.pointer_motion : ∀ {ι : Type} [inst : Fintype ι] {V : Type}
  [inst_1 : AddCommGroup V] [inst_2 : Module ℂ V] [inst_3 : DecidableEq ι] (P : ι → Module.End ℂ V),
  (∀ (x : V), ∑ i, (P i) x = x) →
    (∀ (i j : ι) (x : V), (P i) ((P j) x) = if i = j then (P i) x else 0) →
      ∀ (x : V) (α β : ℂ),
        (DistinctionsDynamics.InternalCalibration.writer P) (α • x, fun i => β • (P i) x) =
          (β • x, fun i => α • (P i) x)
~~~

Logical axioms · Classical.choice, Quot.sound, propext

~~~lean
DistinctionsDynamics.InternalCalibration.successful_read : ∀ (p n s : ℝ),
  0 < s → 0 < p → 0 < s * p ∧ s * n / (s * p) = n / p
~~~

Logical axioms · Classical.choice, Quot.sound, propext

## Chapter 5 · Applications.InternalCalibration

[Source](../lean/Applications/InternalCalibration.lean) · `clocks-and-the-transfer-of-records/lean/Applications/InternalCalibration.lean`

§5.5. Later occupation after a partial recording of the signal.

~~~lean
DistinctionsDynamics.InternalCalibration.later_change : ∀ (s : ℝ),
  DistinctionsDynamics.Delivery.observe (Real.cos (Real.pi / 4)) (Real.sin (Real.pi / 4)) (1 / 2, (1 - s) / 2) =
    1 - s / 2
~~~

Logical axioms · Classical.choice, Quot.sound, propext
