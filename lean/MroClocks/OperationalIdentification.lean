import MroRecords.PredictiveClosure

/-! # Finite record simplices, actual state realizations, and record disturbance

This module constructs a pure DiR vector state for every finite probability
law and proves its fixed diagonal-event probabilities. It also constructs the
binary prefix law from finite atoms, with explicit treatment of zero prefixes.

The connection from these states/laws to a chosen sequence of native acts uses
the manuscript's R.36/T.19 realization arguments. That native compiler and its
execution/selection are not formalized or assumed as a new axiom here.
-/

namespace DistinctionsDynamics.OperationalIdentification

open DistinctionsCore Matrix
open DistinctionsDynamics.PredictiveClosure
open scoped BigOperators ComplexOrder MatrixOrder

section PureSimplex

variable {A : Type*} [Fintype A] [DecidableEq A]

/-- Square-root amplitudes of a supplied finite law. Zero weights stay zero. -/
noncomputable def lawVector (p : A → ℝ) : A → ℂ := fun a => Real.sqrt (p a)

omit [DecidableEq A] in
theorem lawVector_norm (p : A → ℝ) (hp : ∀ a, 0 ≤ p a) (hs : ∑ a, p a = 1) :
    star (lawVector p) ⬝ᵥ lawVector p = 1 := by
  simp only [dotProduct, lawVector, Pi.star_apply, Complex.star_def, Complex.conj_ofReal]
  calc
    (∑ a, (Real.sqrt (p a) : ℂ) * (Real.sqrt (p a) : ℂ)) = ∑ a, (p a : ℂ) := by
      apply Finset.sum_congr rfl
      intro a _
      exact_mod_cast Real.mul_self_sqrt (hp a)
    _ = 1 := by exact_mod_cast hs

/-- A concrete normalized positive matrix, not a postulated output law. -/
noncomputable def lawState (p : A → ℝ) (hp : ∀ a, 0 ≤ p a) (hs : ∑ a, p a = 1) :
    State A := vecState (lawVector p) (lawVector_norm p hp hs)

theorem lawState_isPure (p : A → ℝ) (hp : ∀ a, 0 ≤ p a) (hs : ∑ a, p a = 1) :
    (lawState p hp hs).IsPure := vecState_isPure _ _

theorem lawState_diagonal (p : A → ℝ) (hp : ∀ a, 0 ≤ p a)
    (hs : ∑ a, p a = 1) (a : A) : (lawState p hp hs).M a a = (p a : ℂ) := by
  simp only [lawState, vecState_M, Matrix.vecMulVec_apply, lawVector,
    Pi.star_apply, Complex.star_def, Complex.conj_ofReal]
  exact_mod_cast Real.mul_self_sqrt (hp a)

/-- The fixed diagonal projection for a subset of finite record atoms. -/
def eventProjection (s : Finset A) : Mat A :=
  Matrix.diagonal fun a => if a ∈ s then 1 else 0

theorem eventProjection_isProj (s : Finset A) : IsProj (eventProjection s) := by
  constructor
  · change (eventProjection s)ᴴ = eventProjection s
    ext i j
    by_cases hij : i = j
    · subst j
      by_cases hi : i ∈ s <;> simp [eventProjection, Matrix.conjTranspose_apply, hi]
    · simp [eventProjection, Matrix.conjTranspose_apply, hij, Ne.symm hij]
  · simp only [eventProjection, Matrix.diagonal_mul_diagonal]
    congr 1
    funext a
    split_ifs <;> norm_num

/-- Every event probability is the sum of its prescribed atomic weights. -/
theorem lawState_event_reading (p : A → ℝ) (hp : ∀ a, 0 ≤ p a)
    (hs : ∑ a, p a = 1) (s : Finset A) :
    reading (lawState p hp hs) (eventProjection s) = (∑ a ∈ s, p a : ℝ) := by
  simp only [reading, eventProjection, Matrix.trace, Matrix.diag_apply,
    Matrix.mul_diagonal, lawState_diagonal]
  simp only [mul_ite, mul_one, mul_zero]
  norm_cast
  simp

theorem lawState_singleton_reading (p : A → ℝ) (hp : ∀ a, 0 ≤ p a)
    (hs : ∑ a, p a = 1) (a : A) :
    reading (lawState p hp hs) (eventProjection {a}) = (p a : ℂ) := by
  rw [lawState_event_reading]
  simp

/-- Distinct probability vectors give genuinely different matrices on the
same fixed finite stage, although all the constructed states are pure. -/
theorem lawState_injective (p q : A → ℝ) (hp : ∀ a, 0 ≤ p a)
    (hq : ∀ a, 0 ≤ q a) (hs : ∑ a, p a = 1) (ht : ∑ a, q a = 1)
    (heq : lawState p hp hs = lawState q hq ht) : p = q := by
  funext a
  have h := congrArg (fun ρ : State A => ρ.M a a) heq
  simpa only [lawState_diagonal, Complex.ofReal_inj] using h

theorem lawState_cost [Nonempty A] (p : A → ℝ) (hp : ∀ a, 0 ≤ p a)
    (hs : ∑ a, p a = 1) : stageCost (lawState p hp hs) = Real.log (dim A) :=
  (stageCost_eq_log_dim_iff _).mpr (lawState_isPure p hp hs)

/-- Unreading a complete label record dephases the concrete pure state. -/
theorem lawState_dephase (p : A → ℝ) (hp : ∀ a, 0 ≤ p a)
    (hs : ∑ a, p a = 1) :
    dephase (lawState p hp hs).M = Matrix.diagonal (fun a => (p a : ℂ)) := by
  rw [dephase_apply]
  congr 1
  funext a
  exact lawState_diagonal p hp hs a

/-- The overlap of the pre-record pure state with its unread fully resolved
record output is the collision probability of the record law. -/
theorem unread_record_overlap (p : A → ℝ) (hp : ∀ a, 0 ≤ p a)
    (hs : ∑ a, p a = 1) :
    ((lawState p hp hs).M * dephase (lawState p hp hs).M).trace =
      (∑ a, p a ^ 2 : ℝ) := by
  rw [lawState_dephase]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_diagonal, lawState_diagonal]
  push_cast
  congr 1
  funext a
  ring

/-- For `m` equally weighted resolved outcomes the unread pure-state overlap
is `1/m`; the hypothesis here names the common actual record probability. -/
theorem uniform_unread_record_overlap (p : A → ℝ) (hp : ∀ a, 0 ≤ p a)
    (hs : ∑ a, p a = 1) (c : ℝ) (hc : ∀ a, p a = c) :
    ((lawState p hp hs).M * dephase (lawState p hp hs).M).trace = (c : ℂ) := by
  rw [unread_record_overlap]
  congr 1
  calc
    (∑ a, p a ^ 2) = ∑ a, c * p a := by
      apply Finset.sum_congr rfl
      intro a _
      rw [hc a]
      ring
    _ = c := by rw [← Finset.mul_sum, hs, mul_one]

end PureSimplex

section ConcreteBinaryPrefixes

variable {A : Type*} [Fintype A] [DecidableEq A]

/-- A finite atom determines its binary labels. The stream can be padded
after the finite horizon; no infinite random resource is introduced. -/
def prefixMatches (label : A → ℕ → Bool) (h : List Bool) : A → Prop :=
  h.reverseRecOn (fun _ => True)
    (fun past b pred a => pred a ∧ label a past.length = b)

omit [Fintype A] [DecidableEq A] in
@[simp] theorem prefixMatches_empty (label : A → ℕ → Bool) (a : A) :
    prefixMatches label [] a := by simp [prefixMatches]

omit [Fintype A] [DecidableEq A] in
theorem prefixMatches_child (label : A → ℕ → Bool) (h : List Bool) (b : Bool) (a : A) :
    prefixMatches label (h ++ [b]) a ↔ prefixMatches label h a ∧ label a h.length = b := by
  unfold prefixMatches
  rw [List.reverseRecOn_concat]

/-- The actual subset of finite atoms represented by a binary prefix. -/
noncomputable def prefixSet (label : A → ℕ → Bool) (h : List Bool) : Finset A := by
  classical
  exact Finset.univ.filter (prefixMatches label h)

noncomputable def prefixWeight (p : A → ℝ) (label : A → ℕ → Bool) (h : List Bool) : ℝ :=
  ∑ a ∈ prefixSet label h, p a

omit [DecidableEq A] in
theorem prefixWeight_empty (p : A → ℝ) (label : A → ℕ → Bool) :
    prefixWeight p label [] = ∑ a, p a := by
  classical
  simp [prefixWeight, prefixSet, prefixMatches]

omit [DecidableEq A] in
theorem prefixWeight_nonneg (p : A → ℝ) (hp : ∀ a, 0 ≤ p a)
    (label : A → ℕ → Bool) (h : List Bool) : 0 ≤ prefixWeight p label h :=
  Finset.sum_nonneg fun a _ => hp a

omit [DecidableEq A] in
/-- The two children partition the represented parent event exactly. -/
theorem prefixWeight_children (p : A → ℝ) (label : A → ℕ → Bool) (h : List Bool) :
    prefixWeight p label (h ++ [false]) + prefixWeight p label (h ++ [true]) =
      prefixWeight p label h := by
  classical
  simp only [prefixWeight, prefixSet, Finset.sum_filter, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro a _
  simp only [prefixMatches_child]
  by_cases hm : prefixMatches label h a
  · cases label a h.length <;> simp [hm]
  · simp [hm]

/-- A finite atomic law induces a coherent record law, rather than requiring
coherence as a hypothesis about a separately supplied prefix object. -/
noncomputable def finiteRecordLaw (p : A → ℝ) (hp : ∀ a, 0 ≤ p a)
    (hs : ∑ a, p a = 1) (label : A → ℕ → Bool) : RecordLaw Bool where
  weight := prefixWeight p label
  nonneg := prefixWeight_nonneg p hp label
  empty := (prefixWeight_empty p label).trans hs
  children h := by
    have hu : (Finset.univ : Finset Bool) = {false, true} := by decide
    rw [hu]
    simpa using prefixWeight_children p label h

/-- This coherent prefix law is read from the concrete pure DiR matrix using
fixed diagonal projections for its represented prefix events. -/
theorem finiteRecordLaw_matrix_bridge (p : A → ℝ) (hp : ∀ a, 0 ≤ p a)
    (hs : ∑ a, p a = 1) (label : A → ℕ → Bool) (h : List Bool) :
    reading (lawState p hp hs) (eventProjection (prefixSet label h)) =
      ((finiteRecordLaw p hp hs label).weight h : ℂ) :=
  lawState_event_reading p hp hs (prefixSet label h)

omit [DecidableEq A] in
theorem zero_prefix_zero_children (p : A → ℝ) (hp : ∀ a, 0 ≤ p a)
    (hs : ∑ a, p a = 1) (label : A → ℕ → Bool) (h : List Bool)
    (hz : prefixWeight p label h = 0) (b : Bool) :
    prefixWeight p label (h ++ [b]) = 0 :=
  (finiteRecordLaw p hp hs label).zero_child hz b

omit [DecidableEq A] in
/-- Exact child factorization includes a zero parent; no conditional state
is formed on an impossible history. -/
theorem prefix_child_factorization (p : A → ℝ) (hp : ∀ a, 0 ≤ p a)
    (hs : ∑ a, p a = 1) (label : A → ℕ → Bool) (h : List Bool) (b : Bool) :
    prefixWeight p label (h ++ [b]) = prefixWeight p label h *
      (prefixWeight p label (h ++ [b]) / prefixWeight p label h) :=
  (finiteRecordLaw p hp hs label).child_factorization h b

/-- Product of the successive explicit conditional weights along a word. -/
noncomputable def branchProduct (p : A → ℝ) (label : A → ℕ → Bool)
    (h : List Bool) : ℝ :=
  h.reverseRecOn 1 (fun past b value =>
    value * (prefixWeight p label (past ++ [b]) / prefixWeight p label past))

omit [DecidableEq A] in
theorem branchProduct_eq_prefixWeight (p : A → ℝ) (hp : ∀ a, 0 ≤ p a)
    (hs : ∑ a, p a = 1) (label : A → ℕ → Bool) (h : List Bool) :
    branchProduct p label h = prefixWeight p label h := by
  induction h using List.reverseRecOn with
  | nil => simpa [branchProduct, prefixWeight_empty] using hs.symm
  | append_singleton h b ih =>
    unfold branchProduct
    rw [List.reverseRecOn_concat]
    change branchProduct p label h *
      (prefixWeight p label (h ++ [b]) / prefixWeight p label h) = _
    rw [ih]
    exact (prefix_child_factorization p hp hs label h b).symm

omit [Fintype A] [DecidableEq A] in
theorem prefixMatches_ofFn (label : A → ℕ → Bool) (a : A) (n : ℕ)
    (w : Fin n → Bool) :
    prefixMatches label (List.ofFn w) a ↔ ∀ i : Fin n, label a i = w i := by
  induction n with
  | zero => simp [prefixMatches]
  | succ n ih =>
    rw [List.ofFn_succ', List.concat_eq_append, prefixMatches_child]
    simp only [List.length_ofFn]
    rw [ih]
    constructor
    · rintro ⟨hprev, hlast⟩ i
      refine Fin.lastCases ?_ ?_ i
      · exact hlast
      · intro j
        exact hprev j
    · intro hall
      exact ⟨fun i => hall i.castSucc, hall (Fin.last n)⟩

end ConcreteBinaryPrefixes

section CompleteBinaryLaws

/-- A finite binary word padded deterministically by zeros after its horizon. -/
def wordLabel {n : ℕ} (w : Fin n → Bool) (j : ℕ) : Bool :=
  if hj : j < n then w ⟨j, hj⟩ else false

theorem terminal_prefixSet (n : ℕ) (w : Fin n → Bool) :
    prefixSet wordLabel (List.ofFn w) = {w} := by
  classical
  ext v
  simp only [prefixSet, Finset.mem_filter, Finset.mem_univ, true_and,
    prefixMatches_ofFn, Finset.mem_singleton]
  constructor
  · intro h
    funext i
    simpa [wordLabel, i.isLt] using h i
  · intro h
    subst v
    intro i
    simp [wordLabel, i.isLt]

/-- At the complete finite horizon the atom law is recovered exactly,
including terminal strings of probability zero. -/
theorem terminal_prefixWeight (n : ℕ) (p : (Fin n → Bool) → ℝ)
    (w : Fin n → Bool) : prefixWeight p wordLabel (List.ofFn w) = p w := by
  simp [prefixWeight, terminal_prefixSet]

theorem complete_branchProduct (n : ℕ) (p : (Fin n → Bool) → ℝ)
    (hp : ∀ w, 0 ≤ p w) (hs : ∑ w, p w = 1) (w : Fin n → Bool) :
    branchProduct p wordLabel (List.ofFn w) = p w := by
  rw [branchProduct_eq_prefixWeight p hp hs, terminal_prefixWeight]

/-- The entire finite binary-law simplex has concrete pure DiR matrix
representatives with the same total stage cost and fixed record tests.
No native sequence or selection rule is inferred in this formal theorem. -/
theorem complete_binary_law_matrix_realization (n : ℕ) (p : (Fin n → Bool) → ℝ)
    (hp : ∀ w, 0 ≤ p w) (hs : ∑ w, p w = 1) :
    ∃ ρ : State (Fin n → Bool), ρ.IsPure ∧
      stageCost ρ = Real.log (dim (Fin n → Bool)) ∧
      ∀ w, reading ρ (eventProjection (prefixSet wordLabel (List.ofFn w))) = (p w : ℂ) := by
  refine ⟨lawState p hp hs, lawState_isPure p hp hs, lawState_cost p hp hs, ?_⟩
  intro w
  rw [terminal_prefixSet, lawState_singleton_reading]

end CompleteBinaryLaws

section PrescribedOldRows

variable {H Z : Type*} [Fintype H] [Fintype Z] [DecidableEq H] [DecidableEq Z]

omit [Fintype H] [DecidableEq H] [DecidableEq Z] in
/-- A zero old-record row contains no hidden positive future strings. -/
theorem zero_row_zero_atom (p : H → ℝ) (ν : H → Z → ℝ)
    (hν : ∀ h z, 0 ≤ ν h z) (hrows : ∀ h, ∑ z, ν h z = p h)
    (h : H) (hz : p h = 0) (z : Z) : ν h z = 0 := by
  have hu : ν h z ≤ ∑ w, ν h w :=
    Finset.single_le_sum (fun w _ => hν h w) (Finset.mem_univ z)
  rw [hrows, hz] at hu
  exact le_antisymm hu (hν h z)

omit [Fintype H] [DecidableEq H] [DecidableEq Z] in
theorem prescribed_row_factorization (p : H → ℝ) (ν : H → Z → ℝ)
    (hν : ∀ h z, 0 ≤ ν h z) (hrows : ∀ h, ∑ z, ν h z = p h)
    (h : H) (z : Z) : ν h z = p h * (ν h z / p h) := by
  by_cases hz : p h = 0
  · rw [zero_row_zero_atom p ν hν hrows h hz z, hz]
    simp
  · field_simp

omit [Fintype H] [DecidableEq H] [DecidableEq Z] in
theorem positive_row_conditional_sum (p : H → ℝ) (ν : H → Z → ℝ)
    (hrows : ∀ h, ∑ z, ν h z = p h) (h : H) (hh : 0 < p h) :
    (∑ z, ν h z / p h) = 1 := by
  rw [← Finset.sum_div, hrows, div_self (ne_of_gt hh)]

/-- Exact finite joint-law realization with a prescribed old-record marginal.
The old row probabilities and all future-string probabilities are read from
actual fixed diagonal projectors in one pure finite matrix state. -/
theorem prescribed_rows_matrix_realization (p : H → ℝ) (ν : H → Z → ℝ)
    (hν : ∀ h z, 0 ≤ ν h z) (hrows : ∀ h, ∑ z, ν h z = p h)
    (hp : ∑ h, p h = 1) :
    ∃ ρ : State (H × Z), ρ.IsPure ∧
      (∀ h z, reading ρ (eventProjection {(h, z)}) = (ν h z : ℂ)) ∧
      ∀ h, reading ρ (eventProjection (Finset.univ.filter fun hz => hz.1 = h)) =
        (p h : ℂ) := by
  let q : H × Z → ℝ := fun hz => ν hz.1 hz.2
  have hq : ∀ hz, 0 ≤ q hz := fun hz => hν hz.1 hz.2
  have htotal : ∑ hz, q hz = 1 := by
    simp only [q, Fintype.sum_prod_type, hrows, hp]
  refine ⟨lawState q hq htotal, lawState_isPure q hq htotal, ?_, ?_⟩
  · intro h z
    exact lawState_singleton_reading q hq htotal (h,z)
  · intro h
    rw [lawState_event_reading]
    congr 1
    simp [q, Finset.sum_filter, Fintype.sum_prod_type, hrows]

end PrescribedOldRows

section BinaryRangeAndDisturbance

def binaryWeights (q : ℝ) (b : Bool) : ℝ := if b then q else 1 - q

theorem binaryWeights_nonneg {q : ℝ} (hq : 0 ≤ q ∧ q ≤ 1) (b : Bool) :
    0 ≤ binaryWeights q b := by
  cases b <;> simp [binaryWeights] <;> linarith [hq.1, hq.2]

theorem binaryWeights_sum (q : ℝ) : ∑ b, binaryWeights q b = 1 := by
  have hu : (Finset.univ : Finset Bool) = {false, true} := by decide
  simp [hu, binaryWeights]

/-- Every probability in `[0,1]` is an actual reading of the same binary
projector in a pure state of the same total cost. -/
theorem full_binary_probability_range {q : ℝ} (hq : 0 ≤ q ∧ q ≤ 1) :
    ∃ ρ : State Bool, ρ.IsPure ∧ stageCost ρ = Real.log (dim Bool) ∧
      reading ρ (eventProjection {true}) = (q : ℂ) := by
  refine ⟨lawState (binaryWeights q) (binaryWeights_nonneg hq) (binaryWeights_sum q),
    lawState_isPure _ _ _, lawState_cost _ _ _, ?_⟩
  rw [lawState_singleton_reading]
  rfl

/-- Exact binary unread-record disturbance, applied in the manuscript after
identifying the core test's actual probability `q`. -/
theorem binary_unread_record_overlap {q : ℝ} (hq : 0 ≤ q ∧ q ≤ 1) :
    let ρ := lawState (binaryWeights q) (binaryWeights_nonneg hq) (binaryWeights_sum q)
    (ρ.M * dephase ρ.M).trace = ((q ^ 2 + (1 - q) ^ 2 : ℝ) : ℂ) := by
  dsimp only
  rw [unread_record_overlap]
  have hu : (Finset.univ : Finset Bool) = {false, true} := by decide
  simp [hu, binaryWeights, add_comm]

/-- The full binary range remains attainable in concrete pure states while
every specified old-record row probability is held fixed. The endpoint
simplex alone does not choose which future probability occurs. -/
theorem fixed_old_rows_full_future_range {H : Type*} [Fintype H] [DecidableEq H]
    [Nonempty H] (p : H → ℝ) (hp : ∀ h, 0 ≤ p h) (hs : ∑ h, p h = 1)
    (r : ℝ) (hr : 0 ≤ r ∧ r ≤ 1) :
    ∃ ρ : State (H × Bool), ρ.IsPure ∧ stageCost ρ = Real.log (dim (H × Bool)) ∧
      (∀ h, reading ρ (eventProjection (Finset.univ.filter fun hz => hz.1 = h)) =
        (p h : ℂ)) ∧
      reading ρ (eventProjection (Finset.univ.filter fun hz => hz.2 = true)) = (r : ℂ) := by
  let q : H × Bool → ℝ := fun hz => p hz.1 * binaryWeights r hz.2
  have hq : ∀ hz, 0 ≤ q hz := fun hz => mul_nonneg (hp hz.1) (binaryWeights_nonneg hr hz.2)
  have htotal : ∑ hz, q hz = 1 := by
    simp only [q, Fintype.sum_prod_type, ← Finset.mul_sum, binaryWeights_sum, mul_one, hs]
  refine ⟨lawState q hq htotal, lawState_isPure q hq htotal,
    lawState_cost q hq htotal, ?_, ?_⟩
  · intro h
    rw [lawState_event_reading]
    congr 1
    simp [q, Finset.sum_filter, Fintype.sum_prod_type, binaryWeights]
    ring
  · rw [lawState_event_reading]
    congr 1
    have hu : (Finset.univ : Finset Bool) = {false, true} := by decide
    simp [q, Finset.sum_filter, Fintype.sum_prod_type, hu, binaryWeights,
      ← Finset.sum_mul, hs]

end BinaryRangeAndDisturbance

section GeneralPureRecordDisturbance

variable {A B : Type*} [Fintype A] [DecidableEq A] [Fintype B]

omit [Fintype B] in
/-- Rank-one compression turns every matrix insertion into its actual DiR
reading. This is proved from the vector-state representation of pure states. -/
theorem pure_compression (ρ : State A) (hρ : ρ.IsPure) (E : Mat A) :
    ρ.M * E * ρ.M = reading ρ E • ρ.M := by
  obtain ⟨v, hv, rfl⟩ := hρ.exists_vec
  rw [vecState_M, Matrix.vecMulVec_mul, Matrix.vecMulVec_mul_vecMulVec,
    reading_vecState, Matrix.dotProduct_mulVec]
  rw [Matrix.vecMulVec_smul]

omit [Fintype B] in
theorem pure_branch_overlap (ρ : State A) (hρ : ρ.IsPure) (E : Mat A) :
    (ρ.M * (E * ρ.M * E)).trace = reading ρ E ^ 2 := by
  calc
    (ρ.M * (E * ρ.M * E)).trace = ((ρ.M * E * ρ.M) * E).trace := by
      congr 1
      noncomm_ring
    _ = ((reading ρ E • ρ.M) * E).trace := by rw [pure_compression ρ hρ E]
    _ = reading ρ E ^ 2 := by
      simp [Matrix.trace_smul, reading, pow_two]

/-- Actual finite projective-record unread source state. Positivity and
normalization are proved from the supplied projections and their resolution
of the identity, not postulated for a scalar list of branch weights. -/
noncomputable def projectiveUnread (ρ : State A) (E : B → Mat A)
    (hE : ∀ b, IsProj (E b)) (hs : ∑ b, E b = 1) : State A where
  M := ∑ b, E b * ρ.M * E b
  posSemidef := by
    apply Matrix.posSemidef_sum
    intro b _
    simpa only [(hE b).1.eq] using ρ.posSemidef.mul_mul_conjTranspose_same (E b)
  trace_one := by
    rw [Matrix.trace_sum]
    have hbranch : ∀ b, (E b * ρ.M * E b).trace = (ρ.M * E b).trace := by
      intro b
      rw [Matrix.trace_mul_cycle, (hE b).2, Matrix.trace_mul_comm]
    simp only [hbranch]
    rw [← Matrix.trace_sum, ← Matrix.mul_sum, hs, Matrix.mul_one, ρ.trace_one]

/-- For any pure input and complete projective record, the probability of
passing the original pure-state test after the unread record is exactly the
sum of squared actual record probabilities. -/
theorem projectiveUnread_pure_overlap (ρ : State A) (hρ : ρ.IsPure)
    (E : B → Mat A) (hE : ∀ b, IsProj (E b)) (hs : ∑ b, E b = 1) :
    reading (projectiveUnread ρ E hE hs) ρ.M = ∑ b, reading ρ (E b) ^ 2 := by
  rw [reading, Matrix.trace_mul_comm]
  change (ρ.M * ∑ b, E b * ρ.M * E b).trace = _
  rw [Matrix.mul_sum, Matrix.trace_sum]
  exact Finset.sum_congr rfl fun b _ => pure_branch_overlap ρ hρ (E b)

/-- Uniform nonzero branch weights reduce the general matrix overlap to
their common weight. Zero-probability failure branches may be included. -/
theorem projectiveUnread_uniform_support_overlap (ρ : State A) (hρ : ρ.IsPure)
    (E : B → Mat A) (hE : ∀ b, IsProj (E b)) (hs : ∑ b, E b = 1)
    (c : ℂ) (hc : ∀ b, reading ρ (E b) = 0 ∨ reading ρ (E b) = c) :
    reading (projectiveUnread ρ E hE hs) ρ.M = c := by
  rw [projectiveUnread_pure_overlap ρ hρ E hE hs]
  calc
    (∑ b, reading ρ (E b) ^ 2) = ∑ b, c * reading ρ (E b) := by
      apply Finset.sum_congr rfl
      intro b _
      rcases hc b with hz | he
      · simp [hz]
      · rw [he]
        ring
    _ = c := by
      rw [← Finset.mul_sum]
      have htotal : ∑ b, reading ρ (E b) = 1 := by
        simp only [reading]
        rw [← Matrix.trace_sum, ← Matrix.mul_sum, hs, Matrix.mul_one, ρ.trace_one]
      rw [htotal, mul_one]

omit [Fintype B] in
/-- The binary core-record overlap identity applies to an arbitrary pure
matrix state, not just the canonical square-root representative. -/
theorem pure_binary_record_overlap (ρ : State A) (hρ : ρ.IsPure) (E : Mat A)
    (q : ℝ) (hq : reading ρ E = (q : ℂ)) :
    (ρ.M * (E * ρ.M * E + (1 - E) * ρ.M * (1 - E))).trace =
      ((q ^ 2 + (1 - q) ^ 2 : ℝ) : ℂ) := by
  rw [Matrix.mul_add, Matrix.trace_add, pure_branch_overlap ρ hρ E,
    pure_branch_overlap ρ hρ (1 - E)]
  have hcomp : reading ρ (1 - E) = 1 - reading ρ E := by
    simp [reading, Matrix.mul_sub, Matrix.trace_sub, ρ.trace_one]
  rw [hcomp, hq]
  push_cast
  rfl

omit [Fintype B] in
/-- Unnormalized joint branch probability: record `E` first, then the
original pure-state projection. This includes `q=0` without division. -/
theorem retained_record_then_pure_yes (ρ : State A) (hρ : ρ.IsPure) (E : Mat A)
    (q : ℝ) (hq : reading ρ E = (q : ℂ)) :
    (ρ.M * (E * ρ.M * E)).trace = ((q ^ 2 : ℝ) : ℂ) := by
  rw [pure_branch_overlap ρ hρ E, hq]
  norm_cast

omit [Fintype B] in
/-- The complementary second result has joint weight `q(1-q)`. The first
record projection is retained, and no normalized zero branch is invoked. -/
theorem retained_record_then_pure_no (ρ : State A) (hρ : ρ.IsPure) (E : Mat A)
    (hE : IsProj E) (q : ℝ) (hq : reading ρ E = (q : ℂ)) :
    ((1 - ρ.M) * (E * ρ.M * E)).trace = ((q * (1 - q) : ℝ) : ℂ) := by
  rw [Matrix.sub_mul, Matrix.one_mul, Matrix.trace_sub, pure_branch_overlap ρ hρ E]
  have hbranch : (E * ρ.M * E).trace = reading ρ E := by
    rw [Matrix.trace_mul_cycle, hE.2, Matrix.trace_mul_comm]
    rfl
  rw [hbranch, hq]
  push_cast
  ring

end GeneralPureRecordDisturbance

end DistinctionsDynamics.OperationalIdentification
