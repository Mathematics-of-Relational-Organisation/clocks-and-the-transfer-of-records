import Mathlib.Tactic

/-! # What finite timing records determine

The first section formalizes the synchronization freedom of one idealized
echo: emission and return are read by the same clock, and a remote turnaround
event is assigned a coordinate between them. No transport or clock-rate law
is inferred from that assignment. A nonzero turnaround delay would have to be
represented separately.

The second section is a finite record-level witness. Its declared transition
relation permits a counter to advance at every step while reception can occur
at different steps. It proves a conditional combinatorial obstruction, not a
native-matrix implementation, a physical clock model, or a radiation law.
In particular, counter advance is not represented by insertion of idle acts.

No new axiom or selected actual process is introduced.
-/

namespace DistinctionsDynamics.SignalTiming

section Echo

/-- Two recorded readings of the same clock. -/
structure EchoRecord where
  emission : ℝ
  reception : ℝ

def EchoRecord.elapsed (e : EchoRecord) : ℝ := e.reception - e.emission

/-- A remote coordinate, including a freely chosen clock-origin offset. -/
def EchoRecord.outward (e : EchoRecord) (remote offset : ℝ) : ℝ :=
  remote + offset - e.emission

def EchoRecord.inward (e : EchoRecord) (remote offset : ℝ) : ℝ :=
  e.reception - (remote + offset)

/-- Every origin choice preserves the elapsed round-trip record. -/
theorem echo_sum_invariant (e : EchoRecord) (remote offset : ℝ) :
    e.outward remote offset + e.inward remote offset = e.elapsed := by
  unfold EchoRecord.outward EchoRecord.inward EchoRecord.elapsed
  ring

/-- Exactly the open interval between the local records gives positive legs. -/
theorem positive_allocations_iff (e : EchoRecord) (remote offset : ℝ) :
    0 < e.outward remote offset ∧ 0 < e.inward remote offset ↔
      e.emission - remote < offset ∧ offset < e.reception - remote := by
  unfold EchoRecord.outward EchoRecord.inward
  constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith

/-- Every positive split of a positive elapsed record is realized by an
origin assignment. This is coordinate allocation, not a change of dynamics. -/
theorem every_strict_allocation (e : EchoRecord) (remote outward : ℝ)
    (h₀ : 0 < outward) (h₁ : outward < e.elapsed) :
    ∃ offset,
      e.outward remote offset = outward ∧
      e.inward remote offset = e.elapsed - outward ∧
      0 < e.outward remote offset ∧ 0 < e.inward remote offset := by
  refine ⟨e.emission + outward - remote, ?_, ?_, ?_, ?_⟩
  · unfold EchoRecord.outward
    ring
  · unfold EchoRecord.inward EchoRecord.elapsed
    ring
  · unfold EchoRecord.outward
    linarith
  · unfold EchoRecord.inward EchoRecord.elapsed at *
    linarith

/-- Equal allocation has a unique remote event coordinate. The equality is
an additional condition on allocation, not a result of the echo record alone. -/
theorem symmetric_allocation_iff (e : EchoRecord) (remote offset : ℝ) :
    e.outward remote offset = e.inward remote offset ↔
      remote + offset = (e.emission + e.reception) / 2 := by
  unfold EchoRecord.outward EchoRecord.inward
  constructor <;> intro h <;> linarith

/-- A positive elapsed record cannot supply one outward allocation that
agrees with every origin choice respecting the recorded event order. -/
theorem no_origin_independent_outward (e : EchoRecord) (remote : ℝ)
    (h : 0 < e.elapsed) :
    ¬ ∃ duration : ℝ, ∀ offset,
      0 < e.outward remote offset → 0 < e.inward remote offset →
      duration = e.outward remote offset := by
  rintro ⟨duration, hd⟩
  obtain ⟨a, ha, _, ha₀, ha₁⟩ :=
    every_strict_allocation e remote (e.elapsed / 3) (by linarith) (by linarith)
  obtain ⟨b, hb, _, hb₀, hb₁⟩ :=
    every_strict_allocation e remote (2 * e.elapsed / 3) (by linarith) (by linarith)
  have hda := hd a ha₀ ha₁
  have hdb := hd b hb₀ hb₁
  rw [ha] at hda
  rw [hb] at hdb
  linarith

end Echo

section FiniteRecords

/-- A bounded clock label and a retained reception bit. -/
structure TickingRecord (N : ℕ) where
  counter : Fin (N + 1)
  received : Bool
  deriving DecidableEq

/-- Conditional record-level transition relation: every transition advances
the finite counter, and reception, once recorded, is retained. -/
def tickingStep {N : ℕ} (x y : TickingRecord N) : Prop :=
  y.counter.val = x.counter.val + 1 ∧ (x.received = true → y.received = true)

/-- The candidate trace with its first reception at label `d`. -/
def arrivalTrace (N d : ℕ) (j : Fin (N + 1)) : TickingRecord N :=
  ⟨j, decide (d ≤ j.val)⟩

theorem arrivalTrace_counter (N d : ℕ) (j : Fin (N + 1)) :
    (arrivalTrace N d j).counter = j := rfl

theorem arrivalTrace_reception_iff (N d : ℕ) (j : Fin (N + 1)) :
    (arrivalTrace N d j).received = true ↔ d ≤ j.val := by
  simp [arrivalTrace]

/-- All candidates obey the same relation with a counter advance on every
step. Legality does not select a candidate's reception index. -/
theorem arrivalTrace_legal (N d : ℕ) (j k : Fin (N + 1))
    (h : k.val = j.val + 1) :
    tickingStep (arrivalTrace N d j) (arrivalTrace N d k) := by
  refine ⟨h, ?_⟩
  intro hj
  rw [arrivalTrace_reception_iff] at hj ⊢
  omega

theorem arrivalTrace_initial (N d : ℕ) (h : 0 < d) :
    arrivalTrace N d ⟨0, by omega⟩ = ⟨⟨0, by omega⟩, false⟩ := by
  simp [arrivalTrace, Nat.not_le.mpr h]

theorem arrivalTrace_terminal (N d : ℕ) (h : d ≤ N) :
    arrivalTrace N d ⟨N, by omega⟩ = ⟨⟨N, by omega⟩, true⟩ := by
  simp [arrivalTrace, h]

/-- Two distinct permitted first-reception labels have the same starting
record, the same final record, and different intervening reception readings.
All labels belong to one finite stage of `N + 1` clock positions. -/
theorem distinct_arrivals_same_endpoints (N d₁ d₂ : ℕ)
    (h₀ : 0 < d₁) (h₁ : d₁ < d₂) (h₂ : d₂ ≤ N) :
    arrivalTrace N d₁ ⟨0, by omega⟩ = arrivalTrace N d₂ ⟨0, by omega⟩ ∧
    arrivalTrace N d₁ ⟨N, by omega⟩ = arrivalTrace N d₂ ⟨N, by omega⟩ ∧
    (arrivalTrace N d₁ ⟨d₁, by omega⟩).received ≠
      (arrivalTrace N d₂ ⟨d₁, by omega⟩).received := by
  refine ⟨?_, ?_, ?_⟩
  · rw [arrivalTrace_initial N d₁ h₀, arrivalTrace_initial N d₂ (by omega)]
  · rw [arrivalTrace_terminal N d₁ (by omega), arrivalTrace_terminal N d₂ h₂]
  · simp [arrivalTrace, Nat.not_le.mpr h₁]

end FiniteRecords

end DistinctionsDynamics.SignalTiming
