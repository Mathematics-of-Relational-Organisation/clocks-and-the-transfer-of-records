import Applications.Routes.Receiving

/-! Sharp limits for the one binary event. The statements refer to
endpoint expectation values, with no register or intermediate measurement. -/
namespace CommonDynamics
open CfD.Network CfD.Network.Route CfD.History
open DistinctionsDynamics.NativeContacts DistinctionsDynamics.ReceivingTests
noncomputable section

def reversed (t : Triple) : Triple := (2 - t.1, 2 - t.2.1, 2 - t.2.2)

def traceSix (t : Triple) :=
  (flag t 0, flag t 1, flag t 2, flag t 3, flag t 4, flag t 5)

set_option maxHeartbeats 10000000 in
theorem identifies (s t : Triple) :
    traceSix s = traceSix t ↔ s = t ∨ s = reversed t := by
  obtain ⟨u,v,w⟩ := s
  obtain ⟨a,b,c⟩ := t
  revert u v w a b c
  decide

theorem commute_reversal (t : Triple) : turn (reversed t) = reversed (turn t) := by
  obtain ⟨a,b,c⟩ := t
  revert a b c
  decide

theorem preserved (t : Triple) (n : ℕ) : flag (reversed t) n = flag t n := by
  have h : turn^[n] (reversed t) = reversed (turn^[n] t) := by
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply', ih, commute_reversal,
        Function.iterate_succ_apply']
  have a : ∀ u : K, 2-u = 1 ↔ u = 1 := by decide
  unfold flag formAt
  rw [h]
  simp only [reversed, a]

theorem profile_exact (r : Bias) (x y : X) :
    (∀ s t, List.length s = List.length t → report r x s = report r y t) ↔
      triple x = triple y ∨ triple x = reversed (triple y) := by
  constructor
  · intro e
    have each (n : ℕ) : flag (triple x) n = flag (triple y) n := by
      have p := e (List.replicate n false) (List.replicate n false) rfl
      rw [reading_at, reading_at, comparison, List.length_replicate] at p
      exact p
    apply (identifies _ _).mp
    simp only [traceSix, each]
  · intro h s t len
    rw [reading_at, reading_at, comparison, len]
    rcases h with a|a
    · rw [a]
    rw [a, preserved]

theorem phase (t : Triple) (n : ℕ) : flag t n = flag t (n % 8) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases h : n < 8
    · rw [Nat.mod_eq_of_lt h]
    obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt h)
    rw [Nat.add_comm, Nat.add_mod_right]
    have eq : flag t (m+8) = flag t m := by
      simp only [flag, formAt, Function.iterate_add_apply, eight]
      rfl
    exact eq.trans (ih m (by omega))

def lift (t : Triple) : X := (t.1,t.2.1,t.2.2,0,0)

/-- Three return and three nonreturn examples. For each side their positive
times partition a period. Any pair of times misses a member of each side. -/
def returns : List Triple := [(2,1,2), (2,0,2), (1,2,1)]
def others : List Triple := [(2,1,1), (2,0,0), (1,2,2)]

def misses (i j : ℕ) (t : Triple) := !flag t i && !flag t j

theorem two_miss (i j : ℕ) :
    (∃ s ∈ returns, misses i j s = true) ∧ (∃ t ∈ others, misses i j t = true) := by
  have test : ∀ a b : Fin 8,
      (∃ s ∈ returns, misses a b s = true) ∧ (∃ t ∈ others, misses a b t = true) := by
    decide
  have reduce (t : Triple) : misses i j t = misses (i % 8) (j % 8) t := by
    unfold misses
    rw [phase t i, phase t j]
  simp only [reduce]
  exact test ⟨i % 8, by omega⟩ ⟨j % 8, by omega⟩

theorem genuine (t : Triple) (h : t ∈ returns ∨ t ∈ others) :
    inc (lift t) ≠ 0 ∧ ∃ p, Prior (priorMap A B) inc (lift t) p := by
  have live : inc (lift t) ≠ 0 := by
    simp only [returns, others, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with (rfl|rfl|rfl)|(rfl|rfl|rfl) <;> decide
  refine ⟨live, ?_⟩
  by_cases a : inc (priorMap A B false (lift t)) = 0
  · have b : inc (priorMap A B false (priorMap A B false (lift t))) ≠ 0 := by
      simp only [returns, others, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with (rfl|rfl|rfl)|(rfl|rfl|rfl) <;> revert a <;> decide
    exact ⟨_, Prior.skip false _ a (Prior.hit false _ b)⟩
  exact ⟨_, Prior.hit false _ a⟩

theorem zero_report (r : Bias) (s t : List Bool) (u : Triple)
    (h : misses s.length t.length u = true) :
    report r (lift u) s = 0 ∧ report r (lift u) t = 0 := by
  simp [misses, flag] at h
  rw [reading_at, reading_at, show triple (lift u) = u from rfl]
  simp [level, h.1, h.2]

/-- Even an adaptive second query has an all-zero path compatible with
opposite histories. Existential past evidence is supplied on both sides. -/
theorem two_insufficient (r : Bias) (s t : List Bool) :
    ∃ x y p q, inc x ≠ 0 ∧ inc y ≠ 0 ∧ Prior (priorMap A B) inc x p ∧
      Prior (priorMap A B) inc y q ∧ p + inc x = 0 ∧ q + inc y ≠ 0 ∧
      (report r x s = 0 ∧ report r x t = 0) ∧ (report r y s = 0 ∧ report r y t = 0) := by
  obtain ⟨⟨a,ha,ea⟩,⟨b,hb,eb⟩⟩ := two_miss s.length t.length
  obtain ⟨la,p,pa⟩ := genuine _ (Or.inl ha)
  obtain ⟨lb,q,pb⟩ := genuine _ (Or.inr hb)
  refine ⟨lift a,lift b,p,q,la,lb,pa,pb,(past_answer _ _ la pa).mp ?_,
    mt (past_answer _ _ lb pb).mpr ?_, zero_report r s t _ ea,zero_report r s t _ eb⟩
  · simp only [returns, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl|rfl|rfl <;> decide
  · simp only [others, List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl|rfl|rfl <;> decide

end
end CommonDynamics
