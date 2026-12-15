import Applications.NativeContacts

/-!
History and prediction for the encoded inputs of Volume VI, §6.2.
Adapted from the independent CfD application review of 13 December 2026.
The native acts, preparation and single receiving event are exactly the existing ones.
All observations here are exact expectations on specified preparations. No apparatus,
programme selector, access to a history or one-shot discrimination is postulated.
-/
namespace DistinctionsDynamics.ReceivingTests

open CfD.Network CfD.Network.Route CfD.History CfD.Selection
open DistinctionsCore Distinctions.BinaryStage DistinctionsDynamics.NativeContacts
noncomputable section

/-- A trial is a succession of actual native words. -/
def trial {I : Type} (r : Bias) (w : I → List Edge) (x : X) (is : List I) : ℂ :=
  reading (is.foldl (fun ρ i => (w i).foldl (drive r) ρ) (encode r x)) receiver

def execute {I : Type} (w : I → List Edge) (x : X) (is : List I) :=
  is.foldl (fun z i => run z (w i)) x

def level (r : Bias) (a : K) : ℂ := if a = 1 then 1 - (r.val : ℂ) else 0

theorem trial_eq {I : Type} (r : Bias) (w : I → List Edge) (x : X) (is : List I) :
    trial r w x is = level r (execute w x is).1 := by
  induction is generalizing x with
  | nil =>
    unfold trial execute
    rw [List.foldl_nil, List.foldl_nil, DistinctionsDynamics.NativeContacts.read]
    have hz : fixed.1 ≠ 1 := by decide
    by_cases h : x.1 = 1 <;> simp [receiver, event, hz, h, level]
  | cons i is ih =>
    unfold trial execute
    rw [List.foldl_cons, word_action, List.foldl_cons]
    exact ih _

theorem gap (r : Bias) : (1 : ℂ) - r.val ≠ 0 := by
  intro h
  have he : 1 = r.val := by exact_mod_cast (sub_eq_zero.mp h)
  exact r.property.2.ne he.symm

theorem level_eq (r : Bias) (a b : K) :
    level r a = level r b ↔ (a = 1 ↔ b = 1) := by
  by_cases h : a = 1 <;> by_cases k : b = 1 <;> simp [level, h, k, gap r, (gap r).symm]

/- The same binary event suffices for the two short-order tests in Volume VI, §6.2.
   Negating a complete preparation gives a second admissible trial. -/
def opposite (x : X) : X := (-x.1, -x.2.1, -x.2.2.1, -x.2.2.2.1, -x.2.2.2.2)

theorem neg_hit (x : X) (i : Edge) : hit (opposite x) i = opposite (hit x i) := by
  have eq : ∀ a b : K, -(-a-b) = -(-a)-(-b) := by decide
  obtain ⟨u,v,w,c,d⟩ := x
  cases i <;> simp only [hit, opposite, eq]

theorem neg_run (x : X) (w : List Edge) : run (opposite x) w = opposite (run x w) := by
  induction w generalizing x with
  | nil => rfl
  | cons i w ih =>
    change run (hit (opposite x) i) w = opposite (run (hit x i) w)
    rw [neg_hit, ih]

theorem neg_act (x : X) (is : List Index) : act (opposite x) is = opposite (act x is) := by
  induction is generalizing x with
  | nil => rfl
  | cons i is ih =>
    rw [act_cons, act_cons]
    unfold go
    rw [neg_run, ih]

theorem neg_extra (k : Extra) (x : X) : extra k (opposite x) = -extra k x := by
  fin_cases k <;> rfl

theorem measure (r : Bias) (x : X) (is : List Index) :
    trial r circuit x is = level r (act x is).1 := trial_eq r circuit x is

theorem labels_eq (r : Bias) (x y : X) (is : List Index) :
    (act x is).1 = (act y is).1 ↔
     trial r circuit x is = trial r circuit y is ∧
     trial r circuit (opposite x) is = trial r circuit (opposite y) is := by
  have h : ∀ a b : K, a = b ↔ (a = 1 ↔ b = 1) ∧ (-a = 1 ↔ -b = 1) := by decide
  simp only [measure, neg_act, level_eq]
  exact h _ _

theorem neg_live {x : X} (p : inc x ≠ 0) : inc (opposite x) ≠ 0 := by
  change -x.1 - -x.2.1 ≠ 0
  exact sub_ne_zero.mpr (fun h => sub_ne_zero.mp p (neg_injective h))

def varies (r : Bias) (M : Index → Prop) : Prop :=
  ∃ is : List Index, (∀ i ∈ is, M i) ∧ ∃ x y : X,
    inc x ≠ 0 ∧ x.1 = y.1 ∧ x.2.1 = y.2.1 ∧ trial r circuit x is ≠ trial r circuit y is

def enough (r : Bias) (M : Index → Prop) (k : Extra) : Prop :=
  ∀ is : List Index, (∀ i ∈ is, M i) → ∀ x y : X,
    inc x ≠ 0 → x.1 = y.1 → x.2.1 = y.2.1 → extra k x = extra k y →
      trial r circuit x is = trial r circuit y is

theorem variation_iff (r : Bias) (M : Index → Prop) : varies r M ↔ Varies M := by
  constructor
  · rintro ⟨is, h, x, y, p, u, v, ne⟩
    exact ⟨is, h, x, y, p, u, v, fun e => ne ((labels_eq r x y is).mp e).1⟩
  · rintro ⟨is, h, x, y, p, u, v, ne⟩
    by_cases eq : trial r circuit x is = trial r circuit y is
    · exact ⟨is, h, opposite x, opposite y, neg_live p, congrArg Neg.neg u, congrArg Neg.neg v,
        fun e => ne ((labels_eq r x y is).mpr ⟨eq, e⟩)⟩
    · exact ⟨is, h, x, y, p, u, v, eq⟩

theorem sufficiency_iff (r : Bias) (M : Index → Prop) (k : Extra) :
    enough r M k ↔ Enough M k := by
  constructor
  · intro h is ok x y p u v w
    apply (labels_eq r x y is).mpr
    exact ⟨h is ok x y p u v w, h is ok (opposite x) (opposite y) (neg_live p)
      (congrArg Neg.neg u) (congrArg Neg.neg v) (by rw [neg_extra, neg_extra, w])⟩
  · intro h is ok x y p u v w
    exact ((labels_eq r x y is).mp (h is ok x y p u v w)).1

/-- Order 4 and role b, with indices starting at zero. -/
theorem native_selection (r : Bias) (M : Index → Prop) (k : Extra) :
    varies r M ∧ enough r M k ↔ (∀ i, M i ↔ i = 3) ∧ k = 0 := by
  rw [variation_iff, sufficiency_iff, selected]


/- A mathematical decoder of the density, with no assumption of a measurement. -/
def encodedRecall {I : Type} (r : Bias) (b : I → X → X) : Prop :=
  ∃ a : State X → Prop, ∀ x p, inc x ≠ 0 → Prior b inc x p →
    (a (encode r x) ↔ p + inc x = 0)

theorem encode_recall_iff {I : Type} (r : Bias) (b : I → X → X) :
    encodedRecall r b ↔ Recovers b inc := by
  constructor
  · rintro ⟨a, h⟩
    exact ⟨fun x => a (encode r x), h⟩
  · rintro ⟨a, h⟩
    refine ⟨fun ρ => ∃ y, encode r y = ρ ∧ a y, ?_⟩
    intro x p live past
    rw [← h x p live past]
    exact ⟨fun ⟨y, same, hy⟩ => (faithful r same) ▸ hy, fun hx => ⟨x, rfl, hx⟩⟩

theorem encoded_certificate {I : Type} (r : Bias) {b : I → X → X}
    (perm : ∀ i, Function.Bijective (b i)) :
    encodedRecall r b ↔ ∃ d, Consistent b inc d :=
  (encode_recall_iff r b).trans (decoder_iff perm)

open CfD.Switching in
theorem encoded_switching {I : Type} (r : Bias) {b : I → X → X} (a : I)
    (perm : ∀ i, Function.Bijective (b i)) (hb : ∀ i, Additive (b i)) {n : ℕ}
    (stop : Stops (b a) inc n) :
    encodedRecall r b ↔ Test b a inc n := by
  have h : Additive inc := by
    intro x y
    change x.1 + y.1 - (x.2.1 + y.2.1) = x.1 - x.2.1 + (y.1 - y.2.1)
    abel
  exact (encode_recall_iff r b).trans (switching_iff a perm hb h stop)

/-- The backward maps of the six words are implemented by reversed native words. -/
theorem reverse_native (r : Bias) (m : Route) (x : X) :
    (word m).reverse.foldl (drive r) (encode r x) = encode r (back m x) :=
  word_action r x _

/-- Pasts compatible with the indicated full encoded present. -/
def determined (r : Bias) (m n : Route) (ρ : State X) : Prop :=
  ∀ x y, encode r x = ρ → encode r y = ρ → ∀ p q,
    Prior (priorMap m n) inc x p → Prior (priorMap m n) inc y q →
    (p + inc x = 0 ↔ q + inc y = 0)

theorem determined_iff (r : Bias) (m n : Route) (x : X) :
    determined r m n (encode r x) ↔ certain m n x := by
  constructor
  · exact fun h => h x x rfl rfl
  · intro h y z e f
    have yx := faithful r e
    have zx := faithful r f
    subst y
    subst z
    exact h

def agree (r : Bias) (m n : Route) : Prop :=
  trial r word origin [m] = trial r word origin [n]

/-- At this particular present the same single event distinguishes both
    unequal pairs. This does not make it injective on all three forms. -/
theorem four_native (r : Bias) :
    (determined r A B (encode r origin) ∧ agree r A B) ∧
    (determined r F G (encode r origin) ∧ ¬agree r F G) ∧
    (¬determined r A C (encode r origin) ∧ agree r A C) ∧
    (¬determined r G D (encode r origin) ∧ ¬agree r G D) := by
  have h (m n : Route) : agree r m n ↔ ((next m origin).1 = 1 ↔ (next n origin).1 = 1) := by
    unfold agree
    rw [trial_eq, trial_eq, level_eq]
    rfl
  obtain ⟨ab, fg, ac, gd⟩ := four_cases
  simp only [determined_iff, h]
  exact ⟨⟨ab.1, by decide⟩, ⟨fg.1, by decide⟩, ⟨ac.1, by decide⟩, ⟨gd.1, by decide⟩⟩

/-- A common reading at every equal horizon. -/
theorem every_AB (r : Bias) (x : X) (s t : List Bool) (e : s.length = t.length) :
    trial r (fun i => word (pair A B i)) x s = trial r (fun i => word (pair A B i)) x t := by
  have same := (all_AB s x).trans ((congrArg (fun n : ℕ => turn^[n] (triple x)) e).trans
    (all_AB t x).symm)
  rw [trial_eq, trial_eq]
  exact congrArg (fun z : K × K × K => level r z.1) same

/-- A common suffix of just one more visit breaks A/C equality. -/
theorem second_visit (r : Bias) :
    let x : X := (0,1,0,1,0)
    trial r word x [A] = trial r word x [C] ∧
    trial r word x [A,A] = 0 ∧ trial r word x [C,A] = 1 - (r.val : ℂ) ∧
    trial r word x [A,A] ≠ trial r word x [C,A] := by
  intro x
  have aa : (execute word x [A,A]).1 = 2 := by decide +revert
  have ca : (execute word x [C,A]).1 = 1 := by decide +revert
  constructor
  · rw [trial_eq, trial_eq]
    exact congrArg (level r) (all_AC x : (next A x).1 = (next C x).1)
  rw [trial_eq, trial_eq, aa, ca]
  simp [level, (by decide : (2:K) ≠ 1), (gap r).symm]

/-- The A/B full configuration admits a decoder, but even the pair (u,v)
    cannot answer on every live trial. -/
theorem AB_local_limit (r : Bias) :
    encodedRecall r (priorMap A B) ∧
    ¬∃ a : K × K → Prop, ∀ x p, inc x ≠ 0 → Prior (priorMap A B) inc x p →
      (a (x.1, x.2.1) ↔ p + inc x = 0) := by
  refine ⟨(encode_recall_iff r _).mpr recoverable.1, ?_⟩
  rintro ⟨a, ok⟩
  have yes := (ok origin 1 (by decide) origin_returns.1).mpr (by decide)
  let z : X := (0,1,2,0,0)
  have past : Prior (priorMap A B) inc z 2 :=
    Prior.hit (back := priorMap A B) (inc := inc) false (0,1,2,0,0) (by decide)
  have no : (2:K) + inc z ≠ 0 := by unfold z; decide
  exact no ((ok z 2 (by unfold z; decide) past).mp yes)

/-- CfD 2.4 for full native states, including inputs outside the encoding.
    No linearity of the density-dependent steps is needed. -/
def step {I : Type} (r : Bias) (w : I → List Edge) (i : I) (ρ : State X) :=
  (w i).foldl (drive r) ρ

def profile {I : Type} (r : Bias) (w : I → List Edge) :=
  CfD.Profiles.response (step r w) (fun ρ => reading ρ receiver)

theorem native_profile_iff {I : Type} (r : Bias) (w : I → List Edge) :
    (∀ i j ρ, profile r w (step r w i ρ) = profile r w (step r w j ρ)) ↔
    ∀ ρ (s t : List I), s.length = t.length → profile r w ρ s = profile r w ρ t :=
  CfD.Profiles.route_iff (step r w) (fun ρ => reading ρ receiver)


/- The *acting* family at delivery. It acts on a and e jointly.
   A binary family and the receiving role's marginal are different interfaces. -/
open CfD.Presentation CfD.Exchange Edge

def approach : List Edge := (circuit 3).take 8

theorem delivery_edge : circuit 3 = approach ++ [ae, ea] := rfl

set_option maxHeartbeats 4000000 in
theorem ready_pair : ∀ u v w c d : K,
    let z := run (u,v,w,c,d) approach
    z.1 = u ∧ z.2.1 = w := by decide

theorem delivery_fixed (x : X) : hit (run x approach) ae = run x approach ↔ x.1 = x.2.2.1 := by
  have local_eq (z : X) : hit z ae = z ↔ z.1 = z.2.1 := by
    have law : ∀ a b : K, -b-a = a ↔ a = b := by decide
    obtain ⟨u,v,w,c,d⟩ := z
    simp [CfD.Network.hit, law]
  obtain ⟨u,v,w,c,d⟩ := x
  obtain ⟨e,a⟩ := ready_pair u v w c d
  rw [local_eq, e, a]

theorem binary_mean (r : Bias) (z : X) (i : Edge) :
    likeness (encode r z) (gate i) = if CfD.Network.hit z i = z then 1 else r.val := by
  by_cases h : CfD.Network.hit z i = z
  · rw [ite_eq_left h, likeness, DistinctionsDynamics.NativeContacts.read]
    simp [gate, fixes, h]
  · rw [ite_eq_right h, mean r z i h]

def ready (r : Bias) (x : X) := approach.foldl (drive r) (encode r x)

/-- At a live slice with an actual preceding change, the mean in the next
    native delivery family is 1 on returns and r otherwise. -/
theorem delivery_mean (r : Bias) (x : X) (p : K) (live : inc x ≠ 0)
    (past : Prior (previous fourth) inc x p) :
    likeness (ready r x) (gate ae) = if p + inc x = 0 then 1 else r.val := by
  have ok : x.1 = x.2.2.1 ↔ p + inc x = 0 := fourth_reliable x p live past
  unfold ready
  rw [word_action, binary_mean, if_congr ((delivery_fixed x).trans ok) rfl rfl]

theorem delivery_stationary (r : Bias) (x : X) (p : K) (live : inc x ≠ 0)
    (past : Prior (previous fourth) inc x p) :
    drive r (ready r x) ae = ready r x ↔ p + inc x = 0 := by
  have ok : x.1 = x.2.2.1 ↔ p + inc x = 0 := fourth_reliable x p live past
  unfold ready
  rw [word_action, contact, (faithful r).eq_iff, delivery_fixed, ok]

end
end DistinctionsDynamics.ReceivingTests
