import Applications.Routes.Selection
import Applications.Routes.History

/-! The test is the original receiver event. Comparisons at different
horizons refer to its expectations on trials from the same preparation. -/
namespace CommonDynamics
open CfD.Network CfD.Network.Route CfD.Network.Edge CfD.History
open DistinctionsCore Distinctions.BinaryStage DistinctionsDynamics.NativeContacts
open DistinctionsDynamics.ReceivingTests
noncomputable section

def readout (r : Bias) (x : X) (s : List Order) := trial r id x s

theorem readout_eq (r : Bias) (x y : X) (s t : List Order) :
    readout r x s = readout r y t ↔ bit (follow s x) = bit (follow t y) := by
  unfold readout
  rw [trial_eq, trial_eq, level_eq]
  change ((follow s x).1 = 1 ↔ (follow t y).1 = 1) ↔ _
  unfold bit
  split <;> split <;> simp_all

def distinctNative (r : Bias) (M : Order → Prop) :=
  ∃ g h x, M g ∧ M h ∧ g.foldl (drive r) (encode r x) ≠ h.foldl (drive r) (encode r x)

def variesNative (r : Bias) (M : Order → Prop) :=
  ∃ s : List Order, (∀ g ∈ s, M g) ∧ ∃ x y : X,
    inc x ≠ 0 ∧ front x = front y ∧ readout r x s ≠ readout r y s

/-- Three fixed probes, three repeated visits per probe, a single event. -/
def probesAgree (r : Bias) (M : Order → Prop) :=
  ∀ g h, M g → M h → ∀ x ∈ [p₀,p₁,p₂],
    readout r x [g] = readout r x [h] ∧
    readout r x [g,g] = readout r x [h,h] ∧
    readout r x [g,g,g] = readout r x [h,h,h]

def alwaysAgree (r : Bias) (M : Order → Prop) :=
  ∀ x s t, (∀ g ∈ s, M g) → (∀ g ∈ t, M g) → List.length s = List.length t →
    readout r x s = readout r x t

theorem probe_uniform {r : Bias} {M : Order → Prop} (p : probesAgree r M) : uniform M := by
  intro g h mg mh
  have same (x : X) (hx : x ∈ [p₀,p₁,p₂]) : sample g x = sample h x := by
    obtain ⟨a,b,c⟩ := p g h mg mh x hx
    rw [readout_eq] at a b c
    change 4 * bit (follow [g] x) + 2 * bit (follow [g,g] x) + bit (follow [g,g,g] x) =
      4 * bit (follow [h] x) + 2 * bit (follow [h,h] x) + bit (follow [h,h,h] x)
    rw [a,b,c]
  unfold signature
  rw [same p₀ (by simp), same p₁ (by simp), same p₂ (by simp)]

theorem follow_AB {M : Order → Prop} (abOnly : exactlyAB M)
    (x : X) (s : List Order) (ms : ∀ g ∈ s, M g) :
    triple (follow s x) = turn^[s.length] (triple x) := by
  induction s generalizing x with
  | nil => rfl
  | cons g s ih =>
    have e : triple (run x g) = turn (triple x) := by
      rcases (abOnly g).mp (ms g List.mem_cons_self) with rfl | rfl
      · exact (coordinates false x).1
      · exact (coordinates true x).1
    change triple (follow s (run x g)) = _
    rw [ih _ (fun k h => ms k (List.mem_cons_of_mem _ h)), e, List.length_cons,
      Function.iterate_succ_apply]

theorem prediction {M : Order → Prop} (r : Bias) (abOnly : exactlyAB M)
    (x y : X) (s t : List Order) (ms : ∀ g ∈ s, M g) (mt : ∀ g ∈ t, M g)
    (len : s.length = t.length) (input : triple x = triple y) :
    readout r x s = readout r y t := by
  have same : triple (follow s x) = triple (follow t y) := by
    rw [follow_AB abOnly _ s ms, follow_AB abOnly _ t mt, len, input]
  rw [readout_eq]
  exact congrArg (fun a : Triple => if a.1 = 1 then 1 else 0) same

theorem to_probes {M : Order → Prop} {r : Bias} (h : alwaysAgree r M) :
    probesAgree r M := by
  intro g k mg mk x _
  exact ⟨h x [g] [k] (by simpa using mg) (by simpa using mk) rfl,
         h x [g,g] [k,k] (by simpa using mg) (by simpa using mk) rfl,
         h x [g,g,g] [k,k,k] (by simpa using mg) (by simpa using mk) rfl⟩

theorem native_criterion (r : Bias) (M : Order → Prop) :
    valid M ∧ distinctNative r M ∧ variesNative r M ∧ probesAgree r M ↔ exactlyAB M := by
  have d : distinctNative r M ↔ different M := by
    simp only [distinctNative, word_action, ne_eq, (faithful r).eq_iff]
    rfl
  have v : variesNative r M ↔ responsive M := by
    simp only [variesNative, responsive, ne_eq, readout_eq]
  rw [d, v]
  constructor
  · rintro ⟨a,b,c,p⟩
    exact necessary a b c (probe_uniform p)
  intro h
  obtain ⟨a,b,c,_⟩ := (selection M).mpr h
  exact ⟨a,b,c,to_probes (fun x s t ms mt e => prediction r h x x s t ms mt e rfl)⟩

theorem all_horizons (r : Bias) (M : Order → Prop) :
    valid M ∧ distinctNative r M ∧ variesNative r M ∧ alwaysAgree r M ↔ exactlyAB M := by
  constructor
  · rintro ⟨a,b,c,p⟩
    exact (native_criterion r M).mp ⟨a,b,c,to_probes p⟩
  intro h
  obtain ⟨a,b,c,_⟩ := (native_criterion r M).mpr h
  exact ⟨a,b,c,fun x s t ms mt e => prediction r h x x s t ms mt e rfl⟩

def report (r : Bias) (x : X) (s : List Bool) :=
  trial r (fun i => word (pair A B i)) x s

def formAt (t : Triple) (n : ℕ) := (turn^[n] t).1
def flag (t : Triple) (n : ℕ) := decide (formAt t n = 1)

theorem reading_at (r : Bias) (x : X) (s : List Bool) :
    report r x s = level r (formAt (triple x) s.length) := by
  unfold report
  rw [trial_eq]
  exact congrArg (fun t : Triple => level r t.1) (all_AB s x)

theorem comparison (r : Bias) (a b : Triple) (i j : ℕ) :
    level r (formAt a i) = level r (formAt b j) ↔ flag a i = flag b j := by
  simp only [level_eq, flag, decide_eq_decide]

theorem past_answer (x : X) (p : K) (live : inc x ≠ 0)
    (past : Prior (priorMap A B) inc x p) : x.1 = x.2.2.1 ↔ p + inc x = 0 := by
  rw [← certified certificates.1 past]
  obtain ⟨u,v,w,c,d⟩ := x
  change u - v ≠ 0 at live
  change u = w ↔ (if v = w then u - v else v - w) + (u - v) = 0
  clear past
  revert live
  revert u v w
  decide

theorem three_flags (t : Triple) :
    (flag t 2 = flag t 4 ∧ flag t 4 = flag t 5) ↔ t.1 = t.2.2 := by
  obtain ⟨u,v,w⟩ := t
  revert u v w
  decide

/-- All three strings may be chosen independently and left unreported. -/
theorem history_from_future (r : Bias) (x : X) (p : K) (live : inc x ≠ 0)
    (past : Prior (priorMap A B) inc x p) (a b c : List Bool)
    (i : a.length = 2) (j : b.length = 4) (k : c.length = 5) :
    (report r x a = report r x b ∧ report r x b = report r x c) ↔ p + inc x = 0 := by
  rw [reading_at, reading_at, reading_at, i, j, k, comparison, comparison, three_flags]
  exact past_answer x p live past

def before (i : Bool) : Order := (word (pair A B i)).take 12

theorem delivery (i : Bool) : word (pair A B i) = before i ++ [ae,ea] := by cases i <;> rfl

set_option maxHeartbeats 6000000 in
theorem stationary (i : Bool) (x : X) :
    hit (run x (before i)) ae = run x (before i) ↔ x.1 = x.2.2.1 := by
  obtain ⟨u,v,w,c,d⟩ := x
  revert u v w c d
  cases i <;> decide

def readyAB (r : Bias) (i : Bool) (x : X) := (before i).foldl (drive r) (encode r x)

theorem return_interaction (r : Bias) (i : Bool) (x : X) (p : K) (live : inc x ≠ 0)
    (past : Prior (priorMap A B) inc x p) :
    likeness (readyAB r i x) (gate ae) = (if p + inc x = 0 then 1 else r.val) ∧
    (drive r (readyAB r i x) ae = readyAB r i x ↔ p + inc x = 0) := by
  unfold readyAB
  have h := (stationary i x).trans (past_answer x p live past)
  rw [word_action, binary_mean, if_congr h rfl rfl, contact, (faithful r).eq_iff, h]
  exact ⟨rfl,Iff.rfl⟩

end
end CommonDynamics
