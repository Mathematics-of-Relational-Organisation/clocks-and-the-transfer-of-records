import Applications.Routes.Receiving

/-! A second responsive menu on the same directed support. Its counts
differ from the fourteen-contact catalogue. The native receiver law uses
the post-reply source invariant of the walk in Volume VI, §6.3. -/
namespace DistinctionsDynamics.Thirteen
open CfD.Network CfD.Network.Edge CfD.History CfD.Presentation
open DistinctionsDynamics.ReceivingTests DistinctionsDynamics.NativeContacts
noncomputable section

def route (i : Bool) : List Edge :=
  if i then [ab,bd,db,bc,cd,da,ab,bc,cd,db,ba,ae,ea]
  else [ab,bc,cd,db,bd,da,ab,bc,cd,db,ba,ae,ea]

theorem codes :
    (route false).map endpoints = printed "0123424123421" ∧
    (route true).map endpoints = printed "0124234123421" := by decide

theorem counts (h : Edge) :
    (route false).count h = (route true).count h ∧ 0 < (route true).count h := by
  cases h <;> decide

theorem different : run origin (route false) = (2,0,2,1,0) ∧
    run origin (route true) = (2,0,2,0,1) := by decide

def invariant (x : X) : K := x.1 - x.2.1 + x.2.2.1 + x.2.2.2.1 + x.2.2.2.2
def record (x : X) := (x.1,x.2.1,invariant x)
def update (z : K × K × K) := (z.2.1 - z.2.2,z.1,z.2.2)

set_option maxHeartbeats 8000000 in
theorem step (i : Bool) (x : X) : record (run x (route i)) = update (record x) := by
  obtain ⟨u,v,w,c,d⟩ := x
  revert u v w c d
  cases i <;> decide

theorem repeated (s : List Bool) (x : X) :
    record (execute route x s) = update^[s.length] (record x) := by
  induction s generalizing x with
  | nil => rfl
  | cons i s ih =>
    change record (execute route (run x (route i)) s) = _
    rw [ih, step, List.length_cons, Function.iterate_succ_apply]

theorem prediction (r : Bias) (s t : List Bool) (x : X) (e : s.length = t.length) :
    trial r route x s = trial r route x t := by
  rw [trial_eq, trial_eq]
  have h : record (execute route x s) = record (execute route x t) := by
    rw [repeated, repeated, e]
  exact congrArg (fun z : K × K × K => level r z.1) h

def low : X := (0,1,0,0,0)
def high : X := (0,2,0,0,0)

/-- Each pair is live, differs in a single coordinate and changes the event.
The pairs test u, v, w, c and d in that order. -/
def witnesses : List (X × X) :=
  [(high,(1,2,0,0,0)), (high,low), ((0,1,1,0,0),low),
   ((0,1,0,1,0),low), ((0,1,0,0,1),low)]

theorem sensitive (i : Bool) (r : Bias) (z : X × X) (h : z ∈ witnesses) :
    inc z.1 ≠ 0 ∧ inc z.2 ≠ 0 ∧ trial r route z.1 [i] ≠ trial r route z.2 [i] := by
  simp only [trial_eq, ne_eq, level_eq]
  simp only [witnesses, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl <;> cases i <;> decide

def prior (i : Bool) (x : X) := run x (route i).reverse

def held (x : X) := if -inc x - invariant x = 0 then inc x else -inc x - invariant x

set_option maxHeartbeats 10000000 in
theorem consistent : Consistent prior inc held := by
  intro i x
  obtain ⟨u,v,w,c,d⟩ := x
  revert u v w c d
  cases i <;> decide

theorem answer (x : X) (p : K) (live : inc x ≠ 0) (past : Prior prior inc x p) :
    p + inc x = 0 ↔ invariant x = 0 := by
  have aux : ∀ a b : K, a ≠ 0 →
      ((if -a-b = 0 then a else -a-b) + a = 0 ↔ b = 0) := by decide
  rw [← certified consistent past]
  exact aux _ _ live

end
end DistinctionsDynamics.Thirteen
