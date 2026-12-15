import Applications.Routes.Pooling
import Applications.Routes.Receiving

/-! A fair, unread first A/B choice can itself prepare the counterexample. -/
namespace Pooled
open CfD.Network CfD.Network.Route CfD.History
open DistinctionsCore DistinctionsDynamics.NativeContacts DistinctionsDynamics.ReceivingTests
noncomputable section

def start : X := (0,1,2,1,2)
def branches : Labels := ((1,0,1,1,1),(1,0,1,2,0))

def after (m : Route) (ρ : State X) := (word m).foldl (drive bias) ρ
def firstPool := half (after A (encode bias start)) (after B (encode bias start))

theorem actual_branches : next A start = branches.1 ∧ next B start = branches.2 ∧
    CommonDynamics.key branches.1 = CommonDynamics.key branches.2 ∧
    inc branches.1 ≠ 0 ∧ inc branches.2 ≠ 0 := by decide

theorem both_return (i : Bool) :
    Prior (priorMap A B) inc (next (pair A B i) start) (inc start) ∧
    inc start + inc (next (pair A B i) start) = 0 := by
  constructor
  · have prev : priorMap A B i (next (pair A B i) start) = start :=
      (inverse (pair A B i) start).1
    have hp : inc (priorMap A B i (next (pair A B i) start)) ≠ 0 := by rw [prev]; decide
    have ev := Prior.hit (back := priorMap A B) (inc := inc) i _ hp
    rw [prev] at ev
    exact ev
  cases i <;> decide

theorem first_pool_eq : firstPool = pool branches := by
  unfold firstPool after pool
  rw [word_action, word_action]
  exact congrArg₂ half (congrArg (encode bias) actual_branches.1)
    (congrArg (encode bias) actual_branches.2.1)

/-- With each branch propagated individually, every two-visit trial is high. -/
theorem separate (i j : Bool) :
    CommonDynamics.report bias start [i,j] = 1 - (bias.val : ℂ) := by
  rw [CommonDynamics.reading_at]
  exact ite_eq_left (show CommonDynamics.formAt (triple start) 2 = 1 by decide)

def probability (z : Labels) (m : Route) := reading (after m (pool z)) receiver

def count (z : Labels) : ℕ :=
  (if z.1.1 = 1 then 1 else 0) + (if z.2.1 = 1 then 1 else 0)

theorem expectation (z : Labels) (m : Route) :
    probability z m = (count ((word m).foldl step z) : ℂ) * (1 - (bias.val : ℂ)) / 2 := by
  have single (x : X) : reading (encode bias x) receiver = level bias x.1 :=
    trial_eq bias word x []
  unfold probability after
  rw [pair_action, pool, half_read, single, single]
  generalize (word m).foldl step z = t
  unfold level count
  split <;> split <;> simp

theorem extremes (z : Labels) (m n : Route)
    (lo : count ((word m).foldl step z) = 0) (hi : count ((word n).foldl step z) = 2) :
    probability z m = 0 ∧ probability z n = 1 - (bias.val : ℂ) := by
  rw [expectation, expectation, lo, hi]
  push_cast
  constructor <;> ring

set_option synthInstance.maxSize 2048 in
theorem pooled_endpoints :
    (word A).foldl step branches = ((0,1,0,2,0),(2,1,0,1,2)) ∧
    (word B).foldl step branches = ((1,1,0,1,1),(1,1,0,2,0)) := by decide

/-- The same pooled density, compared via the actual native act and event. -/
theorem hidden_choice :
    reading (after A firstPool) receiver = 0 ∧
    reading (after B firstPool) receiver = 1 - (bias.val : ℂ) ∧
    reading (after A firstPool) receiver ≠ reading (after B firstPool) receiver := by
  rw [first_pool_eq]
  obtain ⟨a,b⟩ := extremes branches A B (by decide) (by decide)
  exact ⟨a,b,fun e => gap bias (b.symm.trans (e.symm.trans a))⟩

theorem one_coordinate :
    let z : Labels := ((0,1,2,0,0),(0,1,2,0,1))
    probability z A = 0 ∧ probability z B = 1 - (bias.val : ℂ) :=
  extremes _ A B (by decide) (by decide)

theorem pooled_AC :
    let z : Labels := ((0,1,0,0,1),(0,1,1,0,0))
    probability z C = 0 ∧ probability z A = 1 - (bias.val : ℂ) :=
  extremes _ C A (by decide) (by decide)

end
end Pooled
