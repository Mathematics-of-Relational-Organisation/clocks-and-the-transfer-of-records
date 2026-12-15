import Applications.Routes.Receiving

/-! A/B at the shared reference in Volume VI, §6.4. The input weights belong to a
diagonal law invariant under both completed assignment permutations.
Condition on the initial live event *before* transporting these weights.
A level is the total weight of a local word, as for the diagonal full
coordinate matrix family in [3, Definition 1.13]. No nonlinear act on a mixture is assumed. -/
namespace DistinctionsDynamics.SharedReference
open CfD.Network CfD.Network.Route CfD.History CommonDynamics
noncomputable section

def shift (x : X) : X := x + (1,1,0,0,0)

def stationary (p : X → ℝ) := ∀ i x, p (advance i x) = p x

theorem along (p : X → ℝ) (h : stationary p) (x : X) (s : List Bool) :
    p (iterateAB s x) = p x := by
  induction s generalizing x with
  | nil => rfl
  | cons i s ih =>
    rw [iterate_cons, ih]
    exact h i x

theorem same_key (p : X → ℝ) (h : stationary p) : descends p := by
  apply (maximal p).mp
  intro x s t _
  rw [along p h, along p h]

theorem meet (x : X) (live : inc x ≠ 0) :
    ∃ n : Fin 8, turn^[n.val] (triple x) = triple (shift x) := by
  have law : ∀ u v w : K, u-v ≠ 0 →
      ∃ n : Fin 8, turn^[n.val] (u,v,w) = (u+1,v+1,w) := by decide
  obtain ⟨u,v,w,c,d⟩ := x
  simpa only [shift, Prod.mk_add_mk, triple, add_zero] using law u v w live

theorem same_charge (x : X) (s : List Bool) : charge (iterateAB s x) = charge x := by
  induction s generalizing x with
  | nil => rfl
  | cons i s ih =>
    rw [iterate_cons, ih]
    exact (coordinates i x).2.1

theorem inc_shift (x : X) : inc (shift x) = inc x := by
  change x.1 + 1 - (x.2.1+1) = x.1 - x.2.1
  exact add_sub_add_right_eq_sub _ _ _

theorem shift_weight (p : X → ℝ) (h : stationary p) (x : X) (live : inc x ≠ 0) :
    p (shift x) = p x := by
  obtain ⟨n,en⟩ := meet x live
  let s := List.replicate n.val false
  have a : triple (iterateAB s x) = triple (shift x) := by
    rw [all_AB, List.length_replicate, en]
  have b : charge (shift x) = charge x := by
    obtain ⟨u,v,w,c,d⟩ := x
    simp only [charge, outer, shift, Prod.mk_add_mk, add_zero]
  have c : turn (triple (shift x)) ≠ triple (shift x) := by
    intro ht
    have ec := (fixed_iff _).mp ht
    apply live
    rw [← inc_shift]
    exact sub_eq_zero.mpr ec.1
  have eq : key (shift x) = key (iterateAB s x) := by
    simp only [key, a, b, same_charge, ite_eq_right c]
  exact (same_key p h _ _ eq).trans (along p h x s)

def liveWeight (p : X → ℝ) (x : X) := if inc x = 0 then 0 else p x

theorem invariant (p : X → ℝ) (h : stationary p) (x : X) :
    liveWeight p (shift x) = liveWeight p x := by
  unfold liveWeight
  rw [inc_shift]
  split
  · rfl
  · exact shift_weight p h _ (by assumption)

theorem sum_shift (q : X → ℝ) : (∑ x, q (shift x)) = ∑ x, q x :=
  Equiv.sum_comp (Equiv.addRight (1,1,0,0,0)) q

/-- Unnormalised marginal mass at the actual projected word.
A common positive normalisation does not change its equality classes. -/
def level {Y : Type*} [DecidableEq Y] (p : X → ℝ) (f : X → Y) (x : X) :=
  ∑ y : X, if f y = f x then liveWeight p y else 0

theorem level_shift {Y : Type*} [DecidableEq Y] (p : X → ℝ) (h : stationary p)
    (f : X → Y) (a : ∀ x y, f (shift y) = f (shift x) ↔ f y = f x) (x : X) :
    level p f (shift x) = level p f x := by
  unfold level
  rw [← sum_shift (fun y => if f y = f (shift x) then liveWeight p y else 0)]
  simp only [a, invariant p h]

theorem after_contacts {Y : Type*} [AddCommGroup Y] [DecidableEq Y]
    (p : X → ℝ) (h : stationary p) (f : X →+ Y) (w : List Edge) (x : X) :
    level p (fun y => f (run y w)) (shift x) = level p (fun y => f (run y w)) x := by
  apply level_shift p h
  intro u v
  change f (result w (shift v)) = f (result w (shift u)) ↔ f (result w v) = f (result w u)
  simp only [shift, add_run, map_add, add_left_inj]

def returns (x : X) : ℝ := if x.1 = x.2.2.1 then 1 else 0

theorem one_in_three (x : X) :
    returns x + returns (shift x) + returns (shift (shift x)) = 1 := by
  have count : ∀ u w : K,
      (if u=w then (1:ℕ) else 0) + (if u+1=w then 1 else 0) +
        (if u+1+1=w then 1 else 0) = 1 := by decide
  obtain ⟨u,v,w,c,d⟩ := x
  simp only [returns, shift, Prod.mk_add_mk, add_zero]
  exact_mod_cast count u w

/-- Any event invariant under the shift keeps return mass exactly one third
of its live mass. This applies to any function of any tuple of the levels. -/
theorem third (p : X → ℝ) (h : stationary p) (event : X → ℝ)
    (e : ∀ x, event (shift x) = event x) :
    3 * (∑ x, returns x * (event x * liveWeight p x)) = ∑ x, event x * liveWeight p x := by
  let f := fun x => returns x * (event x * liveWeight p x)
  have t : (∑ x, f (shift (shift x))) = ∑ x, f x :=
    (sum_shift (fun x => f (shift x))).trans (sum_shift f)
  calc
    _ = (∑ x, f x) + (∑ x, f (shift x)) + ∑ x, f (shift (shift x)) := by
      rw [t, sum_shift]
      unfold f
      ring
    _ = _ := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro x _
      simp only [f, e, invariant p h, ← add_mul, one_in_three, one_mul]

end
end DistinctionsDynamics.SharedReference
