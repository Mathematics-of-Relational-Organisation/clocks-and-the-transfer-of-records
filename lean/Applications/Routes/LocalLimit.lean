import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! A sum of amplitudes cannot disappear under a contact rotation.
A common eigenfunctional gives a test obstruction. -/
namespace DistinctionsDynamics.LocalLimit

variable {I K : Type*} [Fintype I] [Field K]

def pulse (p : I ≃ I) (a b : K) (v : I → K) (x : I) := a*v x + b*v (p x)

theorem total (p : I ≃ I) (a b : K) (v : I → K) :
    (∑ x, pulse p a b v x)=(a+b)*∑ x, v x := by
  simp only [pulse,Finset.sum_add_distrib,← Finset.mul_sum,Equiv.sum_comp,add_mul]

def applyAll (l : List ((I ≃ I) × K × K)) (v : I → K) : I → K :=
  l.foldl (fun w z => pulse z.1 z.2.1 z.2.2 w) v

theorem persists (l : List ((I ≃ I) × K × K))
    (h : ∀ z ∈ l, z.2.1+z.2.2 ≠ 0) (v : I → K) (hv : (∑ x, v x) ≠ 0) :
    (∑ x, applyAll l v x) ≠ 0 := by
  induction l generalizing v with
  | nil => exact hv
  | cons z l ih =>
    obtain ⟨p,a,b⟩ := z
    apply ih (fun t ht => h t (List.mem_cons_of_mem _ ht))
    rw [total]
    exact mul_ne_zero (h (p,a,b) (List.mem_cons_self)) hv

theorem obstruction {V : Type*} (mass : V → K) (op : V → V) (k : K)
    (scale : ∀ v, mass (op v) = k * mass v)
    (x y : V) (hx : mass x ≠ 0) (hy : mass y ≠ 0) :
    ¬ (mass (op x)=0 ∧ op y=y) := by
  rintro ⟨a,b⟩
  rw [scale] at a
  have z := (mul_eq_zero.mp a).resolve_right hx
  have e := scale y
  rw [b,z,zero_mul] at e
  exact hy e

/-- If each pair of basis columns must have a common scalar on them,
then one scalar applies to the entire matrix. -/
theorem scalar_action {A : Type*} [DecidableEq A] (k : A → A → K)
    (other : ∀ i : A, ∃ j, i≠j)
    (pair : ∀ i j, i≠j → ∃ c, ∀ r, k r i=(if r=i then c else 0) ∧
      k r j=(if r=j then c else 0))
    (base i r : A) : k r i=(if r=i then k base base else 0) := by
  by_cases e : i=base
  · subst i
    obtain ⟨j,ne⟩ := other base
    obtain ⟨c,h⟩ := pair base j ne
    rw [(h r).1,(h base).1,ite_eq_left (rfl : base=base)]
  · obtain ⟨c,h⟩ := pair i base e
    rw [(h r).1,(h base).2,ite_eq_left (rfl : base=base)]

theorem survival (p : ℝ) : 1-(p^2+(1-p)^2)=2*p*(1-p) := by ring

theorem loss (p : ℝ) (lo : 1/6 ≤ p) (hi : p ≤ 1/2) :
    5/18 ≤ 2*p*(1-p) ∧ 2*p*(1-p) ≤ 1/2 := by
  constructor
  · linarith [mul_nonneg (sub_nonneg.mpr lo) (show 0≤5/6-p by linarith)]
  · linarith [sq_nonneg (p-1/2)]

/-- Entrywise differences on two spectral blocks vanish if both mixtures are fixed. -/
theorem fixed_blocks (p q x y : K) (ne : p ≠ q)
    (f : p*x+(1-p)*y=0) (g : q*x+(1-q)*y=0) : x=0 ∧ y=0 := by
  have h : (p-q)*(x-y)=0 := by
    calc
      _ = (p*x+(1-p)*y) - (q*x+(1-q)*y) := by ring
      _ = 0 := by rw [f,g,sub_self]
  have xy := sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr ne))
  rw [xy] at f
  have empty : y=0 := by
    calc
      _ = p*y+(1-p)*y := by ring
      _ = 0 := f
  exact ⟨xy.trans empty,empty⟩

/-- A scalar on a surviving common component fixes every trajectory multiplier. -/
theorem same_record {X V : Type*} (mass : V → K) (op : V → V) (k : K)
    (scale : ∀ v, mass (op v) = k * mass v)
    (state : X → V) (c : X → K)
    (survives : ∀ x, mass (state x) ≠ 0)
    (exact : ∀ x, mass (op (state x))=c x * mass (state x)) :
    ∀ x, c x = k := by
  intro x
  exact mul_right_cancel₀ (survives x) ((exact x).symm.trans (scale (state x)))

end DistinctionsDynamics.LocalLimit
