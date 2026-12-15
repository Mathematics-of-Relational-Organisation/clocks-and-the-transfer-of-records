import Mathlib.Data.ZMod.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! Preserving one future response. The labels cover both possible signal slots.
The binary bound applies after grouping arbitrary finite reading outcomes. -/
namespace DistinctionsDynamics.ResponseLoss
abbrev T := ZMod 3
def hit (i j : T) := -i-j
def step (s : Bool) (i j : T) := if s then hit i j else j

theorem before : ∀ w c : T, hit w w = w ∧ hit (hit w c) c = w := by decide

def later (m w : T) (f g : Bool) :=
  let b := step f m w
  let d := hit b w
  (step g d m, b)

theorem flags : ∀ m w : T, ∀ f g : Bool,
    let ab := later m w f g
    (ab.1 = w ↔ m=w) ∧ (ab.1 = ab.2 ↔ m=w) := by decide

def fromB (m w : T) (f g : Bool) :=
  let a := step f m w
  let b := hit a m
  let d := hit b w
  (step g d a, b, d)

theorem flags_b : ∀ m w : T, ∀ f g : Bool, m≠w →
    let out := fromB m w f g
    (out.1=w ↔ f=false ∧ g=false) ∧
    (out.1=w → out.2=(hit w m,m)) := by decide

theorem retained_b (c s r t : ℝ) (hc : c^2+s^2=1) (hr : r^2+t^2=1)
    (hn : 2*c*s*(2*r*t) ≠ 0) : 0 < 1-t^2*c^2 := by
  have h : r ≠ 0 := by intro e; rw [e] at hn; simp at hn
  linarith [sq_pos_of_ne_zero h, sq_nonneg (t*s), congrArg (fun y => t^2*y) hc]

theorem displaced : ∀ v w p : T,
    let z := hit v w
    hit v (z-p)=w+p ∧ hit (w+p) w=w-p ∧ hit (w+p) (w-p)=w := by decide

theorem all_pairs : ∀ i j : T, i≠j →
    (∃ v w p : T, v≠w ∧ p≠0 ∧ (w,w-p)=(i,j)) ∧
    (∃ v w p : T, v≠w ∧ p≠0 ∧ (hit v w,hit v w+p)=(i,j)) := by decide

theorem scalar_of_pairs {K : Type*} [Field K] (f : T → K) (z : K)
    (hz : z ≠ 0) (h : ∀ i j, i ≠ j → z*(f i-f j)=0) : ∀ i, f i=f 0 := by
  intro i
  by_cases hi : i=0
  · rw [hi]
  · exact sub_eq_zero.mp ((mul_eq_zero.mp (h i 0 hi)).resolve_left hz)

theorem silent : ∀ u a : T, hit a u = u ↔ a=u := by decide

theorem two_inputs : ∀ u v w a : T, u≠w → v≠w → u≠v →
    ((if hit a u=u then 1 else 0) + (if hit a v=v then 1 else 0) : Nat) =
    (if a=w then 0 else 1) := by decide

theorem binary_overlap (a b c d : ℝ) (h : a^2+c^2=1) (k : b^2+d^2=1) :
    (a^2-b^2)^2+(a*b+c*d)^2+(a*c-b*d)^2=1 := by
  calc
    _ = a^2*(a^2+c^2)+b^2*(b^2+d^2)-a^2*b^2+c^2*d^2 := by ring
    _ = 1 := by rw [h,k,show c^2=1-a^2 by linarith,show d^2=1-b^2 by linarith]; ring

theorem loss_formula (a b c d : ℝ) (h : a^2+c^2=1) (k : b^2+d^2=1) :
    (1-((a+2*b)^2+(c+2*d)^2)/9)/2=2/9*(1-(a*b+c*d)) := by
  linarith

theorem sharp (a b : ℝ) (h : a^2+b^2=1) :
    (a^2-b^2)^2+(2*a*b)^2=1 := by
  calc
    _ = (a^2+b^2)^2 := by ring
    _ = 1 := by rw [h]; norm_num

theorem event_gap (p q a b : ℝ) :
    (p*a^2+(1-p)*b^2) - (q*a^2+(1-q)*b^2) = (p-q)*(a^2-b^2) := by ring

theorem frontier (a b c d : ℝ) (h : a^2+c^2=1) (k : b^2+d^2=1) :
    2*(1-Real.sqrt (1-(a^2-b^2)^2)) ≤ (a-b)^2+(c-d)^2 := by
  have t : a*b+c*d ≤ Real.sqrt (1-(a^2-b^2)^2) := by
    apply Real.le_sqrt_of_sq_le
    linarith only [binary_overlap a b c d h k, sq_nonneg (a*c-b*d)]
  linarith

theorem attained (a b : ℝ) (h : a^2+b^2=1) (ha : 0≤a) (hb : 0≤b) :
    2*(1-Real.sqrt (1-(a^2-b^2)^2)) = (a-b)^2+(b-a)^2 := by
  rw [show 1-(a^2-b^2)^2=(2*a*b)^2 by linarith [sharp a b h],
    Real.sqrt_sq (mul_nonneg (mul_nonneg (by norm_num) ha) hb)]
  linarith

/-- The lower estimate for each complex row applies to its two real components. -/
theorem row_estimate (x y z : ℝ) :
    (x+y+z)^2/3 ≤ 5/6*x^2+10/9*(y^2+z^2) := by
  linarith [sq_nonneg (3*x-2*y-2*z),sq_nonneg (y-z)]

theorem residual (x y t : ℝ) (hx : 0≤x) (hy : 0≤y)
    (a : x^2 ≤ t) (b : y^2 ≤ t) : (x-y)^2 ≤ t := by
  rcases le_total x y with l|l
  · linarith [mul_le_mul_of_nonneg_left l hx, mul_nonneg hx hy]
  · linarith [mul_le_mul_of_nonneg_right l hy, mul_nonneg hx hy]

/-- Combine all real coordinates, including multiple matrices for one outcome. -/
theorem combine {I : Type*} [Fintype I] (x y : I → ℝ) :
    (Real.sqrt (∑ i, x i ^ 2) - Real.sqrt (∑ i, y i ^ 2))^2 ≤
      ∑ i, (x i-y i)^2 := by
  have hx : 0 ≤ ∑ i, x i ^ 2 := Finset.sum_nonneg (fun i _ => sq_nonneg _)
  have hy : 0 ≤ ∑ i, y i ^ 2 := Finset.sum_nonneg (fun i _ => sq_nonneg _)
  simp only [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    mul_assoc, ← Finset.mul_sum, Real.sq_sqrt hx, Real.sq_sqrt hy]
  linarith only [Real.sum_mul_le_sqrt_mul_sqrt Finset.univ x y]

/-- From two groups of squared-coordinate costs to the sharp reading bound. -/
theorem reading_bound {I J : Type} [Fintype I] [Fintype J]
    (x y : I → ℝ) (u v : J → ℝ) (k loss : ℝ) (hk : 0 ≤ k)
    (hx : (∑ i, x i ^ 2) + (∑ j, u j ^ 2) = 1)
    (hy : (∑ i, y i ^ 2) + (∑ j, v j ^ 2) = 1)
    (bound : k*((∑ i, (x i-y i)^2)+(∑ j, (u j-v j)^2)) ≤ loss) :
    2*k*(1-Real.sqrt (1-((∑ i, x i ^ 2)-(∑ i, y i ^ 2))^2)) ≤ loss := by
  have aux {A : Type} [Fintype A] (f : A → ℝ) :
      Real.sqrt (∑ i, f i ^ 2) ^ 2 = ∑ i, f i ^ 2 :=
    Real.sq_sqrt (Finset.sum_nonneg (fun _ _ => sq_nonneg _))
  have h := frontier (Real.sqrt (∑ i, x i ^ 2)) (Real.sqrt (∑ i, y i ^ 2))
      (Real.sqrt (∑ j, u j ^ 2)) (Real.sqrt (∑ j, v j ^ 2))
      (by rw [aux x,aux u,hx]) (by rw [aux y,aux v,hy])
  rw [aux x,aux y] at h
  have t := h.trans (add_le_add (combine x y) (combine u v))
  linarith only [bound,mul_le_mul_of_nonneg_left t hk]

theorem no_gap (gap k : ℝ) (hk : 0<k)
    (zero : k*(1-Real.sqrt (1-gap^2)) ≤ 0) : gap=0 := by
  have h : 1 ≤ Real.sqrt (1-gap^2) := by
    by_contra! neg
    exact (not_lt.mpr zero) (mul_pos hk (sub_pos.mpr neg))
  have bound := (Real.le_sqrt' (by norm_num : (0:ℝ)<1)).mp h
  by_contra ne
  linarith [sq_pos_of_ne_zero ne]

theorem marked :
    (954/8964*(2/9) : ℝ)=53/2241 ∧ (2/9*(1-4/5) : ℝ)=2/45 := by norm_num

theorem marked_cost :
    (2*18088/(16*8964) : ℝ)=2261/8964 ∧ (2*17224/(16*8964) : ℝ)=2153/8964 ∧
    (2*14474/(16*8964) : ℝ)=7237/35856 ∧ (2*16122/(16*8964) : ℝ)=2687/11952 := by
  norm_num

end DistinctionsDynamics.ResponseLoss
