import Applications.Routes.Pooling

/-! A second fixed bias restores every equally weighted pair on the
original stage. No mean feedback and no additional coordinate is used. -/
namespace Pooled
open CfD.Network CfD.Network.Route
open DistinctionsCore DistinctionsDynamics.NativeContacts
open DistinctionsDynamics.NativeRecordTransfer
noncomputable section

def odds (r : Bias) := (1 + r.val) / (1 - r.val)
def midpoint (r : Bias) := (1 + r.val) / 2
def resonant (r : Bias) (n : ℕ) := 2 * odds r + 1 = (odds r) ^ (2*n+1)

theorem odd_extent (r : Bias) (n : ℕ) (e : resonant r n) :
    reflectionExtent r.val = ((2*n+1 : ℕ) : ℝ) * reflectionExtent (midpoint r) := by
  have h : 1 - r.val ≠ 0 := sub_ne_zero.mpr r.property.2.ne'
  have k : 1 - midpoint r ≠ 0 := by unfold midpoint; linarith [r.property.2]
  have hm : (1 + midpoint r) / (1 - midpoint r) = odds r ^ (2*n+1) := by
    rw [← show 2 * odds r + 1 = _ from e]
    unfold odds
    field_simp
    unfold midpoint
    ring
  have hn : ((2*n+1 : ℕ) : ℝ) ≠ 0 := by positivity
  unfold reflectionExtent
  rw [hm, Real.log_pow]
  change Real.pi / Real.log (odds r) = _
  rw [← mul_div_assoc, mul_div_mul_left _ _ hn]

theorem odd_reflection (ρ : State X) (i : Edge) {m : ℝ} (a : 0 < m) (b : m < 1)
    (e : likeness ρ (gate i) = m) (n : ℕ) :
    (actState (StarAlgebra.adjoin ℂ ({gate i} : Set (Mat X))) ρ
      (((2*n+1 : ℕ) : ℝ) * reflectionExtent m)).M = gate i * ρ.M * gate i := by
  induction n with
  | zero =>
    rw [show 2*0+1 = (1:ℕ) by decide, Nat.cast_one, one_mul]
    exact native_reflection_of_likeness (distinction i) _ a b e
  | succ n ih =>
    have expand : ((2*(n+1)+1 : ℕ) : ℝ) * reflectionExtent m =
        ((2*n+1 : ℕ) : ℝ) * reflectionExtent m + (reflectionExtent m + reflectionExtent m) := by
      push_cast
      ring
    rw [expand, act_sum, full_turn ρ i a b e]
    exact ih

def duo (r : Bias) (z : Labels) := half (encode r z.1) (encode r z.2)

theorem odd_step (r : Bias) (n : ℕ) (eq : resonant r n) (z : Labels) (i : Edge) :
    drive r (duo r z) i = duo r (push z i) := by
  have move : gate i * (duo r z).M * gate i = (duo r (push z i)).M := by
    simp only [duo, half, push, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add,
      Matrix.add_mul, transport]
  have mix (e : likeness (duo r z) (gate i) = midpoint r) :
      drive r (duo r z) i = duo r (push z i) := by
    apply State.ext
    have a : 0 < midpoint r := by unfold midpoint; linarith [r.property.1]
    have b : midpoint r < 1 := by unfold midpoint; linarith [r.property.2]
    rw [drive, odd_extent r n eq, odd_reflection _ _ a b e, move]
  have m : likeness (duo r z) (gate i) =
      ((if hit z.1 i = z.1 then 1 else r.val) +
        (if hit z.2 i = z.2 then 1 else r.val)) / 2 := by
    rw [duo, half_mean, DistinctionsDynamics.ReceivingTests.binary_mean, DistinctionsDynamics.ReceivingTests.binary_mean]
  by_cases a : hit z.1 i = z.1 <;> by_cases b : hit z.2 i = z.2 <;> simp [a,b] at m
  · have same : push z i = z := by simp [push, a, b]
    rw [same] at move ⊢
    exact immobile _ _ move r
  · exact mix m
  · apply mix
    rw [m, add_comm]
    rfl
  · apply State.ext
    have em : likeness (duo r z) (gate i) = r.val := by linarith
    rw [drive, native_reflection_of_likeness (distinction i) _ r.property.1 r.property.2 em, move]

theorem odd_action (r : Bias) (n : ℕ) (eq : resonant r n) (z : Labels) (w : List Edge) :
    w.foldl (drive r) (duo r z) = duo r (run z.1 w, run z.2 w) := by
  induction w generalizing z with
  | nil => rfl
  | cons i w ih =>
    rw [List.foldl_cons, odd_step r n eq, ih]
    rfl

def golden : Bias :=
  ⟨Real.sqrt 5 - 2, by
    constructor
    · linarith [show (2 : ℝ) < Real.sqrt 5 from (Real.lt_sqrt (by norm_num)).mpr (by norm_num)]
    · linarith [show Real.sqrt 5 < 3 from (Real.sqrt_lt (by norm_num) (by norm_num)).mpr (by norm_num)]⟩

theorem golden_resonance : resonant golden 1 := by
  have h : 1 - golden.val ≠ 0 := sub_ne_zero.mpr golden.property.2.ne'
  have a : golden.val ^ 2 + 4 * golden.val = 1 := by
    change (Real.sqrt 5 - 2) ^ 2 + 4 * (Real.sqrt 5 - 2) = 1
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5)]
  have quadratic : (odds golden)^2 = odds golden + 1 := by
    unfold odds
    field_simp
    linarith
  change 2 * odds golden + 1 = odds golden ^ 3
  rw [pow_succ, quadratic]
  linear_combination -quadratic

theorem equal_pairs (x y : X) (w : List Edge) :
    w.foldl (drive golden) (half (encode golden x) (encode golden y)) =
      half (encode golden (run x w)) (encode golden (run y w)) :=
  odd_action golden 1 golden_resonance (x,y) w

end
end Pooled
