module

public import Mathlib

@[expose] public section

/-! Arithmetic obstruction for complementary moving masses. This module
starts from the two odd-phase equations, independently of the dynamics. -/
namespace FixedExtent
open Polynomial

theorem integral_odds {q : ℝ} {i j : ℕ} (hi : 1 < i) (hj : 1 < j)
    (eq : q^(i+j) = q^(i+1) + q^(j+1) + 2*q + 1) : IsIntegral ℤ q := by
  let p : ℤ[X] := X^(i+1) + X^(j+1) + (X+X) + 1
  have deg : p.natDegree ≤ i+j-1 := by
    have bound (u v : ℤ[X]) (a : u.natDegree ≤ i+j-1) (b : v.natDegree ≤ i+j-1) :
        (u+v).natDegree ≤ i+j-1 := (natDegree_add_le _ _).trans (max_le a b)
    unfold p
    apply bound
    · apply bound
      · apply bound <;> rw [natDegree_X_pow] <;> omega
      apply bound <;> rw [natDegree_X] <;> omega
    rw [natDegree_one]
    omega
  refine ⟨X^(i+j) - p, monic_X_pow_sub (degree_le_natDegree.trans_lt ?_), ?_⟩
  · exact_mod_cast (show p.natDegree < i+j by omega)
  change aeval q (X^(i+j) - p) = 0
  simp only [p, map_sub, map_add, map_pow, aeval_X, map_one, eq]
  ring

theorem odd_quotient {q : ℝ} (hq : 1 < q) (h : IsIntegral ℤ q) (n : ℕ) :
    IsIntegral ℤ ((q^(2*n+1) + 1) / (q+1)) := by
  have den : q + 1 ≠ 0 := by linarith
  induction n with
  | zero =>
    rw [show 2*0+1 = (1:ℕ) by decide, pow_one, div_self den]
    exact isIntegral_one
  | succ n ih =>
    have e : (q^(2*(n+1)+1)+1)/(q+1) =
        q^2 * ((q^(2*n+1)+1)/(q+1)) + (1-q) := by
      rw [show 2*(n+1)+1 = 2*n+1+2 by omega, pow_add]
      field_simp
      ring
    rw [e]
    exact ((h.pow 2).mul ih).add (isIntegral_one.sub h)

/-- A strict rational majority and its complement cannot both
receive odd half-turns at a common extent. -/
theorem no_majority (q : ℝ) (hq : 1 < q) (a : ℚ) (lo : 1/2 < a) (hi : a < 1)
    (n m : ℕ)
    (first : (a : ℝ) * (q^(2*n+1)+1) = q+1)
    (second : (1-(a : ℝ)) * (q^(2*m+1)+1) = q+1) : False := by
  have l : (1:ℝ)/2 < a := by simpa using (Rat.cast_lt (K := ℝ)).mpr lo
  have u : (a : ℝ) < 1 := by exact_mod_cast hi
  have hn : 1 < 2*n+1 := by
    by_contra h
    have : n = 0 := by omega
    subst n
    norm_num at first
    nlinarith
  have hm : 1 < 2*m+1 := by
    by_contra h
    have : m = 0 := by omega
    subst m
    norm_num at second
    nlinarith
  have alg : IsIntegral ℤ q := by
    apply integral_odds hn hm
    rw [pow_add, pow_succ q (2*n+1), pow_succ q (2*m+1)]
    linear_combination (q^(2*m+1)+1)*first + (q^(2*n+1)+1)*second
  have equal : ((a⁻¹ : ℚ) : ℝ) = (q^(2*n+1)+1)/(q+1) := by
    have da : (a : ℝ) ≠ 0 := by linarith
    have dq : q+1 ≠ 0 := by linarith
    push_cast
    field_simp
    linarith
  have integer : IsIntegral ℤ (a⁻¹ : ℚ) := by
    apply (isIntegral_ratCast_iff (K := ℝ)).mp
    rw [equal]
    exact odd_quotient hq alg n
  obtain ⟨z,hz⟩ := IsIntegrallyClosed.isIntegral_iff.mp integer
  have pos : 0 < a := by linarith
  have e : (z : ℚ) = a⁻¹ := by simpa using hz
  have p : (1 : ℤ) < z := by
    have : (1:ℚ) < z := by rw [e, one_lt_inv₀ pos]; exact hi
    exact_mod_cast this
  have t : z < (2 : ℤ) := by
    have : (z : ℚ) < 2 := by rw [e, inv_lt_iff_one_lt_mul₀ pos]; linarith
    exact_mod_cast this
  omega

end FixedExtent
