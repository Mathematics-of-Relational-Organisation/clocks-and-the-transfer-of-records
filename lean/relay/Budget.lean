import Bound

/-! At launch and at complete receipt disjoint groups of terms carry the
norm. W counts every edge including those idle on this trial. -/
namespace Budget
open Real Finset Bound
noncomputable section

theorem cost {A T W L R : ℝ} (hA : 0 < A) (hT : 0 < T)
    (launch : A ≤ L) (finish : A ≤ R) (budget : L+R ≤ W)
    (speed : π^2/2 ≤ (A*T)^2) :
    √2 * π ≤ W*T ∧
    (W*T = √2 * π → (A*T)^2=π^2/2 ∧ A=L ∧ A=R ∧ L+R=W) := by
  have h : (√2*π)^2 = 2*π^2 := by rw [mul_pow,sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  have lower : √2*π ≤ 2*(A*T) := by
    apply le_of_sq_le_sq _ (by positivity)
    nlinarith
  have order : 2*(A*T) ≤ W*T := by nlinarith
  refine ⟨lower.trans order, ?_⟩
  intro hit
  have edge : 2*A = W := by
    apply mul_right_cancel₀ hT.ne'
    linarith
  have equality : √2*π = 2*(A*T) := by linarith
  rw [equality] at h
  exact ⟨by nlinarith,by linarith,by linarith,by linarith⟩

variable {ι : Type} [Fintype ι]

theorem optimum (p z : ι → ℝ) (mass : ∑ i, p i = 1) (pos : ∀ i, 0 ≤ p i)
    (ha : realPart p z = 0) (hb : slopePart p z = 0)
    {A T W L R : ℝ} (hA : 0 < A) (hT : 0 < T)
    (launch : A ≤ L) (finish : A ≤ R) (budget : L+R ≤ W)
    (variance : second p z = (A*T)^2) (hit : W*T = √2*π) :
    A=L ∧ A=R ∧ L+R=W ∧ ∀ i, p i ≠ 0 → z i = 0 ∨ z i = π ∨ z i = -π := by
  obtain ⟨low,support⟩ := speed p z mass pos ha hb
  rw [variance] at low support
  obtain ⟨eq,l,r,total⟩ := (cost hA hT launch finish budget low).2 hit
  exact ⟨l,r,total,support.mp eq⟩

theorem one (a : ι → ℝ) (pos : ∀ i, 0 < a i)
    (eq : (∑ i, a i)^2 = ∑ i, (a i)^2) (i j : ι) : i=j := by
  classical
  let L := ∑ k, a k
  have small : ∀ k, a k ≤ L :=
    fun k => single_le_sum (f := a) (fun t _ => (pos t).le) (mem_univ k)
  have total : ∑ k, a k*(L-a k) = 0 := by
    simp only [mul_sub,← sq,sum_sub_distrib,← sum_mul]
    unfold L
    rw [← sq,eq,sub_self]
  have e := (sum_eq_zero_iff_of_nonneg
    (fun k _ => mul_nonneg (pos k).le (sub_nonneg.mpr (small k)))).mp total i (mem_univ i)
  have hi := sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_left (pos i).ne')
  by_contra ne
  have pair := sum_le_sum_of_subset_of_nonneg (show ({i,j} : Finset ι) ⊆ univ from
    subset_univ _) (f := a) (fun k _ _ => (pos k).le)
  rw [sum_pair ne] at pair
  change a i + a j ≤ L at pair
  linarith [pos j]

end
end Budget
