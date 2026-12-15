import Applications.Routes.Obstruction
import Applications.Routes.Resonance

/-! A sharp obstruction on the actual original stage, already at a→b.
Mix the moving input with the reference. This is another encoded density
whose bias is m, driven at the prescribed extent for r. -/
namespace FixedExtent
open CfD.Network CfD.Network.Edge DistinctionsCore DistinctionsDynamics.NativeContacts
open DistinctionsDynamics.NativeRecordTransfer Pooled
noncomputable section

def reweight (r a : Bias) : Bias :=
  ⟨1 - a.val * (1-r.val), by
    obtain ⟨hr,hr'⟩ := r.property
    obtain ⟨ha,ha'⟩ := a.property
    constructor <;> nlinarith⟩

theorem reweight_matrix (r a : Bias) :
    (encode (reweight r a) origin).M =
      (a.val : ℂ) • (encode r origin).M + (1 - (a.val : ℂ)) • (encode r fixed).M := by
  ext x y
  simp only [encode, Distinctions.BinaryStage.probabilityState, Matrix.diagonal_apply,
    Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, weights, reweight]
  split
  · split <;> split <;> push_cast <;> ring
  simp

theorem needs_zero (r m : Bias)
    (goal : drive r (encode m origin) ab = encode m (hit origin ab)) :
    Real.cos (reflectionExtent r.val * Real.log (odds m) / 2) = 0 := by
  let ρ := encode m origin
  let g := gate ab
  let N := StarAlgebra.adjoin ℂ ({g} : Set (Mat X))
  have hg : IsDistinction g := distinction ab
  have h : likeness ρ g = m.val := mean m origin ab (by decide)
  let a := (1 + likeness ρ g) / 2
  let b := (1 - likeness ρ g) / 2
  have hh := ownDensity_isHermitian N ρ
  have ne : a ≠ b := by unfold a b; rw [h]; linarith [m.property.1]
  have ha : a ≠ 0 := by unfold a; rw [h]; linarith [m.property.1]
  have hb : b ≠ 0 := by unfold b; rw [h]; linarith [m.property.2]
  have hp : spectralProj hh a = plusProj g :=
    spectralProj_of_two hh ne plusProj_add_plusProj_neg (ownDensity_adjoin_singleton_mul hg).1
      (ownDensity_adjoin_singleton_mul hg).2
  have hm : spectralProj hh b = plusProj (-g) :=
    spectralProj_of_two hh ne.symm (by rw [add_comm]; exact plusProj_add_plusProj_neg)
      (ownDensity_adjoin_singleton_mul hg).2 (ownDensity_adjoin_singleton_mul hg).1
  have e := actU_conj_of_two_weights hh ne ha hb (spectrum_ownDensity_adjoin_singleton hg)
    ρ.M (reflectionExtent r.val)
  have ratio : a / b = odds m := by unfold a b odds; rw [h]; field_simp
  rw [hp, hm, ← eq_plusProj_sub_plusProj_neg, ratio, ← actState_M] at e
  have actual : actState N ρ (reflectionExtent r.val) = encode m (hit origin ab) := goal
  rw [actual] at e
  have entry := congrFun (congrFun e origin) origin
  have zz : (encode m (hit origin ab)).M origin origin = 0 := by
    simp [encode, Distinctions.BinaryStage.probabilityState, weights, show origin ≠ fixed by decide,
      show origin ≠ hit origin ab by decide]
  have comm : (g * ρ.M - ρ.M * g) origin origin = 0 := by
    unfold g ρ
    rw [Matrix.sub_apply, left, right]
    simp [encode, Distinctions.BinaryStage.probabilityState,
      show origin ≠ hit origin ab by decide, show hit origin ab ≠ origin by decide]
  have nz : ρ.M origin origin ≠ 0 := by
    simpa [ρ, encode, Distinctions.BinaryStage.probabilityState, weights,
      show origin ≠ fixed by decide] using DistinctionsDynamics.ReceivingTests.gap m
  have trans : g * ρ.M * g = (encode m (hit origin ab)).M := transport m origin ab
  rw [trans, zz, Matrix.add_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply,
    Matrix.smul_apply, comm, zz] at entry
  simp only [smul_eq_mul, mul_zero, add_zero] at entry
  have e0 := (mul_eq_zero.mp entry.symm).resolve_right nz
  exact Complex.ofReal_eq_zero.mp (eq_zero_of_pow_eq_zero e0)

theorem need_odd (r m : Bias)
    (goal : drive r (encode m origin) ab = encode m (hit origin ab)) :
    ∃ n : ℕ, odds m = (odds r)^(2*n+1) := by
  have bigger (s : Bias) : 1 < odds s := by
    unfold odds
    apply (one_lt_div (by linarith [s.property.2] : 0 < 1-s.val)).mpr
    linarith [s.property.1]
  obtain ⟨k,hk⟩ := Real.cos_eq_zero_iff.mp (needs_zero r m goal)
  have hp := Real.pi_pos
  have hr := Real.log_pos (bigger r)
  have hm := Real.log_pos (bigger m)
  have h : Real.log (odds m) = (2*(k:ℝ)+1) * Real.log (odds r) := by
    change Real.pi / Real.log (odds r) * Real.log (odds m) / 2 = _ at hk
    field_simp at hk
    linarith
  have kn : 0 ≤ k := by
    by_contra! neg
    have t : (k:ℝ) ≤ -1 := by exact_mod_cast (show k ≤ -1 by omega)
    nlinarith
  refine ⟨k.toNat, Real.log_injOn_pos ?_ ?_ ?_⟩
  · exact zero_lt_one.trans (bigger m)
  · exact pow_pos (zero_lt_one.trans (bigger r)) (2*k.toNat+1)
  rw [Real.log_pow, h]
  push_cast
  have hcast : (k.toNat : ℝ) = k := by exact_mod_cast Int.toNat_of_nonneg kn
  rw [hcast]

def works (r a : Bias) :=
  drive r (encode (reweight r a) origin) ab = encode (reweight r a) (hit origin ab)

theorem phase_equation (r a : Bias) (ok : works r a) :
    ∃ n : ℕ, a.val * ((odds r)^(2*n+1)+1) = odds r + 1 := by
  obtain ⟨n,hn⟩ := need_odd r (reweight r a) ok
  refine ⟨n, ?_⟩
  rw [← hn]
  have h1 : 1 - r.val ≠ 0 := sub_ne_zero.mpr r.property.2.ne'
  have h2 : 1 - (reweight r a).val ≠ 0 := sub_ne_zero.mpr (reweight r a).property.2.ne'
  unfold odds
  field_simp
  unfold reweight
  ring

theorem unequal_weights (r : Bias) (a : ℚ) (lo : 1/2 < a) (hi : a < 1)
    (s t : Bias) (hs : s.val = (a : ℝ)) (ht : t.val = 1-(a : ℝ)) :
    ¬ (works r s ∧ works r t) := by
  rintro ⟨p,q⟩
  obtain ⟨n,h⟩ := phase_equation _ _ p
  obtain ⟨m,g⟩ := phase_equation _ _ q
  rw [hs] at h
  rw [ht] at g
  apply no_majority (odds r) _ a lo hi n m h g
  apply (one_lt_div (by linarith [r.property.2] : 0 < 1-r.val)).mpr
  linarith [r.property.1]

end
end FixedExtent
