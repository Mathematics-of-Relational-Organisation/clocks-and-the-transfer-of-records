import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Tactic.Ring

/-! Local multiplier vectors for restored pure trajectories. V x is the
span of the environment slices at input x. Completeness is in Gram form. -/
namespace DistinctionsDynamics.GroupReading
open scoped InnerProductSpace ComplexConjugate

variable {X I H : Type*} [Fintype I] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable (V : X → Submodule ℂ H)

def touch (x y : X) : Prop :=
  ∃ u ∈ V x, ∃ v ∈ V y, ⟪u,v⟫_ℂ ≠ 0

variable (L : I → H →ₗ[ℂ] H) (c : X → EuclideanSpace ℂ I)
    (complete : ∀ u v : H, ∑ i, ⟪L i u,L i v⟫_ℂ = ⟪u,v⟫_ℂ)
    (acts : ∀ x i u, u ∈ V x → L i u = c x i • u)

include complete acts in
theorem unit_entry {x y : X} (edge : touch V x y) : ⟪c x,c y⟫_ℂ = 1 := by
  obtain ⟨u,hu,v,hv,h⟩ := edge
  apply mul_right_cancel₀ h
  rw [one_mul]
  calc
    _ = ∑ i, ⟪L i u,L i v⟫_ℂ := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      rw [acts x i u hu, acts y i v hv, inner_smul_left, inner_smul_right]
      change (c y i * conj (c x i)) * _ = _
      ring
    _ = _ := complete u v

include complete acts in
theorem same_edge {x y : X} (edge : touch V x y) : c x = c y := by
  obtain ⟨u,hu,v,hv,h⟩ := edge
  have rev : ⟪v,u⟫_ℂ ≠ 0 := fun e => h (inner_eq_zero_symm.mp e)
  have ux : ⟪u,u⟫_ℂ ≠ 0 := fun e => h (by rw [inner_self_eq_zero.mp e, inner_zero_left])
  have vy : ⟪v,v⟫_ℂ ≠ 0 := fun e => h (by rw [inner_self_eq_zero.mp e, inner_zero_right])
  have key (a b : X) (h : touch V a b) := unit_entry V L c complete acts h
  apply sub_eq_zero.mp
  apply (inner_self_eq_zero (𝕜 := ℂ)).mp
  rw [inner_sub_left, inner_sub_right, inner_sub_right,
      key x x ⟨u,hu,u,hu,ux⟩,key x y ⟨u,hu,v,hv,h⟩,
      key y x ⟨v,hv,u,hu,rev⟩,key y y ⟨v,hv,v,hv,vy⟩,sub_self]

include complete acts in
theorem same_component {x y : X} (path : Relation.ReflTransGen (touch V) x y) :
    c x = c y := by
  induction path with
  | refl => rfl
  | tail _ h ih => exact ih.trans (same_edge V L c complete acts h)

/-- Every union of components has a single projection that is identity
on its member supports and zero on all the other input supports. -/
theorem component_test [FiniteDimensional ℂ H] (B : Set X)
    (closed : ∀ x y, x ∈ B → touch V x y → y ∈ B) :
    ∃ K : Submodule ℂ H, ∀ x, ∀ u ∈ V x,
      (x ∈ B → K.starProjection u = u) ∧ (x ∉ B → K.starProjection u = 0) := by
  let K := ⨆ x ∈ B, V x
  refine ⟨K, ?_⟩
  intro x u hu
  constructor
  · intro hx
    apply K.starProjection_eq_self_iff.mpr
    exact (le_iSup_of_le x (le_iSup_of_le hx le_rfl) : V x ≤ K) hu
  · intro hx
    have h : K ≤ (V x)ᗮ := by
      apply iSup_le
      intro y
      apply iSup_le
      intro hy v hv
      apply ((V x).mem_orthogonal' v).mpr
      intro w hw
      by_contra ne
      exact hx (closed y x hy ⟨v,hv,w,hw,ne⟩)
    have ho : u ∈ Kᗮ := (Submodule.orthogonal_gc ℂ H _ _).mp h hu
    rw [Submodule.starProjection_apply, K.orthogonalProjectionOnto_eq_zero_iff.mpr ho]
    rfl

end DistinctionsDynamics.GroupReading
