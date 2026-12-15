import LocalCue
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-! Necessity does not assume that the update is a permutation. The
state includes all retained information at a repeated local view. -/
namespace MemorySize

variable {C : Type} [Fintype C]

theorem four (step : C → C) (emit : C → Bool) (a : C)
    (s₀ : emit a = false) (s₁ : emit (step a) = false)
    (s₂ : emit (step (step a)) = false)
    (s₃ : emit (step (step (step a))) = true) : 4 ≤ Fintype.card C := by
  let f : Fin 4 → C := ![a, step a, step (step a), step (step (step a))]
  have e : ∀ x, emit x = false → x ≠ step (step (step a)) := by
    intro x hx he
    rw [he,s₃] at hx
    contradiction
  have ad := e a s₀
  have bd := e _ s₁
  have cd := e _ s₂
  have bc : step a ≠ step (step a) := fun h => cd (congrArg step h)
  have ac : a ≠ step (step a) := fun h => bd (congrArg step h)
  have ab : a ≠ step a := fun h => bc (congrArg step h)
  have inj : Function.Injective f := by
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [f,ab,ab.symm,ac,ac.symm,ad,ad.symm,bc,bc.symm,bd,bd.symm,cd,cd.symm]
  simpa using Fintype.card_le_of_injective f inj

theorem three (step : C → C) (emit : C → Bool) (a b : C)
    (s₀ : emit a = false) (s₁ : emit (step a) = true)
    (t₀ : emit b = false) (t₁ : emit (step b) = false) : 3 ≤ Fintype.card C := by
  let f : Fin 3 → C := ![a,b,step a]
  have ab : a ≠ b := by intro h; rw [h,t₁] at s₁; contradiction
  have ac : a ≠ step a := by intro h; rw [h,s₁] at s₀; contradiction
  have bc : b ≠ step a := by intro h; rw [h,s₁] at t₀; contradiction
  have inj : Function.Injective f := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [f,ab,ab.symm,ac,ac.symm,bc,bc.symm]
  simpa using Fintype.card_le_of_injective f inj

end MemorySize
