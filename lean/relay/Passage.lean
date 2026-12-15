import Mathlib.Tactic.FinCases
import Mathlib.Data.Fintype.Card
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.LinearCombination

/-! The same move at either end of any directed edge. No site, extent,
route, past history or intended delivery time enters the move. -/
namespace Passage

set_option genCtorIdx false in
inductive Cell
  | vacant
  | live (b : Bool)
  | held (b : Bool)

open Cell

def bit : Cell → Option Bool
  | vacant => none
  | live b | held b => some b

def move : Cell × Cell → Option (Cell × Cell)
  | (live b, vacant) => some (held b, live b)
  | (held b, live c) => if b = c then some (live b, vacant) else none
  | _ => none

def reverse (x : Cell × Cell) := (move x).bind move

theorem flip (p q : Cell × Cell) (h : move p = some q) : move q = some p := by
  obtain ⟨x,y⟩ := p
  cases x <;> cases y <;> simp [move] at h
  · subst q
    simp [move]
  · obtain ⟨rfl,rfl⟩ := h
    rfl

theorem copy (b : Bool) : move (live b,vacant) = some (held b,live b) ∧
    move (held b,live b) = some (live b,vacant) ∧
    move (held b,live (!b)) = none := by cases b <;> exact ⟨rfl,rfl,rfl⟩

theorem adjacent (b : Bool) :
    move (vacant,vacant) = none ∧ move (vacant, live b) = none ∧
    move (live b,held b) = none ∧ move (held b,held b) = none ∧
    move (held b,vacant) = none ∧ move (live b,live b) = none := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

def occupied : Cell → ℕ
  | vacant => 0
  | _ => 1

theorem parity (x y a b : Cell) (h : move (x,y) = some (a,b)) :
    occupied x + occupied y + 1 = occupied a + occupied b ∨
    occupied a + occupied b + 1 = occupied x + occupied y := by
  cases x <;> cases y <;> simp_all [move]
  · obtain ⟨rfl,rfl⟩ := h
    exact Or.inl rfl
  · obtain ⟨rfl,rfl,rfl⟩ := h
    exact Or.inr rfl

def label : Fin 5 → Cell := ![vacant, live false, live true, held false, held true]

def code : Cell → Nat
  | vacant => 0
  | live b => if b then 2 else 1
  | held b => if b then 4 else 3

theorem minimal {C : Type} [Fintype C] (encode : Cell → C) (read : C → Cell)
    (exactRead : ∀ x, read (encode x) = x) : 5 ≤ Fintype.card C := by
  have inj : Function.Injective label := by
    have k : Function.Injective (code ∘ label) := by
      intro i j
      fin_cases i <;> fin_cases j <;> decide
    exact Function.Injective.of_comp k
  have h := Fintype.card_le_of_injective (encode ∘ label)
    ((Function.LeftInverse.injective exactRead).comp inj)
  simpa using h

/-- A product vector in the image of the copying isometry has at most
one nonzero diagonal element. -/
theorem basis (a b c d : ℂ) (off₁ : a*d=0)  :
    a*c=0 ∨ b*d=0 := by
  have h : (a*c)*(b*d)=0 := by rw [show a*c*(b*d)=(a*d)*(b*c) by ring, off₁, zero_mul]
  exact mul_eq_zero.mp h

end Passage
