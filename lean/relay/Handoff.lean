import Passage
import LocalCue

/-! Local control of a single handover. Each end holds its own redundant
form l, suppressed as a fixed parameter. The word bit and cue reside in
different registers. The opposite site never receives the old word or
direction as a parameter of its interaction. -/
namespace Handoff
open Passage.Cell

set_option genCtorIdx false in
inductive Port
  | source (word : Bool)
  | spent
  | empty
  | received (word : Bool)

open Port

abbrev State := Port × Passage.Cell × Port

def takeIn : Port × Passage.Cell → Option (Port × Passage.Cell)
  | (source b,vacant) => some (spent, live b)
  | (spent,live b) => some (source b,vacant)
  | _ => none

def giveOut : Passage.Cell × Port → Option (Passage.Cell × Port)
  | (live b,empty) => some (held b,received b)
  | (held b,received c) => if b=c then some (live b,empty) else none
  | _ => none

def edge (p : Port) (c : Passage.Cell) : Option (Port × Passage.Cell) :=
  (takeIn (p,c)).or ((giveOut (c,p)).map Prod.swap)

theorem symmetric (p : Port) (c : Passage.Cell) :
    (edge p c).bind (fun z => edge z.1 z.2) =
      (edge p c).map (fun _ => (p,c)) := by
  cases p <;> cases c <;> try rfl
  · rename_i b
    cases b <;> rfl
  · rename_i b a
    cases b <;> cases a <;> rfl

def first (s : State) := (edge s.1 s.2.1).map fun z => (z.1,z.2,s.2.2)
def last (s : State) := (edge s.2.2 s.2.1).map fun z => (s.1,z.2,z.1)

def initial (b : Bool) : State := (source b,vacant,empty)
def relay (b : Bool) : State := (spent,live b,empty)
def finalState (b : Bool) : State := (spent,held b,received b)

theorem path (b : Bool) :
    first (initial b) = some (relay b) ∧ last (initial b) = none ∧
    first (relay b) = some (initial b) ∧ last (relay b) = some (finalState b) ∧
    first (finalState b) = none ∧ last (finalState b) = some (relay b) := by
  cases b <;> exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem reject (x : Port) (h : ∀ b, x ≠ source b) :
    first (x,vacant,empty) = none ∧ last (x,vacant,empty) = none := by
  cases x with
  | source b => exact False.elim (h b rfl)
  | _ => exact ⟨rfl,rfl⟩

theorem orientation (a b : Port) (m : Passage.Cell) :
    first (b,m,a) = (last (a,m,b)).map (fun s => (s.2.2,s.2.1,s.1)) := by
  simp [first,last,Function.comp_def]

open LocalCue

/-- Relevant local values before and after a genuine release. -/
theorem release (l : Nat) (hl : l=1 ∨ l=2) :
    cueA (l,0,0) 1 = true ∧ cueD (3-l,l,0) 1 = true ∧
    turnA (l,0,0) (l,0,l) 1 = 0 ∧
    turnD (3-l,l,0) (3-l,l,l) 1 = 0 ∧
    (6-(3-l)-0)%3 = l := by
  rcases hl with rfl|rfl <;> decide

end Handoff
