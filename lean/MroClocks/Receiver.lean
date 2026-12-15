import Applications.Routes.Common

/-! The test uses the actual ternary dynamics of both fourteen-contact orders. -/

namespace Organization
namespace Receiver
open CfD.Network

abbrev Triple := CommonDynamics.Triple
abbrev step := CfD.Network.turn

theorem contact (i : Bool) (x : CfD.Network.X) :
    triple (CommonDynamics.advance i x) = step (triple x) :=
  (CommonDynamics.coordinates i x).1

def orbit (x : Triple) : List Triple :=
  let x₁ := step x
  let x₂ := step x₁
  let x₃ := step x₂
  let x₄ := step x₃
  let x₅ := step x₄
  let x₆ := step x₅
  [x, x₁, x₂, x₃, x₄, x₅, x₆, step x₆]

def record (x : Triple) : List Nat :=
  (orbit x).map fun y => if y.1 = 1 then 1 else 0

def representatives : List Triple :=
  [(2,2,2), (2,1,1), (2,1,2), (2,0,1), (2,2,1), (2,0,2), (2,0,0),
   (2,2,0), (2,1,0), (1,1,2), (1,2,0), (1,2,2), (1,2,1), (1,1,1)]

def records := representatives.map record

/-- Choose the fifth test from the first answer. -/
def adaptive (s : List Nat) : List Nat :=
  s.take 4 ++ [s[if s[0]?.getD 0 = 0 then 6 else 4]?.getD 0]

theorem periodic (x : Triple) : step^[8] x = x := CommonDynamics.eight x

theorem complete : ∀ u v w : CfD.History.K, record (u,v,w) ∈ records := by
  decide

theorem size_and_split :
    records.length = 14 ∧ (records.filter (fun s => s[0]? == some 0)).length = 9 := by
  decide

theorem six_fixed : (records.map (List.take 6)).Nodup := by
  decide

theorem five_adaptive : (records.map adaptive).Nodup := by
  decide

end Receiver

end Organization
