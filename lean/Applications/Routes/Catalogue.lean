import Applications.Routes.Common

/-! Five departures from b. Each block below ends back at b, temporarily
including a→b after the last arrival at a. Replace that last a→b by the
actual delivery and reply. No receiver, history or map filter enters here. -/
namespace CommonDynamics
open CfD.Network CfD.Network.Route CfD.Network.Edge CfD.History

abbrev Order := List Edge
def U : Order := [ba,ab]
def V : Order := [bc,cd,da,ab]
def W : Order := [bd,da,ab]
def L : Order := [bc,cd,db]
def R : Order := [bd,db]

def closeWord (blocks : List Order) : Order :=
  [ab] ++ blocks.flatten.dropLast ++ [ae,ea]

/-- Shuffle the two U blocks into three departures via d. Four interleavings
end in U. The remaining six can end the word exactly when z exits via a. -/
def shuffle (x y z : Order) : List Order :=
  ([[U,x,y,z,U], [x,U,y,z,U], [x,y,U,z,U], [x,y,z,U,U]] ++
    if z = V ∨ z = W then
      [[U,U,x,y,z], [U,x,U,y,z], [U,x,y,U,z],
       [x,U,U,y,z], [x,U,y,U,z], [x,y,U,U,z]]
    else []).map closeWord

def catalogue : List Order :=
  shuffle V R R ++ shuffle R V R ++ shuffle R R V ++
  shuffle W L R ++ shuffle W R L ++ shuffle L W R ++
  shuffle R W L ++ shuffle L R W ++ shuffle R L W

theorem size : catalogue.length = 54 := by decide

set_option maxHeartbeats 12000000 in
theorem no_repetitions : catalogue.Nodup := by decide

set_option maxHeartbeats 12000000 in
theorem multiplicities (e : Edge) :
    catalogue.all (fun g => decide (g.count e = countWord.count e)) = true := by
  cases e <;> decide

theorem members : word A ∈ catalogue ∧ word B ∈ catalogue := by decide

def p₀ : X := (0,1,0,0,0)
def p₁ : X := (0,1,1,2,2)
def p₂ : X := (0,1,2,2,0)

def bit (x : X) : ℕ := if x.1 = 1 then 1 else 0

def sample (g : Order) (x : X) : ℕ :=
  let y := run x g
  let z := run y g
  4 * bit y + 2 * bit z + bit (run z g)

def signature (g : Order) : ℕ :=
  64 * sample g p₀ + 8 * sample g p₁ + sample g p₂

theorem special : signature (word A) = 70 ∧ signature (word B) = 70 := by decide

def units : List X :=
  [(1,0,0,0,0), (0,1,0,0,0), (0,0,1,0,0), (0,0,0,1,0), (0,0,0,0,1)]

def table {Y : Type} (f : X → Y) := units.map f

def result (g : Order) (x : X) := run x g
def front (x : X) := (x.1,x.2.1)
def closedPair (x : X) := (-x.1 - x.2.1, x.1)

/-- Pick the first representative by its nine bits alone. -/
def representative (n : ℕ) : Order :=
  (catalogue.find? fun g => signature g == n).getD []

/-- Inspect the exceptional values and compare all other maps with
their representative on the five unit vectors. -/
def test (g : Order) : Bool :=
  if signature g = 70 then decide (g = word A ∨ g = word B)
  else if signature g = 146 then decide (table (front ∘ result g) = table closedPair)
  else decide (table (result g) = table (result (representative (signature g))))

set_option maxHeartbeats 12000000 in
theorem checked : catalogue.all test = true := by decide

end CommonDynamics
