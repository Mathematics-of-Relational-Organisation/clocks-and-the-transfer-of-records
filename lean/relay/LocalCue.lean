import Readings

/-! Two independent machines. No use of an unobserved contact, writer,
block number, owner's identity or number of silent samples. -/
namespace LocalCue
open LocalReports

abbrev View := Nat × Nat × Nat
abbrev Memory := Fin 4 × Fin 3

def viewA (x : State) : View := (atRole x 0,atRole x 1,atRole x 5)
def viewD (x : State) : View := (atRole x 3,atRole x 4,atRole x 5)
def activeA (x : View) : Bool := x.1 != 0 && x.2.1 == 0
def activeD (x : View) : Bool := x.1 + x.2.1 == 3

def cueA (x : View) (q : Fin 4) : Bool := activeA x && x.2.2 == 0 && q == 1
def cueD (x : View) (q : Fin 3) : Bool := activeD x && x.2.2 == 0 && q == 1

def turnA (x y : View) (q : Fin 4) : Fin 4 :=
  if !activeA x then q else
  match x.1*x.2.2%3, x.1*y.2.2%3 with
  | 0,1 => match q with | 0 => 1 | 1 => 0 | _ => q
  | 0,2 => q+1
  | 1,0 => match q with | 0 => 2 | 2 => 3 | 3 => 0 | _ => q
  | 1,2 => match q with | 1 => 2 | 2 => 1 | _ => q
  | _,_ => q

def turnD (x y : View) (q : Fin 3) : Fin 3 :=
  if !activeD x then q else
  if !activeD y then (match q with | 0 => 2 | 2 => 0 | _ => q) else
  if x.2.2 == 0 && y.2.2 != 0 then (match q with | 0 => 1 | 1 => 0 | _ => q)
  else q

def advance (q : Memory) (p : State × State) : Memory :=
  (turnA (viewA p.1) (viewA p.2) q.1, turnD (viewD p.1) (viewD p.2) q.2)

def path (t : Nat) (w : List Nat) := block (inputs[t]?.getD []) w t

def pairs (t : Nat) (w : List Nat) :=
  let xs := path t w
  xs.zip xs.tail

def pass (q : Memory) (t : Nat) := (pairs t wrA).foldl advance q
def starts := (List.range 56).scanl pass (0,0)

/-- Compare both writers at the same actual entrance, including the
postcondition needed to compose arbitrary choices. -/
def score (t : Nat) (w : List Nat) : Bool :=
  let ps := pairs t w
  let qs := ps.scanl advance (starts[t]?.getD (0,0))
  ps.length == 7 && qs.length == 8 && qs.getLast? == starts[t+1]? &&
    (ps.zip qs).zipIdx.all fun row =>
      let p := row.1.1
      let x := p.1
      let q := row.1.2
      let due := t%28 == 10 && row.2+1 == (if w == wrA then 5 else 6)
      cueA (viewA x) q.1 == due && cueD (viewD x) q.2 == due &&
        (!due || (advance q p == (0,0) && w[row.2]? == some 3 && p.2 == tap x 3 &&
          atRole p.2 5 == atRole x 0 && atRole p.2 5 == atRole x 4))

set_option maxHeartbeats 100000000 in
theorem coverage : starts.length = 57 ∧ starts.getLast? = some (0,0) ∧
    (List.range 56).all (fun t => [wrA,wrB].all (score t)) = true := by
  decide +kernel

def samples (f : State → View) (n : Nat) := (path n wrA).map f

set_option maxHeartbeats 10000000 in
theorem runs :
    ((samples viewA 9).drop 3 ++ (samples viewA 10).drop 1).take 9 =
      [0,1,0,1,1,0,0,1,0].map (fun h => (2,0,h)) ∧
    ((samples viewD 10).drop 2).take 3 = [0,1,0].map (fun h => (1,2,h)) ∧
    ((samples viewD 19).drop 1).take 3 = [0,1,0].map (fun h => (1,2,h)) := by
  decide +kernel

end LocalCue
