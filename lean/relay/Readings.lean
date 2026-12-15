import Std

/-! Finite certificates for two choices of a reader. The observation streams
are generated from the ternary update and the marked cycle. No table of
predictions or of admissible histories appears as an input. -/
namespace LocalReports

abbrev State := List Nat
def seed : State := [0,1,0,0,2,1]
def atRole (x : State) (i : Nat) := x[i]?.getD 0
def hit (x : State) (i j : Nat) : State :=
  x.set j ((6 - atRole x i - atRole x j) % 3)
def wrA : List Nat := [0,1,4,0,3,0]
def wrB : List Nat := [0,1,4,3,0,3]
def route : List Nat := [0,1,2,3,4,2,1,0]
def tap (x : State) (i : Nat) := hit x i 5
def newState (x : State) (t : Nat) :=
  hit (wrA.foldl tap x) (atRole route (t%7)) (atRole route (t%7+1))
def cycle := (List.range 56).scanl newState seed
def inputs := cycle.take 56

theorem closes : cycle.getLast? = some seed ∧ inputs.length = 56 ∧
    inputs.Nodup ∧ (inputs.drop 28 = (inputs.take 28).map
      (fun x => x.map (fun i => (3-i)%3))) := by decide +kernel

theorem both : inputs.all (fun x => wrA.foldl tap x == wrB.foldl tap x) = true := by
  decide +kernel

def entrance (r : Nat) (x : State) :=
  (wrA.take (if r == 1 then 1 else 2)).foldl tap x
def index (r : Nat) (x : State) := 3 * atRole x r + atRole x 5
def counts (r : Nat) :=
  let indices := inputs.map (fun x => index r (entrance r x))
  (List.range 9).map (fun i => (indices.filter (· == i)).length)

theorem referenceA : counts 1 = [6,4,4,7,4,10,7,10,4] := by decide +kernel
theorem referenceD : counts 4 = [6,4,4,10,4,7,10,7,4] := by decide +kernel

/-- Singleton symbols 0,1,2 are stored as masks 1,2,4. -/
def masks (r : Nat) :=
  (counts r).map (fun n => if n == 4 then 1 else if n == 7 then 2 else 4)
def record (r : Nat) (table : List Nat) (x : State) := atRole table (index r x)
def changes (read : State → Nat) (row : List State) :=
  (row.zip row.tail).filterMap fun p =>
    if read p.1 == read p.2 then none else some (read p.2)
def block (x : State) (w : List Nat) (t : Nat) :=
  w.scanl tap x ++ [newState x t]
def checkBlock (read : State → Nat) (t : Nat) :=
  let x := inputs[t]?.getD []
  let p := block x wrA t
  let q := block x wrB t
  let u := changes read p
  let v := changes read q
  !(changes read (p.take 6)).isEmpty && !(changes read (q.take 6)).isEmpty &&
  (u.length == v.length) && (((u.zip v).filter fun z => z.1 != z.2).length <= 1)
def checkAll (r : Nat) :=
  let read := record r (masks r)
  (List.range 56).all (checkBlock read)

set_option maxHeartbeats 12000000 in
theorem announcements : checkAll 1 = true ∧ checkAll 4 = true := by decide +kernel

def ring (r : Nat) :=
  let read := record r (masks r)
  (List.range 28).flatMap fun t =>
    let x := inputs[t]?.getD []
    let u := changes read (block x wrA t)
    let v := changes read (block x wrB t)
    (u.zip v).map fun p => p.1 ||| p.2

set_option maxHeartbeats 12000000 in
theorem sizes : (ring 1).length = 125 ∧ (ring 4).length = 120 := by decide +kernel

/-- Last 27 symbols in base 8. The newest symbol is least significant. -/
def windows (obs : List Nat) : List Nat :=
  let step := fun (n x : Nat) => (8*n+x) % (8^27)
  let start := obs.foldl step 0
  (obs.scanl step start).tail
def grid (k : Nat) : Nat := (8^k - 1) / 7
def compatible (a b k : Nat) : Bool :=
  let q := a &&& b
  let w := grid k
  ((q ||| (q >>> 1) ||| (q >>> 2)) &&& w) == w
def apart (xs : List Nat) : Bool :=
  xs.zipIdx.all fun p =>
    (xs.drop (p.2+1)).all fun y => !(compatible p.1 y 27)

set_option maxHeartbeats 12000000 in
theorem separated : apart (windows (ring 1) ++ windows (ring 4)) = true := by
  decide +kernel

/-- Locate positions by counting observed changes since the start of a
block. Position 0 is its first change. -/
def width (r t : Nat) :=
  let read := record r (masks r)
  (changes read (block (inputs[t]?.getD []) wrA t)).length
def assignments (r : Nat) :=
  (List.range 28).flatMap fun t =>
    (List.range (width r t)).map fun j => if j == 0 then t % 7 + 1 else 0

def consistent (k : Nat) (xs : List (Nat × Nat)) : Bool :=
  xs.zipIdx.all fun p =>
    (xs.drop (p.2+1)).all fun y =>
      p.1.2 == y.2 || !(compatible p.1.1 y.1 k)

set_option maxHeartbeats 12000000 in
theorem a_shorter :
    consistent 23 ((windows (ring 1)).zip (assignments 1)) = true := by
  decide +kernel

def position (r t j : Nat) := ((List.range t).map (width r)).sum + j
def window (r t j : Nat) := ((windows (ring r))[position r t j]?).getD 0

set_option maxHeartbeats 12000000 in
theorem shorter_fails :
    width 4 5 ≥ 1 ∧ width 4 6 ≥ 3 ∧
    compatible (window 4 5 0) (window 4 6 2) 26 = true ∧
    width 1 4 ≥ 1 ∧ width 1 5 ≥ 4 ∧
    compatible (window 1 4 0) (window 1 5 3) 22 = true := by decide +kernel

theorem silent_last :
    let row := block (inputs[4]?.getD []) wrA 4
    row[5]? = row[6]? ∧ row[6]? = some [0,2,1,2,2,0] ∧
      row[7]? = some [0,2,0,2,2,0] := by decide +kernel

end LocalReports
