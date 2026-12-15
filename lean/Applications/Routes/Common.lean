import CfD

/-! Exact uncertainty due to unreported route choices. All maps below are
derived from the two fourteen-contact words in CfD.Network. -/
namespace CommonDynamics
open CfD.Network CfD.Network.Route CfD.History

abbrev Triple := K × K × K

def outer (x : X) : K := x.2.2.2.1
def charge (x : X) : K := outer x + x.2.2.2.2 - x.2.2.1

/-- The third field retains c exactly on the exceptional fixed triples. -/
def key (x : X) : Triple × K × K :=
  (triple x, charge x, if turn (triple x) = triple x then outer x else 0)

def reflectC (i : Bool) (t : Triple) (c : K) : K :=
  if i then t.2.1 + t.2.2 - c else -t.2.1 - c

def advance (i : Bool) (x : X) : X := next (pair A B i) x

set_option maxHeartbeats 12000000 in
theorem coordinates (i : Bool) (x : X) :
    triple (advance i x) = turn (triple x) ∧
    charge (advance i x) = charge x ∧
    outer (advance i x) = reflectC i (triple x) (outer x) := by
  obtain ⟨u,v,w,c,d⟩ := x
  revert u v w c d
  cases i <;> decide

theorem eight (t : Triple) : turn^[8] t = t := by
  obtain ⟨u,v,w⟩ := t
  revert u v w
  decide

theorem fixed_iff (t : Triple) :
    turn t = t ↔ t.1 = t.2.1 ∧ t.2.1 = t.2.2 := by
  obtain ⟨u,v,w⟩ := t
  revert u v w
  decide

def evolve (z : Triple × K × K) : Triple × K × K :=
  (turn z.1, z.2.1, if turn z.1 = z.1 then -z.1.1 - z.2.2 else 0)

theorem key_step (i : Bool) (x : X) : key (advance i x) = evolve (key x) := by
  obtain ⟨a,b,c⟩ := coordinates i x
  have h : ∀ u v w s : K,
      let t := (u,v,w)
      (if turn (turn t) = turn t then reflectC i t s else 0) =
      (if turn t = t then -u - (if turn t = t then s else 0) else 0) := by
    cases i <;> decide
  simp only [key, a, b, c, evolve]
  exact congrArg (fun k => (turn (triple x), charge x, k))
    (h x.1 x.2.1 x.2.2.1 (outer x))

theorem key_path (is : List Bool) (x : X) :
    key (iterateAB is x) = evolve^[is.length] (key x) := by
  induction is generalizing x with
  | nil => rfl
  | cons i is ih =>
    rw [iterate_cons, ih, List.length_cons, Function.iterate_succ_apply, ← key_step i]
    rfl

theorem same_triple {x y : X} (h : key x = key y) : triple x = triple y :=
  congrArg (fun k : Triple × K × K => k.1) h

theorem coordinates_determine {x y : X} (h : key x = key y) (c : outer x = outer y) :
    x = y := by
  obtain ⟨u,v,w,a,d⟩ := x
  obtain ⟨p,q,r,b,f⟩ := y
  simp only [key, triple, charge, outer, Prod.mk.injEq] at h
  change a = b at c
  obtain ⟨⟨rfl, rfl, rfl⟩, e, _⟩ := h
  subst b
  have : d = f := add_left_cancel (sub_left_inj.mp e)
  rw [this]

def thirdC (i j k : Bool) (t : Triple) (c : K) : K :=
  reflectC k (turn (turn t)) (reflectC j (turn t) (reflectC i t c))

set_option maxHeartbeats 8000000 in
theorem covers (t : Triple) (c a : K) (h : turn t ≠ t) :
    ∃ i j k : Bool, thirdC i j k t c = a := by
  obtain ⟨u,v,w⟩ := t
  revert h
  revert u v w c a
  decide

theorem three_outer (i j k : Bool) (x : X) :
    outer (iterateAB [i,j,k] x) = thirdC i j k (triple x) (outer x) := by
  change outer (advance k (advance j (advance i x))) = _
  rw [(coordinates _ _).2.2, (coordinates _ _).1, (coordinates _ _).2.2,
      (coordinates _ _).1, (coordinates _ _).2.2]
  rfl

/-- Exactly the full fibre, even on the exceptional triples. -/
theorem three_reach (x y : X) :
    (∃ i j k : Bool, iterateAB [i,j,k] x = y) ↔ key y = evolve^[3] (key x) := by
  constructor
  · rintro ⟨i,j,k,rfl⟩
    exact key_path [i,j,k] x
  intro h
  have same (i j k : Bool) : key (iterateAB [i,j,k] x) = key y :=
    (key_path [i,j,k] x).trans h.symm
  by_cases ht : turn (triple x) = triple x
  · let z := iterateAB [false,false,false] x
    have hz : turn (triple z) = triple z := by
      change turn (triple (iterateAB _ _)) = triple (iterateAB _ _)
      rw [all_AB]
      change turn (turn (turn (turn (triple x)))) = turn (turn (turn (triple x)))
      simp only [ht]
    have e : key z = key y := same _ _ _
    have et : triple z = triple y := same_triple e
    have ec := congrArg (fun k : Triple × K × K => k.2.2) e
    simp only [key, ← et, hz, ite_true] at ec
    exact ⟨false,false,false,coordinates_determine e ec⟩
  obtain ⟨i,j,k,eq⟩ := covers _ (outer x) (outer y) ht
  exact ⟨i,j,k,coordinates_determine (same i j k) ((three_outer i j k x).trans eq)⟩

def agrees {Y : Type*} (q : X → Y) : Prop :=
  ∀ x s t, List.length s = List.length t → q (iterateAB s x) = q (iterateAB t x)

def atThree {Y : Type*} (q : X → Y) : Prop :=
  ∀ x i j k l m n, q (iterateAB [i,j,k] x) = q (iterateAB [l,m,n] x)

def descends {Y : Type*} (q : X → Y) : Prop :=
  ∀ x y, key x = key y → q x = q y

theorem three_suffice {Y : Type*} (q : X → Y) : atThree q ↔ descends q := by
  constructor
  · intro h x y e
    let z := back A (back A (back A x))
    have pre : iterateAB [false,false,false] z = x := by
      have h (a : X) : next (pair A B false) (back A a) = a := (inverse A a).2
      unfold z
      rw [iterate_cons, h, iterate_cons, h, iterate_cons, h]
      rfl
    have hy := e.symm.trans ((three_reach z x).mp ⟨false,false,false,pre⟩)
    obtain ⟨i,j,k,eq⟩ := (three_reach z y).mpr hy
    exact (congrArg q pre.symm).trans ((h z false false false i j k).trans (congrArg q eq))
  · intro h x i j k l m n
    apply h
    rw [key_path, key_path]
    rfl

/-- Maximal common information for all horizons, for arbitrary query codomain. -/
theorem maximal {Y : Type*} (q : X → Y) : agrees q ↔ descends q := by
  constructor
  · intro h
    exact (three_suffice q).mp fun x _ _ _ _ _ _ => h x _ _ rfl
  · intro h x s t e
    apply h
    rw [key_path, key_path, e]

end CommonDynamics
