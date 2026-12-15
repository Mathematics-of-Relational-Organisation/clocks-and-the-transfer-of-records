import Applications.Routes.Catalogue

/-! Complete selection argument on the catalogue. No choice of a sufficient
group, rule for a past answer, or bound on a memory size is a hypothesis. -/
namespace CommonDynamics
open CfD.Network CfD.Network.Route CfD.History

theorem add_hit (x y : X) (i : Edge) : hit (x+y) i = hit x i + hit y i := by
  have h : ∀ a b c d : K, -(a+b)-(c+d) = (-a-c)+(-b-d) := by decide
  obtain ⟨u,v,w,c,d⟩ := x
  obtain ⟨s,t,z,f,j⟩ := y
  cases i <;> simp only [hit, Prod.mk_add_mk, h]

theorem add_run (g : Order) (x y : X) : result g (x+y) = result g x + result g y := by
  unfold result run
  induction g generalizing x y with
  | nil => rfl
  | cons i g ih => rw [List.foldl_cons, add_hit, ih]; rfl

def multiple (a : K) (x : X) : X := if a = 0 then 0 else if a = 1 then x else x+x

set_option maxHeartbeats 3000000 in
theorem span (u v w c d : K) :
    (u,v,w,c,d) = multiple u (1,0,0,0,0) + multiple v (0,1,0,0,0) +
      multiple w (0,0,1,0,0) + multiple c (0,0,0,1,0) + multiple d (0,0,0,0,1) := by
  revert u v w c d
  decide

theorem table_ext {Y : Type} [AddCommGroup Y] {f g : X → Y}
    (hf : ∀ x y, f (x+y) = f x + f y) (hg : ∀ x y, g (x+y) = g x + g y)
    (eq : table f = table g) (x : X) : f x = g x := by
  have mul (a : K) (z : X) (p : f z = g z) : f (multiple a z) = g (multiple a z) := by
    have zf : f 0 = 0 := by simpa using hf 0 0
    have zg : g 0 = 0 := by simpa using hg 0 0
    unfold multiple
    split
    · rw [zf,zg]
    split
    · exact p
    rw [hf,hg,p]
  simp only [table, units, List.map_cons, List.map_nil, List.cons.injEq, and_true] at eq
  obtain ⟨a,b,c,d,e⟩ := eq
  obtain ⟨u,v,w,i,j⟩ := x
  rw [span u v w i j]
  simp only [hf, hg, mul u _ a, mul v _ b, mul w _ c, mul i _ d, mul j _ e]

theorem check_one {g : Order} (mem : g ∈ catalogue) : test g = true :=
  List.all_eq_true.mp checked g mem

theorem class_AB {g : Order} (mem : g ∈ catalogue) (h : signature g = 70) :
    g = word A ∨ g = word B := by
  simpa only [test, h, ite_true, decide_eq_true_eq] using check_one mem

theorem class_closed {g : Order} (mem : g ∈ catalogue) (h : signature g = 146) :
    ∀ x, front (result g x) = closedPair x := by
  have t : table (front ∘ result g) = table closedPair := by
    simpa [test, h] using check_one mem
  apply table_ext _ _ t
  · intro x y
    simp only [Function.comp_apply, add_run]
    rfl
  intro x y
  have law : ∀ a b c d : K, -(a+b)-(c+d) = (-a-c)+(-b-d) := by decide
  simp only [closedPair, Prod.fst_add, Prod.snd_add, Prod.mk_add_mk, law]

theorem other_classes {g : Order} (mem : g ∈ catalogue)
    (a : signature g ≠ 70) (b : signature g ≠ 146) (x : X) :
    result g x = result (representative (signature g)) x := by
  apply table_ext (add_run _) (add_run _)
  simpa only [test, ite_eq_right a, ite_eq_right b, decide_eq_true_eq] using check_one mem

def follow (s : List Order) (x : X) := s.foldl run x

def valid (M : Order → Prop) := ∀ g, M g → g ∈ catalogue

def different (M : Order → Prop) :=
  ∃ g h x, M g ∧ M h ∧ result g x ≠ result h x

def responsive (M : Order → Prop) :=
  ∃ s : List Order, (∀ g ∈ s, M g) ∧ ∃ x y : X,
    inc x ≠ 0 ∧ front x = front y ∧ bit (follow s x) ≠ bit (follow s y)

def uniform (M : Order → Prop) :=
  ∀ g h, M g → M h → signature g = signature h

def exactlyAB (M : Order → Prop) := ∀ g, M g ↔ g = word A ∨ g = word B

theorem closed_unresponsive {M : Order → Prop} (v : valid M)
    (flat : ∀ g, M g → signature g = 146) : ¬ responsive M := by
  rintro ⟨s,ms,x,y,live,eq,h⟩
  have e : front (follow s x) = front (follow s y) := by
    clear h live
    induction s generalizing x y with
    | nil => exact eq
    | cons g s ih =>
      have m := ms g List.mem_cons_self
      apply ih (fun k k' => ms k (List.mem_cons_of_mem _ k')) (result g x) (result g y)
      rw [class_closed (v g m) (flat g m), class_closed (v g m) (flat g m)]
      unfold front at eq
      obtain ⟨a,b⟩ := Prod.mk.inj eq
      simp only [closedPair, a, b]
  exact h (congrArg (fun a : K × K => if a.1 = 1 then 1 else 0) e)

theorem necessary {M : Order → Prop} (v : valid M) (d : different M)
    (r : responsive M) (u : uniform M) : exactlyAB M := by
  obtain ⟨g,h,x,mg,mh,ne⟩ := d
  have sig : signature g = 70 := by
    by_contra a
    have b : signature g ≠ 146 :=
      fun e => closed_unresponsive v (fun k mk => (u k g mk mg).trans e) r
    have e := u g h mg mh
    apply ne
    rw [other_classes (v g mg) a b, other_classes (v h mh) (e ▸ a) (e ▸ b), e]
  have only (k : Order) (mk : M k) := class_AB (v k mk) ((u k g mk mg).trans sig)
  intro k
  refine ⟨only k, ?_⟩
  have neq : g ≠ h := fun e => ne (congrArg (fun j => result j x) e)
  rcases only g mg with rfl | rfl <;> rcases only h mh with rfl | rfl <;>
    first | exact (neq rfl).elim | rintro (rfl|rfl) <;> assumption

theorem selection (M : Order → Prop) :
    valid M ∧ different M ∧ responsive M ∧ uniform M ↔ exactlyAB M := by
  constructor
  · rintro ⟨v,d,r,u⟩
    exact necessary v d r u
  intro h
  have a := (h (word A)).mpr (Or.inl rfl)
  have b := (h (word B)).mpr (Or.inr rfl)
  refine ⟨?_, ⟨word A, word B, origin, a, b, by decide⟩, ?_, ?_⟩
  · intro g m
    rcases (h g).mp m with rfl|rfl
    · exact members.1
    · exact members.2
  · refine ⟨[word A], ?_, p₀,p₂, by decide, rfl, by decide⟩
    simpa using a
  · intro g k m n
    rcases (h g).mp m with rfl|rfl <;> rcases (h k).mp n with rfl|rfl <;>
      simp only [special.1,special.2]

end CommonDynamics
