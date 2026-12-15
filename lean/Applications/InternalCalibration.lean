import Applications.Delivery

/-! Volume VI, §§5.3–5.5. A label that stops acting after preparation lets
a participant calibrate two response coordinates. All observations are
probabilities. The same response on the two trial classes is an input. -/
namespace DistinctionsDynamics.InternalCalibration
open DistinctionsCore Delivery Matrix Complex
noncomputable section

/-- A compressed effect need not be a projection. The first two entries
are diagonal. The sign convention is fixed by Delivery.block. -/
def form (a b x k : ℝ) : Pair :=
  !![a, (x : ℂ) - I*k/2; (x : ℂ) + I*k/2, b]

def response (a b k q h : ℝ) := (1-q)*a + q*b + h*k

theorem read_effect (ρ : State (Fin 2)) (q h a b x k : ℝ)
    (state : ρ.M = block q h) :
    reading ρ (form a b x k) = (response a b k q h : ℂ) := by
  simp only [reading, state, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
    Fin.sum_univ_two]
  apply Complex.ext <;> simp [form, block, response, Complex.mul_re, Complex.mul_im]
  ring

theorem terminal_effect (u v : ℝ) :
    (row u v)ᴴ * row u v = form (v^2) (u^2) 0 (2*u*v) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Delivery.row,form,Matrix.mul_apply,Matrix.conjTranspose_apply] <;> ring_nf
  simp

theorem terminal_reading (u v q h : ℝ) :
    response (v^2) (u^2) (2*u*v) q h = observe u v (q,h) := by
  unfold response observe
  ring

/-- Pull E ⊗ P back along |j⟩ ↦ |j,j⟩. -/
def labelled (E P : Pair) : Pair := fun i j => E i j * P i j

theorem label_compression (E P : Pair) (i j : Fin 2) :
    (Matrix.kronecker E P) (i,i) (j,j) = labelled E P i j := rfl

theorem label_readings (ρ : State (Fin 2)) (p g a b x k : ℝ)
    (state : ρ.M = block p g) :
    let E := form a b x k
    reading ρ (labelled E (1-occupation)) = ((1-p)*a : ℂ) ∧
    reading ρ (labelled E occupation) = (p*b : ℂ) ∧
    reading ρ (labelled E link) = (g*k : ℂ) := by
  dsimp only
  have z : labelled (form a b x k) (1-occupation) = form a 0 0 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [labelled,form,occupation]
  have o : labelled (form a b x k) occupation = form 0 b 0 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [labelled,form,occupation]
  have h : labelled (form a b x k) link = form 0 0 x k := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [labelled,form,link]
  rw [z,o,h,read_effect ρ _ _ _ _ _ _ state, read_effect ρ _ _ _ _ _ _ state,
    read_effect ρ _ _ _ _ _ _ state]
  simp [response]

theorem preparation (t : ℝ) :
    let p := Real.sin t ^ 2
    let g := Real.cos t * Real.sin t
    1-p = Real.cos t ^ 2 ∧ g^2 = p*(1-p) := by
  dsimp only
  have e : 1 - Real.sin t ^ 2 = Real.cos t ^ 2 := by linarith [Real.sin_sq_add_cos_sq t]
  rw [e]
  exact ⟨rfl, by ring⟩

/-- The coefficient uses the observed contrast, with no supplied angle. -/
def calibrated (a b d q z : ℝ) := (1-q)*a+q*b+z*d

theorem cancel_write (a b k q h g : ℝ) (hg : g ≠ 0) :
    response a b k q h = calibrated a b (g*k) q (h/g) := by
  unfold response calibrated
  field_simp

/-- Both the signal scale and the input coherence may be unknown.
The normalized intercepts use only the tag populations. -/
theorem identifiable_reading {p g : ℝ} (hp : p ≠ 0) (hp' : 1-p ≠ 0) (hg : g ≠ 0)
    (q h a b k : ℝ) :
    response a b k q h =
      calibrated ((1-p)*a/(1-p)) (p*b/p) (g*k) q (h/g) := by
  rw [mul_div_cancel_left₀ _ hp', mul_div_cancel_left₀ _ hp, cancel_write a b k q h g hg]

theorem recover_populations {p : ℝ} (hp : p ≠ 0) (hp' : 1-p ≠ 0) (a b : ℝ) :
    (1-p)*a/(1-p) = a ∧ p*b/p = b := by
  constructor <;> field_simp

/-- All three entries are obtained from the calibration runs. -/
structure Test where
  a : ℝ
  b : ℝ
  d : ℝ

def weight (T : Test) (q z : ℝ) := calibrated T.a T.b T.d q z

structure Equation where
  x : ℝ
  y : ℝ
  rhs : ℝ

def holds (L : Equation) (q z : ℝ) := L.x*q + L.y*z = L.rhs

/-- Use raw weights for the numerator and the clock event separately. -/
def constraint (N C : Test) (p : ℝ) : Equation :=
  ⟨N.b-N.a-p*(C.b-C.a), N.d-p*C.d, p*C.a-N.a⟩

theorem conditional (N C : Test) (p q z : ℝ) (available : 0 < weight C q z) :
    weight N q z / weight C q z = p ↔ holds (constraint N C p) q z := by
  rw [div_eq_iff (ne_of_gt available)]
  simp only [weight,calibrated,holds,constraint]
  constructor <;> intro h <;> linarith

def det (L R : Equation) := L.x * R.y - R.x * L.y

def population (L R : Equation) := (L.rhs * R.y - R.rhs * L.y) / det L R
def ratio (L R : Equation) := (L.x * R.rhs - R.x * L.rhs) / det L R

theorem solve_pair {L R : Equation} {q z : ℝ} (l : holds L q z) (r : holds R q z)
    (independent : det L R ≠ 0) :
    population L R = q ∧ ratio L R = z := by
  unfold holds at l r
  unfold population ratio
  rw [div_eq_iff independent, div_eq_iff independent, ← l, ← r]
  unfold det
  constructor <;> ring

def prediction (L R : Equation) (N C : Test) :=
  weight N (population L R) (ratio L R) / weight C (population L R) (ratio L R)

theorem forecast_two (N₁ C₁ N₂ C₂ N₃ C₃ : Test) (p₁ p₂ q z : ℝ)
    (c₁ : 0 < weight C₁ q z) (c₂ : 0 < weight C₂ q z) (c₃ : 0 < weight C₃ q z)
    (first : weight N₁ q z / weight C₁ q z = p₁)
    (second : weight N₂ q z / weight C₂ q z = p₂)
    (independent : det (constraint N₁ C₁ p₁) (constraint N₂ C₂ p₂) ≠ 0) :
    let L := constraint N₁ C₁ p₁
    let R := constraint N₂ C₂ p₂
    0 < weight C₃ (population L R) (ratio L R) ∧
    prediction L R N₃ C₃ = weight N₃ q z / weight C₃ q z := by
  obtain ⟨pop,scale⟩ := solve_pair ((conditional _ _ _ _ _ c₁).mp first)
    ((conditional _ _ _ _ _ c₂).mp second) independent
  dsimp only [prediction]
  rw [pop,scale]
  exact ⟨c₃,rfl⟩


/-! A three-site clock. Its middle and final weights determine the first
two moments, independently of the unknown distribution on the first sweep. -/
def source (p : ℝ) := (1-p)^2
def middle (p : ℝ) := 2*p*(1-p)
def last (p : ℝ) := p^2

theorem clock_moments (p : ℝ) :
    source p + middle p + last p = 1 ∧ middle p/2 + last p = p ∧ last p = p^2 := by
  unfold source middle last
  exact ⟨by ring, by ring, rfl⟩

variable {ι : Type} [Fintype ι]

def avg (w x : ι → ℝ) := ∑ i, w i * x i

theorem variance (w x : ι → ℝ) (total : ∑ i, w i = 1) :
    avg w (fun i => last (x i)) - (avg w (fun i => middle (x i))/2 +
        avg w (fun i => last (x i)))^2 =
      ∑ i, w i * (x i - avg w x)^2 := by
  have m : avg w (fun i => middle (x i))/2 + avg w (fun i => last (x i)) = avg w x := by
    unfold avg
    rw [Finset.sum_div, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    unfold middle last
    ring
  rw [m]
  symm
  calc
    _ = ∑ i, (w i * last (x i) - (w i * x i) * (2 * avg w x) + w i * (avg w x)^2) := by
      apply Finset.sum_congr rfl
      intro i _
      unfold last
      ring
    _ = _ := by
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib,
        ← Finset.sum_mul, ← Finset.sum_mul, total]
      unfold avg
      ring

theorem sharp_clock (w x : ι → ℝ) (total : ∑ i, w i = 1) (pos : ∀ i, 0 < w i) :
    avg w (fun i => last (x i)) = (avg w (fun i => middle (x i))/2 +
      avg w (fun i => last (x i)))^2 ↔ ∀ i, x i = avg w x := by
  rw [← sub_eq_zero, variance w x total]
  have h (i : ι) (_ : i ∈ Finset.univ) : 0 ≤ w i * (x i - avg w x)^2 :=
    mul_nonneg (pos i).le (sq_nonneg _)
  rw [Finset.sum_eq_zero_iff_of_nonneg h]
  simp [ne_of_gt (pos _), sub_eq_zero]

theorem sharp_phase {x y : ℝ} (hx : 0 ≤ x) (hx' : x ≤ Real.pi/2)
    (hy : 0 ≤ y) (hy' : y ≤ Real.pi/2) (same : Real.sin x ^ 2 = Real.sin y ^ 2) :
    x = y := by
  have p := Real.pi_pos
  have a := Real.sin_nonneg_of_nonneg_of_le_pi hx (by linarith)
  have b := Real.sin_nonneg_of_nonneg_of_le_pi hy (by linarith)
  have eq : Real.sin x = Real.sin y := by nlinarith
  exact Real.strictMonoOn_sin.injOn ⟨by linarith, hx'⟩ ⟨by linarith, hy'⟩ eq

theorem clock_order {x y : ℝ} (hx : 0 < x) (hy : y < 1) (lt : x < y) :
    0 < source x * middle y - source y * middle x ∧
    0 < middle x * last y - middle y * last x ∧
    0 < source x * last y - source y * last x := by
  have a : 0 < 1-x := by linarith
  have b : 0 < 1-y := by linarith
  have c : 0 < y-x := by linarith
  have d : 0 < y := by linarith
  unfold source middle last
  refine ⟨?_,?_,?_⟩
  · convert mul_pos (mul_pos (mul_pos (by norm_num : (0:ℝ)<2) a) b) c using 1
    ring
  · convert mul_pos (mul_pos (mul_pos (by norm_num : (0:ℝ)<2) hx) d) c using 1
    ring
  · convert mul_pos c (add_pos (mul_pos a d) (mul_pos b hx)) using 1
    ring

def cosineSum (w φ : ι → ℝ) := ∑ i, w i * Real.cos (φ i)
def sineSum (w φ : ι → ℝ) := ∑ i, w i * Real.sin (φ i)

theorem pair_sum (a b φ : ι → ℝ) :
    (∑ i, ∑ j, (a i*b j-a j*b i) * Real.sin (φ j-φ i)) =
      2*(cosineSum a φ * sineSum b φ - cosineSum b φ * sineSum a φ) := by
  have basic (f g : ι → ℝ) :
      ∑ i, ∑ j, f i*g j*Real.sin (φ j-φ i) =
        cosineSum f φ*sineSum g φ - cosineSum g φ*sineSum f φ := by
    unfold cosineSum sineSum
    rw [mul_comm (∑ i, g i * Real.cos (φ i)), Finset.sum_mul, Finset.sum_mul,
      ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j _
    rw [Real.sin_sub]
    ring
  calc
    _ = (∑ i, ∑ j, a i*b j * Real.sin (φ j-φ i)) -
          ∑ i, ∑ j, b i*a j * Real.sin (φ j-φ i) := by
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro i _
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro j _
      ring
    _ = _ := by rw [basic, basic]; ring

theorem ordered_bins (a b φ : ι → ℝ)
    (order : ∀ i j, φ i < φ j → a j*b i < a i*b j)
    (width : ∀ i j, φ j - φ i < Real.pi)
    (varies : ∃ i j, φ i < φ j) :
    0 < cosineSum a φ * sineSum b φ - cosineSum b φ * sineSum a φ := by
  let term := fun i j => (a i*b j-a j*b i) * Real.sin (φ j-φ i)
  have pos (i j : ι) (h : φ i < φ j) : 0 < term i j :=
    mul_pos (sub_pos.mpr (order i j h))
      (Real.sin_pos_of_pos_of_lt_pi (sub_pos.mpr h) (width i j))
  have nn (i j : ι) : 0 ≤ term i j := by
    rcases lt_trichotomy (φ i) (φ j) with h|h|h
    · exact (pos i j h).le
    · simp [term,h]
    · have symm : term i j = term j i := by
        unfold term
        rw [← neg_sub (φ i) (φ j), Real.sin_neg]
        ring
      exact symm.symm ▸ (pos j i h).le
  obtain ⟨i,j,h⟩ := varies
  have s : 0 < ∑ k, ∑ l, term k l := by
    apply Finset.sum_pos' (fun k _ => Finset.sum_nonneg (fun l _ => nn k l))
    exact ⟨i,Finset.mem_univ _,Finset.sum_pos' (fun l _ => nn i l)
      ⟨j,Finset.mem_univ _,pos i j h⟩⟩
  unfold term at s
  rw [pair_sum] at s
  linarith


/-- A binary clock probability in the interior of its range also
arises as a nontrivial mixture of two other phases. -/
theorem binary_ambiguity {a x b : ℝ} (lo : a < x) (hi : x < b) :
    ∃ w : ℝ, 0 < w ∧ w < 1 ∧ x = (1-w)*a + w*b := by
  have h : 0 < b-a := by linarith
  refine ⟨(x-a)/(b-a), div_pos (by linarith) h, (div_lt_one h).mpr (by linarith), ?_⟩
  field_simp
  ring

/-- Equal ordered-contact counts cannot justify using a terminal
column as the corresponding row. Remove the phase i^j at position j. -/
abbrev Four := ℝ × ℝ × ℝ × ℝ

def rotate (c : ℝ) (z : Four) : Four :=
  (z.1, c*z.2.1-c*z.2.2.1, c*z.2.1+c*z.2.2.1, z.2.2.2)

def firstTurn (z : Four) : Four := (-z.2.1,z.1,z.2.2.1,z.2.2.2)
def lastTurn (z : Four) : Four := (z.1,z.2.1,-z.2.2.2,z.2.2.1)

def routeOne (c : ℝ) (z : Four) := lastTurn (rotate c (firstTurn (rotate c z)))
def routeTwo (c : ℝ) (z : Four) := lastTurn (firstTurn (rotate c (rotate c z)))

theorem column_failure {c : ℝ} (turn : c^2 = 1/2) :
    routeOne c (0,0,0,1) = routeTwo c (0,0,0,1) ∧
    (routeOne c (0,0,1,0)).2.2.2 ^ 2 = 1/4 ∧
    (routeTwo c (0,0,1,0)).2.2.2 ^ 2 = 0 := by
  simp [routeOne,routeTwo,firstTurn,lastTurn,rotate,← pow_two,turn]
  norm_num

theorem holdout_example :
    let one : Equation := ⟨64/107, 3/10*(371/535), 1121/2140-43/214⟩
    let two : Equation := ⟨0, 3/10*(179/215), 609/860-1/2⟩
    det one two ≠ 0 ∧ population one two = 1/4 ∧ ratio one two = 5/6 ∧
      prediction one two ⟨171/214,43/214,3/10*(371/535)⟩ ⟨1,1,0⟩ = 1761/2140 := by
  norm_num [det,population,ratio,prediction,weight,calibrated]


/-- The clock is the actual R.58 orbit at a common angle. -/
theorem from_orbit (t : ℝ) :
    Orbit.x t ^ 2 = source (Real.sin t ^ 2) ∧
    Orbit.y t ^ 2 = middle (Real.sin t ^ 2) ∧
    Orbit.z t ^ 2 = last (Real.sin t ^ 2) := by
  have h : 1 - Real.sin t ^ 2 = Real.cos t ^ 2 := by linarith [Real.sin_sq_add_cos_sq t]
  unfold Orbit.x Orbit.y Orbit.z source middle last
  rw [h, mul_pow, mul_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  constructor
  · rfl
  exact ⟨by ring,rfl⟩

theorem weighted_order {i j a b c d : ℝ} (hi : 0 < i) (hj : 0 < j)
    (less : 0 < a*d-b*c) : (j*b)*(i*c) < (i*a)*(j*d) := by
  have h := mul_pos (mul_pos hi hj) less
  linarith

theorem conditional_det {a b φ : ι → ℝ} {g u v : ℝ} (hg : g ≠ 0)
    (hu : 0 < u) (hv : 0 < v)
    (order : ∀ i j, φ i < φ j → a j*b i < a i*b j)
    (width : ∀ i j, φ j - φ i < Real.pi) (varies : ∃ i j, φ i < φ j) :
    cosineSum a φ/u * (g * sineSum b φ/v) -
      cosineSum b φ/v * (g * sineSum a φ/u) ≠ 0 := by
  have h := ordered_bins a b φ order width varies
  have hn := mul_ne_zero hg h.ne'
  have factor : cosineSum a φ/u * (g * sineSum b φ/v) -
        cosineSum b φ/v * (g * sineSum a φ/u) =
      g * (cosineSum a φ * sineSum b φ - cosineSum b φ * sineSum a φ) / (u*v) := by
    field_simp
  rw [factor]
  exact div_ne_zero hn (mul_pos hu hv).ne'

def wave (a b t : ℝ) := a*Real.cos t + b*Real.sin t

theorem centred_signal (q h t : ℝ) :
    2 * observe (Real.cos t) (Real.sin t) (q,h) - 1 =
      wave (2*q-1) (2*h) (2*t) := by
  unfold observe wave
  rw [Real.sin_two_mul, Real.cos_two_mul]
  dsimp only
  linear_combination 2*(1-q) * Real.sin_sq_add_cos_sq t

theorem symmetric_wave (a b t d : ℝ) :
    wave a b (t+d) + wave a b (t-d) = 2*Real.cos d*wave a b t := by
  unfold wave
  rw [Real.cos_add, Real.cos_sub, Real.sin_add, Real.sin_sub]
  ring

theorem next_reading (a b t d : ℝ) (live : wave a b t ≠ 0) :
    wave a b (t+d+d) =
      (wave a b (t+d) + wave a b (t-d)) * wave a b (t+d) / wave a b t - wave a b t := by
  have second := symmetric_wave a b (t+d) d
  rw [add_sub_cancel_right] at second
  rw [symmetric_wave, eq_sub_iff_add_eq, second, eq_div_iff live]
  ring

/-! Equal phase increments give finite exponential sums. We permit
coincident frequencies, vanishing coefficients and hidden phase offsets. -/
abbrev Spectrum := List (ℂ × ℂ)

def sample (s : Spectrum) (n : ℕ) := (s.map fun e => e.1 * e.2 ^ n).sum

def eliminate (z : ℂ) (s : Spectrum) : Spectrum :=
  s.map fun e => (e.1 * (e.2-z), e.2)

theorem shift (z : ℂ) (s : Spectrum) (n : ℕ) :
    sample (eliminate z s) n = sample s (n+1) - z * sample s n := by
  induction s with
  | nil => simp [eliminate,sample]
  | cons e s ih =>
    simp only [sample,eliminate,List.map_cons,List.sum_cons] at ih ⊢
    rw [ih, pow_succ]
    ring

theorem vanish (s : Spectrum) (zeros : ∀ n, n < s.length → sample s n = 0) :
    ∀ n, sample s n = 0 := by
  induction s using (measure (fun l : Spectrum => l.length)).wf.induction with
  | h s ih =>
    cases s with
    | nil => simp [sample]
    | cons e tail =>
      have recur (n : ℕ) : sample (eliminate e.2 tail) n =
          sample (e::tail) (n+1) - e.2 * sample (e::tail) n := by
        rw [shift]
        simp only [sample,List.map_cons,List.sum_cons,pow_succ]
        ring
      have shorter : (eliminate e.2 tail).length < (e::tail).length := by simp [eliminate]
      have kill := ih (eliminate e.2 tail) shorter (by
        intro n hn
        simp [eliminate] at hn
        rw [recur, zeros (n+1) (by simp; omega), zeros n (by simp; omega)]
        ring)
      intro n
      induction n with
      | zero => exact zeros 0 (by simp)
      | succ n step =>
        have z := kill n
        rw [recur, step, mul_zero, sub_zero] at z
        exact z

theorem identify_spectrum (s t : Spectrum)
    (same : ∀ n, n < s.length + t.length → sample s n = sample t n) :
    sample s = sample t := by
  let neg : Spectrum := t.map fun e => (-e.1,e.2)
  have diff (n : ℕ) : sample (s ++ neg) n = sample s n - sample t n := by
    simp [sample,neg,List.map_map,Function.comp_def,sub_eq_add_neg]
    clear same
    induction t with
    | nil => simp
    | cons a t ih => simp only [List.map_cons,List.sum_cons,ih]; ring
  have all := vanish (s ++ neg) (by
    intro n hn
    rw [diff, sub_eq_zero]
    exact same n (by simpa [neg] using hn))
  funext n
  exact sub_eq_zero.mp ((diff n).symm.trans (all n))

theorem finite_decoder (r : ℕ) :
    let S := {s : Spectrum // s.length ≤ r}
    let read := fun (s : S) (n : Fin (2*r)) => sample s.val n.val
    ∃ decode : Set.range read → (ℕ → ℂ), ∀ s, decode ⟨read s,s,rfl⟩ = sample s.val := by
  dsimp only
  rw [CfD.Profiles.factor_iff]
  intro s t agree
  apply identify_spectrum
  intro n hn
  have hs := s.property
  have ht := t.property
  exact congrFun agree ⟨n,by omega⟩


section Writer
variable {V : Type} [AddCommGroup V] [Module ℂ V]

/-- One blank slot and one slot for each outcome. No duration or list of
time slices is an input to this linear map. -/
def writer (P : ι → Module.End ℂ V) : Module.End ℂ (V × (ι → V)) where
  toFun z := (∑ i, P i (z.2 i), fun i => P i z.1)
  map_add' x y := by simp [Finset.sum_add_distrib]; rfl
  map_smul' c x := by simp [Finset.smul_sum]; rfl

theorem writer_square [DecidableEq ι] (P : ι → Module.End ℂ V)
    (total : ∀ x, ∑ i, P i x = x)
    (orth : ∀ i j x, P i (P j x) = if i=j then P i x else 0)
    (x : V) (y : ι → V) :
    writer P (writer P (x,y)) = (x, fun i => P i (y i)) := by
  change (∑ i, P i (P i x), fun i => P i (∑ j, P j (y j))) = _
  apply Prod.ext
  · simp [orth,total]
  · funext i
    simp [map_sum,orth]

theorem writer_cubic [DecidableEq ι] (P : ι → Module.End ℂ V)
    (total : ∀ x, ∑ i, P i x = x)
    (orth : ∀ i j x, P i (P j x) = if i=j then P i x else 0) :
    writer P * writer P * writer P = writer P := by
  apply LinearMap.ext
  rintro ⟨x,y⟩
  change writer P (writer P (writer P (x,y))) = _
  rw [writer_square P total orth x y]
  simp [writer, orth]

theorem binary_writer [DecidableEq ι] (P : ι → Module.End ℂ V)
    (total : ∀ x, ∑ i, P i x = x)
    (orth : ∀ i j x, P i (P j x) = if i=j then P i x else 0) :
    let D := writer P
    Native.plus D * Native.plus D = 1 ∧ Native.minus D * Native.minus D = 1 :=
  Native.complete _ (writer_cubic P total orth)

theorem pointer_motion [DecidableEq ι] (P : ι → Module.End ℂ V)
    (total : ∀ x, ∑ i, P i x = x)
    (orth : ∀ i j x, P i (P j x) = if i=j then P i x else 0)
    (x : V) (α β : ℂ) :
    writer P (α • x, fun i => β • P i x) = (β • x, fun i => α • P i x) := by
  simp [writer,orth,← Finset.smul_sum,total]

end Writer

theorem successful_read (p n s : ℝ) (pos : 0 < s) (live : 0 < p) :
    0 < s*p ∧ (s*n)/(s*p) = n/p := by
  exact ⟨mul_pos pos live,mul_div_mul_left n p pos.ne'⟩

theorem later_change (s : ℝ) :
    observe (Real.cos (Real.pi/4)) (Real.sin (Real.pi/4)) (1/2,(1-s)/2) =
      1 - s/2 := by
  rw [Real.cos_pi_div_four, Real.sin_pi_div_four]
  unfold observe
  dsimp only
  have h := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  linear_combination (1/2-s/4)*h

/-- A clock-only obstruction. On a returning sweep the clock agrees and
an oriented signal separates the two phases. -/
theorem fold (t : ℝ) :
    Real.sin (Real.pi-t)^2 = Real.sin t^2 ∧
    wave 0 1 (2*(Real.pi-t)) = -wave 0 1 (2*t) := by
  simp [wave,Real.sin_two_mul,Real.sin_pi_sub,Real.cos_pi_sub]

end
end DistinctionsDynamics.InternalCalibration
