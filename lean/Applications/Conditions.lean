import CfD
import Distinctions.BinaryStage
import DistinctionsDynamics.NativeActivation

/-! A finite application of the two foundations to the selection problem in
Volume VI, §6.2. The supplied routes act on assignments. The pullbacks below are
events on one common sample space. Native dynamics is tested separately. -/
namespace DistinctionsDynamics.Conditions
open CfD.Network CfD.Network.Route DistinctionsCore Distinctions.BinaryStage
open scoped BigOperators
noncomputable section

/-- Was the next held form 1? The input to this event is a present assignment. -/
def receives (i : Route) (x : X) : Bool := decide ((next i x).1 = 1)

def mass (x : X) : ℝ := if x = origin then 1 else 0

theorem positive (x : X) : 0 ≤ mass x := by
  unfold mass
  split <;> norm_num

theorem normalized : ∑ x : X, mass x = 1 := by
  simp [mass]

def presentState := probabilityState mass positive normalized

/-- The event reading is calculated from the DiR state definition. -/
theorem at_origin (q : X → Bool) :
    reading presentState (event q) = if q origin then 1 else 0 := by
  rw [presentState, probabilityState_reading_event]
  have term (x : X) : (if q x then mass x else 0) =
      if x = origin then (if q origin then (1 : ℝ) else 0) else 0 := by
    by_cases h : x = origin <;> simp [h, mass]
  simp only [term, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  cases q origin <;> simp

theorem split_readings :
    reading presentState (event (receives F)) = 0 ∧
    reading presentState (event (receives G)) = 1 := by
  rw [at_origin, at_origin]
  have f : receives F origin = false := by decide
  have g : receives G origin = true := by decide
  simp [f,g]

/-- Both alternatives are realized as assignments even at a singular state. -/
theorem genuine (i : Route) : IsDistinction (signTest (receives i)) := by
  apply (signTest_isDistinction_iff _).mpr
  constructor
  · refine ⟨back i (0,0,0,0,0), ?_⟩
    rw [receives, (inverse i _).2]
    decide
  · refine ⟨back i (1,0,0,0,0), ?_⟩
    rw [receives, (inverse i _).2]
    decide

/-- The receiver projection for A and C coincides before any state is chosen. -/
theorem common_event : event (receives A) = event (receives C) := by
  apply congrArg event
  funext x
  simp only [receives, show (next A x).1 = (next C x).1 from all_AC x]

/-- `NativeActivation.binary_active_iff` rules out each proposed binary family
as an intrinsic driver at this diagonal state. -/
theorem inactive (i : Route) :
    ¬ IsReader (StarAlgebra.adjoin ℂ ({signTest (receives i)} : Set (Mat X))) presentState := by
  rw [NativeActivation.binary_active_iff presentState (genuine i)]
  rintro ⟨_,ne⟩
  apply ne
  simp only [presentState, probabilityState, signTest, Matrix.diagonal_mul_diagonal]
  exact congrArg Matrix.diagonal (funext fun x => mul_comm _ _)

/-- Even an arbitrary subfamily of the diagonal stage fixes this density. -/
theorem stationary (N : StarSubalgebra ℂ (Mat X)) (h : N ≤ diagonals) (t : ℝ) :
    actState N presentState t = presentState :=
  classical_native_action_stationary mass positive normalized N h t

/-- A measure on the two possible future orders is an additional input. -/
def weight (t : ℝ) (b : Bool) := if b then t else 1-t
def branch (b : Bool) := receives (pair F G b) origin

theorem weight_nonneg (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) (b : Bool) :
    0 ≤ weight t b := by
  cases b
  · exact sub_nonneg.mpr ht.2
  · exact ht.1

theorem weight_sum (t : ℝ) : ∑ b, weight t b = 1 := by
  simp [weight]

theorem supplied_law (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    reading (probabilityState (weight t) (weight_nonneg t ht) (weight_sum t)) (event branch) =
      (t : ℂ) := by
  rw [probabilityState_reading_event]
  have f : branch false = false := by decide
  have g : branch true = true := by decide
  simp [f, g, weight]

end
end DistinctionsDynamics.Conditions
