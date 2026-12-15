import Applications.Routes.Common

/-! Reset across menus in Volume VI, §6.5. The fourth ten-contact order and the
long route B have equal completed assignment maps. The internal paths
are different. A common d reset on every consecutive lap is obstructed. -/
namespace DistinctionsDynamics.Reset
open CfD.Network CfD.Network.Route CfD.History CfD.Selection CommonDynamics

set_option maxHeartbeats 12000000 in
theorem same_completed_map (x : X) : go 3 x = next B x := by
  obtain ⟨u,v,w,c,d⟩ := x
  revert u v w c d
  decide

def d (x : X) := x.2.2.2.2
def resets (x : X) := d (next A x) = d x ∧ d (next B x) = d x

set_option maxHeartbeats 12000000 in
theorem necessary (x : X) (h : resets x) : x.2.1 = x.2.2.1 := by
  obtain ⟨u,v,w,c,f⟩ := x
  unfold resets at h
  revert h
  revert u v w c f
  decide

theorem two_laps (x : X) (live : inc x ≠ 0) (i : Bool) :
    ¬ (resets x ∧ resets (advance i x)) := by
  rintro ⟨_,h⟩
  have h' : (triple (advance i x)).2.1 = (triple (advance i x)).2.2 := necessary _ h
  rw [(coordinates i x).1] at h'
  exact live (sub_eq_zero.mpr h')

theorem witness :
    next A (0,1,0,0,1) = (0,0,1,2,0) ∧
    next B (0,1,0,0,1) = (0,0,1,1,1) := by decide

end DistinctionsDynamics.Reset
