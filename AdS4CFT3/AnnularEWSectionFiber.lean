import AdS4CFT3.AnnularRTWitnessMembership
import AdS4CFT3.AnnularRTCountableAtlas

/-!
# A calibration for sections splitting the connected two-disk wedge

Use the polar height t=z/√(ρ²+z²). The connected RT tube has
t=a sin s, so its points obey t≤a; the rotation axis is t=1.
On every regular polar slice a section separating the two boundary
disks has an axis-to-tube arm. Its logarithmic coordinate, attachment
point, orientation, folds and extra components are unrestricted.
The radial calibration d(1/t), in the actual induced H³ metric, is
saturated precisely in cost by the symmetric hemispherical disk.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.AnnularRT.Wedge
open AdS4CFT3.AnnularRT

def tubePoint (a u s : ℝ) : FiberEnd := ⟨zeta a s,profile a u s⟩
def waistPoint (a u : ℝ) : FiberEnd := ⟨a,u+halfWidth a⟩

theorem tube_turn (a u : ℝ) : tubePoint a u (π/2)=waistPoint a u := by
  unfold tubePoint waistPoint zeta
  rw [sin_pi_div_two,mul_one,(boundary_scale_and_waist a u).2]

theorem tube_height {a : ℝ} (A : 0<a) (u : ℝ) {s : ℝ} (S : s∈Ioo (0:ℝ) π) :
    0<(tubePoint a u s).height ∧ (tubePoint a u s).height≤a := by
  change 0<a*sin s ∧ a*sin s≤a
  exact ⟨mul_pos A (sin_pos_of_pos_of_lt_pi S.1 S.2),mul_le_of_le_one_right A.le (sin_le_one s)⟩

/-- Circle and axis incidence data of one ordinary angular fiber.
A free attaching point is not pinned to the waist. -/
structure CrossFiber (a u : ℝ) (n : ℕ) where
  piece : Fin n→FiberComponent
  arm : Fin n
  side : Bool
  tubeAttachment : ∃s∈Ioo (0:ℝ) π,(piece arm).atSide side=tubePoint a u s
  axis : ((piece arm).atSide (!side)).height=1

def CrossFiber.mass {a u : ℝ} {n : ℕ} (c : CrossFiber a u n) := ∑i,(c.piece i).path.mass

theorem CrossFiber.calibration {a u : ℝ} (ap : 0<a) {n : ℕ} (c : CrossFiber a u n) :
    1/a-1≤c.mass := by
  obtain ⟨s,S,E⟩ := c.tubeAttachment
  have A := (c.piece c.arm).axis_opposite c.side c.axis
  rw [E] at A
  obtain ⟨pos,below⟩ := tube_height ap u S
  have R := one_div_le_one_div_of_le pos below
  have C : (c.piece c.arm).path.mass≤c.mass := by
    unfold mass
    exact Finset.single_le_sum (fun i _=>(c.piece i).path.mass_nonneg) (Finset.mem_univ c.arm)
  linarith only [R,A,C]

def centralCap {a : ℝ} (A : a∈Ioo (0:ℝ) 1) (u : ℝ) : RevolvedStrip := singleCap (waistPoint a u) A

theorem cap_attaches {a : ℝ} (A : a∈Ioo (0:ℝ) 1) (u : ℝ) :
    (centralCap A u).start.height=1 ∧ (centralCap A u).stop=tubePoint a u (π/2) := by
  rw [tube_turn]; exact single_cap_end (waistPoint a u) A

theorem cap_disjoint_open_tube {a : ℝ} (A : a∈Ioo (0:ℝ) 1) (u : ℝ) {k : ℝ}
    (K : 0≤k ∧ k<1-a) {s : ℝ} (S : s∈Ioo (0:ℝ) π) :
    (tubePoint a u s).height<(centralCap A u).c.height k := by
  change _ < 1-k
  linarith only [(tube_height A.1 u S).2,K.2]

theorem cap_original_area {a : ℝ} (A : a∈Ioo (0:ℝ) 1) (u : ℝ) :
    (centralCap A u).patch.originalArea=(2*π)*(1/a-1) := by
  rw [RevolvedStrip.original]; exact congrArg (fun x=>(2*π)*x) (single_cap_mass (waistPoint a u) A)

def capFiber {a : ℝ} (A : a∈Ioo (0:ℝ) 1) (u θ : ℝ) : CrossFiber a u 1 where
  piece := fun _=>(centralCap A u).component θ
  arm := 0
  side := true
  tubeAttachment := ⟨π/2,⟨by positivity,by linarith only [pi_pos]⟩,(cap_attaches A u).2⟩
  axis := (cap_attaches A u).1

theorem cap_fiber_area {a : ℝ} (A : a∈Ioo (0:ℝ) 1) (u θ : ℝ) :
    (capFiber A u θ).mass=(centralCap A u).mass := by
  simp [CrossFiber.mass,capFiber,RevolvedStrip.component_mass]

#print axioms CrossFiber.calibration
#print axioms cap_original_area
end AdS4CFT3.AnnularRT.Wedge
