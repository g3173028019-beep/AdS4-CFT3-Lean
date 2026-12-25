import AdS4CFT3.VaidyaShellSegmentVariation

/-!
# Nonlinear refraction follows from stationarity of a glued HRT surface

The two actual EF action integrals are varied at the same physical
point on v=0. The only stationarity probes needed are radial and depth
endpoint displacements; the outer endpoints of each patch remain fixed.
No choice of momentum continuity or refraction map enters the premise.
The hypotheses are local to a transverse crossing away from the axis.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.VaidyaShell

structure Joined (mBefore mAfter a b : ℝ) where
  before : Segment mBefore a 0
  after : Segment mAfter 0 b
  past : a<0
  future : 0<b
  contactR : before.r 0=after.r 0
  contactZ : before.z 0=after.z 0
  awayFromAxis : 0<before.r 0

namespace Joined
variable {l h a b : ℝ}

def variation (J : Joined l h a b) (ξ ζ η : ℝ) :=
  J.before.movedArea (-a⁻¹) 1 ξ ζ η+J.after.movedArea (-b⁻¹) 1 ξ ζ η

def Tame (J : Joined l h a b) (ξ ζ : ℝ) :=
  Nonempty (J.before.AdmissibleTest (-a⁻¹) 1 ξ ζ) ∧ Nonempty (J.after.AdmissibleTest (-b⁻¹) 1 ξ ζ)

theorem pins_outer_junction_matches (J : Joined l h a b) (ξ ζ η : ℝ) :
    testCoord J.before.r (-a⁻¹) 1 ξ η a=J.before.r a ∧
    testCoord J.before.z (-a⁻¹) 1 ζ η a=J.before.z a ∧
    testCoord J.after.r (-b⁻¹) 1 ξ η b=J.after.r b ∧
    testCoord J.after.z (-b⁻¹) 1 ζ η b=J.after.z b ∧
    testCoord J.before.r (-a⁻¹) 1 ξ η 0=testCoord J.after.r (-b⁻¹) 1 ξ η 0 ∧
    testCoord J.before.z (-a⁻¹) 1 ζ η 0=testCoord J.after.z (-b⁻¹) 1 ζ η 0 := by
  simp [testCoord,basis,J.past.ne,J.future.ne',J.contactR,J.contactZ]

theorem derivative_of_joined_area (J : Joined l h a b) (ξ ζ : ℝ) (H : J.Tame ξ ζ) :
    HasDerivAt (J.variation ξ ζ)
      (cornerForm l h (J.before.r 0) (J.before.z 0) (J.before.u 0) (J.before.w 0) (J.after.u 0) (J.after.w 0) ξ ζ) 0 := by
  obtain ⟨⟨A⟩,⟨B⟩⟩ := H
  apply ((J.before.endpoint_action_derivative A).fun_add (J.after.endpoint_action_derivative B)).congr_deriv
  simp [Segment.current,basis,J.past.ne,J.future.ne',J.contactR,J.contactZ,cornerForm]; ring

theorem variational_crossing (J : Joined l h a b) (R : J.Tame 1 0) (Z : J.Tame 0 1)
    (SR : HasDerivAt (J.variation 1 0) 0 0) (SZ : HasDerivAt (J.variation 0 1) 0 0) :
    J.after.u 0=J.before.u 0 ∧
    J.after.w 0=refractedDepth l h (J.before.z 0) (J.before.w 0) ∧
    pTime h (J.after.r 0) (J.after.z 0) (J.after.u 0) (J.after.w 0)-
      pTime l (J.before.r 0) (J.before.z 0) (J.before.u 0) (J.before.w 0)=
      forceMass l (J.before.r 0) (J.before.z 0) (J.before.u 0) (J.before.w 0)*(h-l) := by
  have r := (J.derivative_of_joined_area 1 0 R).unique SR
  have z := (J.derivative_of_joined_area 0 1 Z).unique SZ
  have S : StationaryCorner l h (J.before.r 0) (J.before.z 0) (J.before.u 0) (J.before.w 0) (J.after.u 0) (J.after.w 0) := by
    rw [independent_corner_tests]; exact ⟨sub_eq_zero.mp (by simpa [cornerForm] using r),sub_eq_zero.mp (by simpa [cornerForm] using z)⟩
  have V : (0:ℝ)∈Icc a 0 := ⟨J.past.le,le_rfl⟩
  have W : (0:ℝ)∈Icc 0 b := ⟨le_rfl,J.future.le⟩
  have P := J.before.spacelike 0 V; have Q := J.after.spacelike 0 W
  rw [←J.contactZ] at Q
  have K := (corner_refraction_iff J.awayFromAxis (J.before.z_pos 0 V) P Q).mp S
  have T := shell_momentum_jump J.awayFromAxis (J.before.z_pos 0 V) P Q S
  exact ⟨K.1,K.2,by simpa only [←J.contactR,←J.contactZ] using T⟩

end Joined
#print axioms Joined.variational_crossing
end AdS4CFT3.VaidyaShell
