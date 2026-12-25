import AdS4CFT3.ThermalHairHomogeneousLegacyRadialQuarticFirstRegularity

/-! # The original radial equilibrium supplies C² of every nonlinear areal field

The C¹ fields m, χ, φ and φ′ already constructed from the true
radial equations make the right-hand sides for mass, lapse and
KG momentum C¹. The scalar derivative is φ′ itself. All four
radial fields m,χ,φ,D r²Fφ′ are consequently C² on the open
exterior. This uses no joint parameter family and no regularity
through the old horizon.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Homogeneous
open Set Filter Real
open scoped Topology ContDiff

namespace LegacyRadialQuarticEquilibrium
variable {R γ h:ℝ} {m χ φ:ℝ→ℝ} (A:LegacyRadialQuarticEquilibrium R γ h m χ φ)
include A

theorem radial_fields_C2:
    ContDiffOn ℝ 2 m (Ioi R)∧ContDiffOn ℝ 2 χ (Ioi R)∧ContDiffOn ℝ 2 φ (Ioi R)∧
      ContDiffOn ℝ 2 (legacyRadialMomentum m χ φ) (Ioi R):=by
  obtain ⟨M,H,V,P⟩:=A.first_fields_C1
  refine ⟨radial_C2_from_explicit_derivative A.mass ?_,
    radial_C2_from_explicit_derivative A.lapse ?_,
    radial_C2_from_explicit_derivative (fun r hr=>(A.scalar r hr).hasDerivAt) P,
    radial_C2_from_explicit_derivative A.kg ?_⟩
  · intro r hr
    have M0:=M.contDiffAt (Ioi_mem_nhds hr)
    have V0:=V.contDiffAt (Ioi_mem_nhds hr)
    have P0:=P.contDiffAt (Ioi_mem_nhds hr)
    have rn:r≠0:=(A.radius.trans hr).ne'
    apply ContDiffAt.contDiffWithinAt
    unfold legacyRadialBlackening qBFPotential
    fun_prop (disch:=exact rn)
  · intro r hr
    have P0:=P.contDiffAt (Ioi_mem_nhds hr)
    apply ContDiffAt.contDiffWithinAt
    fun_prop
  · intro r hr
    have H0:=H.contDiffAt (Ioi_mem_nhds hr)
    have V0:=V.contDiffAt (Ioi_mem_nhds hr)
    apply ContDiffAt.contDiffWithinAt
    unfold legacyRadialLapse qBFQuarticForce
    fun_prop

end LegacyRadialQuarticEquilibrium

#print axioms LegacyRadialQuarticEquilibrium.radial_fields_C2
end AdS4CFT3.Scalar.Thermal.Homogeneous
