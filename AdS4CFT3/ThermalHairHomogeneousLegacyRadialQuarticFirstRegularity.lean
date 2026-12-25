import AdS4CFT3.ThermalHairHomogeneousLegacyRadialQuarticEquations
import AdS4CFT3.ThermalHairHomogeneousRadialRegularityBootstrap
import AdS4CFT3.ThermalHairHomogeneousLegacyArealBackgroundRedshift

/-! # Radial quartic geometry: continuous vector field makes the background C¹

For one actual physical exterior the original radial variables
m,χ,φ,p=φ′ are differentiable. The true mass and lapse right-hand
sides are continuous, and the scalar-gradient equation is continuous
since F,D,r are nonzero. This derives the first regularity gain without
assuming C² or joint family regularity.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Homogeneous
open Set Filter Real
open scoped Topology ContDiff

namespace LegacyRadialQuarticEquilibrium
variable {R γ h:ℝ} {m χ φ:ℝ→ℝ} (A:LegacyRadialQuarticEquilibrium R γ h m χ φ)
include A

theorem first_fields_C1:
    ContDiffOn ℝ 1 m (Ioi R)∧ContDiffOn ℝ 1 χ (Ioi R)∧ContDiffOn ℝ 1 φ (Ioi R)∧
    ContDiffOn ℝ 1 (deriv φ) (Ioi R):=by
  have cm(r:ℝ)(hr:R<r):ContinuousAt m r:=(A.mass r hr).continuousAt
  have cχ(r:ℝ)(hr:R<r):ContinuousAt χ r:=(A.lapse r hr).continuousAt
  have cv(r:ℝ)(hr:R<r):ContinuousAt φ r:=(A.scalar r hr).continuousAt
  have cp(r:ℝ)(hr:R<r):ContinuousAt (deriv φ) r:=(A.scalar₂ r hr).continuousAt
  refine ⟨radial_C1_from_explicit_derivative A.mass ?_,
    radial_C1_from_explicit_derivative A.lapse ?_,
    radial_C1_from_explicit_derivative (fun r hr=>(A.scalar r hr).hasDerivAt) (fun r hr=>(cp r hr).continuousWithinAt),?_⟩
  · apply continuousOn_of_forall_continuousAt
    intro r hr
    have M:=cm r hr
    have V:=cv r hr
    have P:=cp r hr
    have rn:r≠0:=(A.radius.trans hr).ne'
    unfold legacyRadialBlackening qBFPotential
    fun_prop (disch:=exact rn)
  · apply continuousOn_of_forall_continuousAt
    intro r hr
    have P:=cp r hr
    fun_prop
  · apply radial_C1_from_explicit_derivative (fun r hr=>A.gradientJet hr)
    apply continuousOn_of_forall_continuousAt
    intro r hr
    have M:=cm r hr
    have H:=cχ r hr
    have V:=cv r hr
    have P:=cp r hr
    have rn:r≠0:=(A.radius.trans hr).ne'
    let D:=legacyRadialLapse χ
    let F:=legacyRadialBlackening m
    let S:=legacyArealSpeed D F
    have CD:ContinuousAt D r:=by unfold D legacyRadialLapse;fun_prop
    have CF:ContinuousAt F r:=by unfold F legacyRadialBlackening;fun_prop (disch:=exact rn)
    have CS:ContinuousAt S r:=CD.mul CF
    have sn:S r≠0:=(mul_pos (Real.exp_pos _) (A.black r hr)).ne'
    have Vj:HasDerivAt (qBFPotential h ∘ φ) (qBFQuarticForce h (φ r)*deriv φ r) r:=
      (qBFPotential_to_force h (φ r)).comp r (A.scalar r hr).hasDerivAt
    have CZ:ContinuousAt (legacyArealRedshift γ D F (deriv φ) (qBFPotential h ∘ φ)) r:=
      (legacy_real_redshift_from_geometric_jets (b:=qBFQuarticForce h ∘ φ) rn sn
        (A.background.lapse r hr) (A.speedJet hr) (A.gradientJet hr) Vj).continuousAt
    have CB:ContinuousAt (fun x=>qBFQuarticForce h (φ x)) r:=
      ((qBFForce_to_curvature h (φ r)).continuousAt.comp V)
    have Q1:ContinuousAt (fun x=>D x*qBFQuarticForce h (φ x)/S x) r:=(CD.mul CB).div CS sn
    have Q2:ContinuousAt (fun x=>2*deriv φ x/x) r:=(continuousAt_const.mul P).div continuousAt_id rn
    have Q3:ContinuousAt (fun x=>legacyArealRedshift γ D F (deriv φ) (qBFPotential h ∘ φ) x*deriv φ x/S x) r:=
      (CZ.mul P).div CS sn
    have Q4:ContinuousAt (fun x=>γ*x*(deriv φ x)^3) r:=
      (continuousAt_const.mul continuousAt_id).mul (P.pow 3)
    exact ((Q1.sub Q2).sub Q3).add Q4

end LegacyRadialQuarticEquilibrium

#print axioms LegacyRadialQuarticEquilibrium.first_fields_C1
end AdS4CFT3.Scalar.Thermal.Homogeneous
