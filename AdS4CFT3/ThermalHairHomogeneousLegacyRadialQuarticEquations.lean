import AdS4CFT3.ThermalHairHomogeneousLegacyArealBackgroundGradient
import Mathlib.Analysis.Calculus.ContDiff.Deriv

/-! # The true single-slice radial quartic equations

The physical spectral problem needs only a static radial solution,
not a jointly C² family of nonlinear saddles. State the original real
Einstein mass/lapse constraints and divergence-form Klein–Gordon
equation on a single exterior. Its actual first derivative rows
derive the scalar-gradient differential equation and the true speed.
Later ordinary ODE smoothness upgrades this geometry without
assuming any parameter differentiability of a physical branch.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Homogeneous
open Set Filter Real
open scoped Topology

def legacyRadialBlackening (m:ℝ→ℝ) (r:ℝ):ℝ:=r^2-1-2*m r/r
def legacyRadialLapse (χ:ℝ→ℝ) (r:ℝ):ℝ:=Real.exp (-(χ r))
def legacyRadialMomentum (m χ φ:ℝ→ℝ):ℝ→ℝ:=
  qBFRadialMomentum (legacyRadialLapse χ) (legacyRadialBlackening m) φ

structure LegacyRadialQuarticEquilibrium (R γ h:ℝ) (m χ φ:ℝ→ℝ):Prop where
  radius : 0<R
  black : ∀r>R,0<legacyRadialBlackening m r
  scalar : ∀r>R,DifferentiableAt ℝ φ r
  scalar₂ : ∀r>R,DifferentiableAt ℝ (deriv φ) r
  mass : ∀r>R,HasDerivAt m
    (γ*r^2*(legacyRadialBlackening m r*(deriv φ r)^2/2+qBFPotential h (φ r))) r
  lapse : ∀r>R,HasDerivAt χ (-(γ*r)*(deriv φ r)^2) r
  kg : ∀r>R,HasDerivAt (legacyRadialMomentum m χ φ)
    (legacyRadialLapse χ r*r^2*qBFQuarticForce h (φ r)) r

namespace LegacyRadialQuarticEquilibrium
variable {R γ h:ℝ} {m χ φ:ℝ→ℝ} (A:LegacyRadialQuarticEquilibrium R γ h m χ φ)
include A

theorem background:QBFJacobiBackground R γ (legacyRadialLapse χ) (legacyRadialBlackening m) φ
    (qBFQuarticForce h ∘ φ):=by
  refine ⟨?_,A.scalar₂,A.kg⟩
  intro r hr
  apply ((A.lapse r hr).neg.exp).congr_deriv
  unfold legacyRadialLapse
  simp only [Pi.neg_apply]
  ring

theorem blackeningJet {r:ℝ} (hr:R<r):
    HasDerivAt (legacyRadialBlackening m)
      (3*r-1/r-legacyRadialBlackening m r/r-γ*r*legacyRadialBlackening m r*(deriv φ r)^2-
       2*γ*r*qBFPotential h (φ r)) r:=by
  have rn: r≠0:=(A.radius.trans hr).ne'
  have I:=hasDerivAt_id' r
  have M:=A.mass r hr
  apply (((I.fun_pow 2).sub_const 1).fun_sub ((M.const_mul 2).fun_div I rn)).congr_deriv
  unfold legacyRadialBlackening
  field_simp [rn]
  ring

theorem speedJet {r:ℝ} (hr:R<r):
    let D:=legacyRadialLapse χ
    let F:=legacyRadialBlackening m
    HasDerivAt (legacyArealSpeed D F)
      (D r*legacyArealDrive γ (qBFPotential h ∘ φ) r-legacyArealSpeed D F r/r) r:=by
  dsimp only
  apply ((A.background.lapse r hr).fun_mul (A.blackeningJet hr)).congr_deriv
  unfold legacyArealSpeed legacyArealDrive
  simp only [Function.comp_apply]
  ring

theorem gradientJet {r:ℝ} (hr:R<r):
    let D:=legacyRadialLapse χ
    let F:=legacyRadialBlackening m
    let S:=legacyArealSpeed D F
    let Z:=legacyArealRedshift γ D F (deriv φ) (qBFPotential h ∘ φ)
    HasDerivAt (deriv φ)
      (D r*qBFQuarticForce h (φ r)/S r-2*deriv φ r/r-Z r*deriv φ r/S r+γ*r*(deriv φ r)^3) r:=by
  dsimp only
  exact legacy_real_KG_gradient_from_speed A.background hr (A.radius.trans hr)
    (mul_pos (Real.exp_pos _) (A.black r hr)).ne' (A.speedJet hr)

end LegacyRadialQuarticEquilibrium

#print axioms LegacyRadialQuarticEquilibrium.gradientJet
end AdS4CFT3.Scalar.Thermal.Homogeneous
