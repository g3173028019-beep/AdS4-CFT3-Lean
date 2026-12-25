import AdS4CFT3.ThermalHairHomogeneousLegacyRadialQuarticEquations

/-! # The true original nondivergence scalar residual equals the divergence-form KG equation

The archived real areal equations often express KG as
F φ''+(F'+2F/r−χ'F)φ'−V'(φ)=0.
For actual differentiable original fields, the product derivative
of D r² F φ' is exactly D r² times this residual plus D r² V'.
Thus a physical original nondivergence solution supplies the
genuine radial momentum equation without any assumed momentum
differentiability or new dynamical hypothesis.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Homogeneous
open Set Filter Real

def legacyRadialMassJet (γ h:ℝ) (m φ:ℝ→ℝ) (r:ℝ):ℝ:=
  γ*r^2*(legacyRadialBlackening m r*(deriv φ r)^2/2+qBFPotential h (φ r))
def legacyRadialChiJet (γ:ℝ) (φ:ℝ→ℝ) (r:ℝ):ℝ:= -(γ*r)*(deriv φ r)^2
def legacyRadialBlackDerivative (γ h:ℝ) (m φ:ℝ→ℝ) (r:ℝ):ℝ:=
  2*r-2*legacyRadialMassJet γ h m φ r/r+2*m r/r^2
def legacyRadialKGResidual (γ h:ℝ) (m φ:ℝ→ℝ) (r:ℝ):ℝ:=
  legacyRadialBlackening m r*deriv (deriv φ) r+
    (legacyRadialBlackDerivative γ h m φ r+2*legacyRadialBlackening m r/r-
      legacyRadialChiJet γ φ r*legacyRadialBlackening m r)*deriv φ r-qBFQuarticForce h (φ r)

theorem legacy_radial_KG_flux_from_residual
    {γ h r:ℝ} {m χ φ:ℝ→ℝ} (rn:r≠0)
    (M:HasDerivAt m (legacyRadialMassJet γ h m φ r) r)
    (C:HasDerivAt χ (legacyRadialChiJet γ φ r) r)
    (P:DifferentiableAt ℝ (deriv φ) r)
    (E:legacyRadialKGResidual γ h m φ r=0):
    HasDerivAt (legacyRadialMomentum m χ φ)
      (legacyRadialLapse χ r*r^2*qBFQuarticForce h (φ r)) r:=by
  have I:=hasDerivAt_id' r
  have D:HasDerivAt (legacyRadialLapse χ)
      (-(legacyRadialChiJet γ φ r)*legacyRadialLapse χ r) r:=by
    apply C.neg.exp.congr_deriv
    unfold legacyRadialLapse
    simp only [Pi.neg_apply]
    ring
  have F:HasDerivAt (legacyRadialBlackening m) (legacyRadialBlackDerivative γ h m φ r) r:=by
    apply (((I.fun_pow 2).sub_const 1).fun_sub ((M.const_mul 2).fun_div I rn)).congr_deriv
    unfold legacyRadialBlackDerivative
    field_simp [rn]
    ring
  have Q:=(((D.fun_mul (I.fun_pow 2)).fun_mul F).fun_mul P.hasDerivAt)
  have R0:HasDerivAt (legacyRadialMomentum m χ φ)
      (((-(legacyRadialChiJet γ φ r)*legacyRadialLapse χ r*r^2+
        legacyRadialLapse χ r*(2*r))*legacyRadialBlackening m r+
        legacyRadialLapse χ r*r^2*legacyRadialBlackDerivative γ h m φ r)*deriv φ r+
        legacyRadialLapse χ r*r^2*legacyRadialBlackening m r*deriv (deriv φ) r) r:=by
    convert Q using 1
    · funext x
      unfold legacyRadialMomentum qBFRadialMomentum
      ring
    · ring
  apply R0.congr_deriv
  unfold legacyRadialKGResidual at E
  field_simp [rn] at E
  linear_combination (legacyRadialLapse χ r*r)*E

theorem legacy_radial_equilibrium_from_nondivergence {R γ h:ℝ} {m χ φ:ℝ→ℝ}
    (Rp:0<R) (Fpos:∀r>R,0<legacyRadialBlackening m r)
    (V:∀r>R,DifferentiableAt ℝ φ r) (P:∀r>R,DifferentiableAt ℝ (deriv φ) r)
    (M:∀r>R,HasDerivAt m (legacyRadialMassJet γ h m φ r) r)
    (C:∀r>R,HasDerivAt χ (legacyRadialChiJet γ φ r) r)
    (K:∀r>R,legacyRadialKGResidual γ h m φ r=0):
    LegacyRadialQuarticEquilibrium R γ h m χ φ:=
  ⟨Rp,Fpos,V,P,M,C,fun r hr=>legacy_radial_KG_flux_from_residual
    (Rp.trans hr).ne' (M r hr) (C r hr) (P r hr) (K r hr)⟩

#print axioms legacy_radial_KG_flux_from_residual
#print axioms legacy_radial_equilibrium_from_nondivergence
end AdS4CFT3.Scalar.Thermal.Homogeneous
