import AdS4CFT3.ThermalHairHomogeneousActualSourceIndependentCurves
import AdS4CFT3.ThermalHairHomogeneousNonlinearGibbsSourceHessian
import AdS4CFT3.ThermalHairHomogeneousStaticSourceInverseObstruction

/-! # Finite-hair horizon coordinate control and physical inverse response

The actual coordinates are (moving scalar value, radius), not
the Jacobi controls. Their linear change is (a,J)=(δφ−p δR,u δR)
with u=kR/2. Consequently the observable source inverse and
state susceptibility are unchanged under identification of
the true horizon chart derivatives along arbitrary independent
physical curves.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Homogeneous
open Filter
open scoped Topology

def horizonControlJacobian (p u:ℝ):(ℝ×ℝ)→L[ℝ](ℝ×ℝ):=
  realThermalJacobian 1 (-p) 0 u

namespace RealStaticStateResponse
variable (M:RealStaticStateResponse)

def horizonSourceJacobian (p u:ℝ):(ℝ×ℝ)→L[ℝ](ℝ×ℝ):=
  realThermalJacobian M.ta (-p*M.ta+u*M.tJ) M.ja (-p*M.ja+u*M.jJ)

def horizonStateJacobian (p u:ℝ):(ℝ×ℝ)→L[ℝ](ℝ×ℝ):=
  realThermalJacobian 0 (u*M.σ) M.αa (-p*M.αa+u*M.αJ)

theorem horizon_source_jacobian_apply (p u:ℝ) (v:ℝ×ℝ):
    M.horizonSourceJacobian p u v=(M.temp (v.1-p*v.2) (u*v.2),M.source (v.1-p*v.2) (u*v.2)):=by
  apply Prod.ext <;> simp [horizonSourceJacobian,realThermalJacobian,temp,source,smul_eq_mul] <;> ring

theorem horizon_state_jacobian_apply (p u:ℝ) (v:ℝ×ℝ):
    M.horizonStateJacobian p u v=(M.entropy (u*v.2),M.alpha (v.1-p*v.2) (u*v.2)):=by
  apply Prod.ext <;> simp [horizonStateJacobian,realThermalJacobian,entropy,alpha,smul_eq_mul] <;> ring

theorem horizon_source_jacobian_factor (p u:ℝ):
    M.horizonSourceJacobian p u=M.sourceJacobian.comp (horizonControlJacobian p u):=by
  apply ContinuousLinearMap.ext
  intro v
  apply Prod.ext <;> simp [horizonSourceJacobian,sourceJacobian,horizonControlJacobian,realThermalJacobian,smul_eq_mul] <;> ring

theorem horizon_state_jacobian_factor (p u:ℝ):
    M.horizonStateJacobian p u=M.stateJacobian.comp (horizonControlJacobian p u):=by
  apply ContinuousLinearMap.ext
  intro v
  apply Prod.ext <;> simp [horizonStateJacobian,stateJacobian,horizonControlJacobian,realThermalJacobian,smul_eq_mul] <;> ring

theorem horizon_source_inverse_det (p u:ℝ) (un:u≠0) (dn:M.det≠0):
    M.ta*(-p*M.ja+u*M.jJ)-(-p*M.ta+u*M.tJ)*M.ja≠0:=by
  rw [horizon_source_jacobian_det]
  exact mul_ne_zero un dn

def horizonSourceEquiv (p u:ℝ) (un:u≠0) (dn:M.det≠0):(ℝ×ℝ)≃L[ℝ](ℝ×ℝ):=
  realThermalJacobianEquiv M.ta (-p*M.ta+u*M.tJ) M.ja (-p*M.ja+u*M.jJ)
    (M.horizon_source_inverse_det p u un dn)

theorem horizon_source_equiv_eq (p u:ℝ) (un:u≠0) (dn:M.det≠0):
    (M.horizonSourceEquiv p u un dn:(ℝ×ℝ)→L[ℝ](ℝ×ℝ))=M.horizonSourceJacobian p u:=
  realThermalJacobianEquiv_eq _ _ _ _ _

theorem horizon_source_state_inverse_derivative (p u:ℝ) (un:u≠0) (dn:M.det≠0):
    (M.horizonStateJacobian p u).comp
      ((M.horizonSourceEquiv p u un dn).symm:(ℝ×ℝ)→L[ℝ](ℝ×ℝ))=M.sourceStateJacobian:=by
  rw [M.horizon_state_jacobian_factor]
  let L:=realThermalJacobianEquiv M.ta M.tJ M.ja M.jJ dn
  have H:(horizonControlJacobian p u).comp
      ((M.horizonSourceEquiv p u un dn).symm:(ℝ×ℝ)→L[ℝ](ℝ×ℝ))=
      (L.symm:(ℝ×ℝ)→L[ℝ](ℝ×ℝ)):=by
    apply ContinuousLinearMap.ext
    intro v
    let x:=(M.horizonSourceEquiv p u un dn).symm v
    change horizonControlJacobian p u x=L.symm v
    apply L.injective
    rw [L.apply_symm_apply]
    have E:M.horizonSourceEquiv p u un dn x=v:=(M.horizonSourceEquiv p u un dn).apply_symm_apply v
    change M.sourceJacobian (horizonControlJacobian p u x)=v
    change (M.horizonSourceEquiv p u un dn:(ℝ×ℝ)→L[ℝ](ℝ×ℝ)) x=v at E
    rw [M.horizon_source_equiv_eq,M.horizon_source_jacobian_factor] at E
    exact E
  rw [ContinuousLinearMap.comp_assoc,H]
  exact M.source_state_inverse_derivative dn

theorem actual_horizon_source_state_local_inverse
    {F S:(ℝ×ℝ)→(ℝ×ℝ)} {x:ℝ×ℝ} {p u:ℝ} (un:u≠0) (dn:M.det≠0)
    (C:ContDiffAt ℝ 1 F x) (D:HasFDerivAt F (M.horizonSourceJacobian p u) x)
    (SD:HasFDerivAt S (M.horizonStateJacobian p u) x):
    ∃g:(ℝ×ℝ)→(ℝ×ℝ),g (F x)=x∧
      (∀ᶠ z in 𝓝 x,g (F z)=z)∧(∀ᶠ y in 𝓝 (F x),F (g y)=y)∧
      HasFDerivAt g ((M.horizonSourceEquiv p u un dn).symm:(ℝ×ℝ)→L[ℝ](ℝ×ℝ)) (F x)∧
      HasFDerivAt (S ∘ g) M.sourceStateJacobian (F x):=by
  obtain ⟨g,gx,l,r,gi⟩:=actual_nonlinear_thermal_source_local_inverse
    (M.horizon_source_inverse_det p u un dn) C D
  have SS:HasFDerivAt S (M.horizonStateJacobian p u) (g (F x)):=by rwa [gx]
  refine ⟨g,gx,l,r,gi,?_⟩
  change HasFDerivAt g ((M.horizonSourceEquiv p u un dn).symm:(ℝ×ℝ)→L[ℝ](ℝ×ℝ)) (F x) at gi
  simpa only [M.horizon_source_state_inverse_derivative p u un dn] using SS.comp (F x) gi

theorem actual_horizon_chart_invertibility_requires_static_det
    {F g:(ℝ×ℝ)→(ℝ×ℝ)} {x:ℝ×ℝ} {p u:ℝ}
    (D:HasFDerivAt F (M.horizonSourceJacobian p u) x)
    (Q:DifferentiableAt ℝ g (F x)) (E:∀ᶠ z in 𝓝 x,g (F z)=z):
    M.det≠0:=by
  have N:=realThermalJacobian_det_nonzero_of_differentiable_local_left_inverse D Q E
  rw [horizon_source_jacobian_det] at N
  exact fun Z=>N (by change u*M.det=0; rw [Z,mul_zero])

end RealStaticStateResponse

#print axioms RealStaticStateResponse.actual_horizon_source_state_local_inverse
#print axioms RealStaticStateResponse.actual_horizon_chart_invertibility_requires_static_det
end AdS4CFT3.Scalar.Thermal.Homogeneous
