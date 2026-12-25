import AdS4CFT3.ThermalHairHomogeneousStaticSourceGibbsHessian
import AdS4CFT3.ThermalHairHomogeneousStaticSourceLocalChart

/-! # Ordinary nonlinear Gibbs Hessian from a genuine local source chart

Assume an actual differentiable nonlinear state chart in the two
Jacobi controls, with the already derived physical source Jacobian
and the state derivative (δS,δα)=(σ δJ,α_a δa+α_J δJ).
At a nonzero determinant, the ordinary local inverse of the source
chart has exactly the canonical inverse derivative. Composing the
physical state map with this inverse yields the actual derivatives
of entropy and scalar source response with respect to (T,j).

If the ordinary local Legendre first law holds on that nonlinear
source chart, its gradient is (-S,-N α). Differentiating that actual
gradient gives precisely the source Gibbs Hessian constructed from
the independent static physical response columns. The theorem is
conditional on a genuine nonlinear chart, not a claim of existence
of an arbitrary nonlinear family or global thermodynamic stability.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Homogeneous
open Filter
open scoped Topology

namespace RealStaticStateResponse
variable (M:RealStaticStateResponse)

def sourceJacobian : (ℝ×ℝ)→L[ℝ](ℝ×ℝ):=
  realThermalJacobian M.ta M.tJ M.ja M.jJ

def stateJacobian : (ℝ×ℝ)→L[ℝ](ℝ×ℝ):=
  realThermalJacobian 0 M.σ M.αa M.αJ

def sourceStateJacobian : (ℝ×ℝ)→L[ℝ](ℝ×ℝ):=
  realThermalJacobian (-M.σ*M.ja/M.det) (M.σ*M.ta/M.det)
    ((M.αa*M.jJ-M.αJ*M.ja)/M.det) ((M.αJ*M.ta-M.αa*M.tJ)/M.det)

def sourceGradientHessian : (ℝ×ℝ)→L[ℝ](ℝ×ℝ):=
  realThermalJacobian M.gibbsTT M.gibbsTj M.gibbsjT M.gibbsjj

theorem source_state_inverse_derivative (dn:M.det≠0):
    M.stateJacobian.comp
      ((realThermalJacobianEquiv M.ta M.tJ M.ja M.jJ dn).symm:(ℝ×ℝ)→L[ℝ](ℝ×ℝ))=
      M.sourceStateJacobian:=by
  apply ContinuousLinearMap.ext
  intro v
  change M.stateJacobian ((realThermalJacobianEquiv M.ta M.tJ M.ja M.jJ dn).symm v)=M.sourceStateJacobian v
  have iv:((realThermalJacobianEquiv M.ta M.tJ M.ja M.jJ dn).symm v)=
      ((M.jJ*v.1-M.tJ*v.2)/M.det,(M.ta*v.2-M.ja*v.1)/M.det):=
    realThermalJacobianEquiv_inverse_apply M.ta M.tJ M.ja M.jJ dn v
  rw [iv]
  apply Prod.ext <;>
    simp [stateJacobian,sourceStateJacobian,realThermalJacobian,smul_eq_mul] <;>
    field_simp [dn] <;> ring

theorem actual_source_state_derivative
    {F G S:(ℝ×ℝ)→(ℝ×ℝ)} {x:ℝ×ℝ} (dn:M.det≠0)
    (D:HasFDerivAt S M.stateJacobian x)
    (Gx:G (F x)=x)
    (GI:HasFDerivAt G
      ((realThermalJacobianEquiv M.ta M.tJ M.ja M.jJ dn).symm:(ℝ×ℝ)→L[ℝ](ℝ×ℝ)) (F x)):
    HasFDerivAt (S ∘ G) M.sourceStateJacobian (F x):=by
  have S0:HasFDerivAt S M.stateJacobian (G (F x)):=by rwa [Gx]
  simpa only [M.source_state_inverse_derivative dn] using S0.comp (F x) GI

def gibbsGradient (G:(ℝ×ℝ)→ℝ) (x:ℝ×ℝ):ℝ×ℝ:=
  (fderiv ℝ G x (1,0),fderiv ℝ G x (0,1))

def intensiveCovectorNeg (N:ℝ) : (ℝ×ℝ)→L[ℝ](ℝ×ℝ):=
  realThermalJacobian (-1) 0 0 (-N)

theorem source_gibbs_negative_gradient_derivative:
    (intensiveCovectorNeg M.N).comp M.sourceStateJacobian=M.sourceGradientHessian:=by
  apply ContinuousLinearMap.ext
  intro v
  apply Prod.ext <;>
    simp [intensiveCovectorNeg,sourceStateJacobian,sourceGradientHessian,realThermalJacobian,
      gibbsTT,gibbsTj,gibbsjT,gibbsjj,smul_eq_mul] <;> ring

theorem actual_nonlinear_gibbs_gradient_hessian
    {G:(ℝ×ℝ)→ℝ} {S:(ℝ×ℝ)→(ℝ×ℝ)} {x:ℝ×ℝ}
    (SD:HasFDerivAt S M.sourceStateJacobian x)
    (Law:∀ᶠ y in 𝓝 x,HasFDerivAt G
      ((-(S y).1) • ContinuousLinearMap.fst ℝ ℝ ℝ+
        (-(M.N*(S y).2)) • ContinuousLinearMap.snd ℝ ℝ ℝ) y):
    HasFDerivAt (gibbsGradient G) M.sourceGradientHessian x:=by
  have H:HasFDerivAt ((intensiveCovectorNeg M.N) ∘ S) M.sourceGradientHessian x:=by
    simpa only [M.source_gibbs_negative_gradient_derivative] using
      (intensiveCovectorNeg M.N).hasFDerivAt.comp x SD
  apply H.congr_of_eventuallyEq
  filter_upwards [Law] with y ly
  unfold gibbsGradient
  rw [ly.fderiv]
  apply Prod.ext <;> simp [intensiveCovectorNeg,realThermalJacobian,smul_eq_mul]

end RealStaticStateResponse

#print axioms RealStaticStateResponse.actual_source_state_derivative
#print axioms RealStaticStateResponse.actual_nonlinear_gibbs_gradient_hessian
end AdS4CFT3.Scalar.Thermal.Homogeneous
