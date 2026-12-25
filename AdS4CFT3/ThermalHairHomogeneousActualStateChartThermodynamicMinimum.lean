import AdS4CFT3.ThermalHairHomogeneousActualHorizonStateInverse
import AdS4CFT3.ThermalHairHomogeneousPhysicalHorizonEnergyCurves
import AdS4CFT3.ThermalHairHomogeneousActualNonlinearStateLocalMinimum
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-! # True nonlinear energy Hessian and strict local minimum on the physical state chart

A genuine C¹ state chart with nonzero horizon state determinant
has a C¹ local inverse. The actual local horizon first law descends
through this inverse, yielding the ordinary energy gradient in
physical (S,α) coordinates. Its Fréchet derivative is the exact
canonical finite-hair state Hessian. Positive definiteness of that
physical Hessian now implies a strict local minimum of the actual
energy minus fixed T₀ S+N j₀ α throughout a state neighborhood.

The physical local family and nearby first law remain explicit;
this is an equilibrium thermodynamic minimum, not nonlinear
Einstein--KG time-evolution stability.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Homogeneous
open Filter
open scoped Topology

theorem state_gradient_covector_eq (N:ℝ) (y:ℝ×ℝ):
    statePairCovector (RealStaticStateResponse.physicalEnergyGradientScaling N y)=physicalEnergyWork y N:=by
  apply ContinuousLinearMap.ext
  intro v
  simp [statePairCovector,statePairing,RealStaticStateResponse.physicalEnergyGradientScaling,
    physicalEnergyWork,realThermalJacobian,smul_eq_mul]

theorem actual_local_state_first_law_transport
    {S g F:(ℝ×ℝ)→(ℝ×ℝ)} {E:(ℝ×ℝ)→ℝ} {x y₀:ℝ×ℝ} {N:ℝ}
    (gx:g y₀=x) (GC:ContDiffAt ℝ 1 g y₀) (SC:ContDiffAt ℝ 1 S x)
    (right:∀ᶠ y in 𝓝 y₀,S (g y)=y)
    (Law:∀ᶠ z in 𝓝 x,HasFDerivAt E
      ((physicalEnergyWork (F z) N).comp (fderiv ℝ S z)) z):
    ∀ᶠ y in 𝓝 y₀,HasFDerivAt (E ∘ g)
      (statePairCovector (RealStaticStateResponse.physicalEnergyGradientScaling N (F (g y)))) y:=by
  have gt:Tendsto g (𝓝 y₀) (𝓝 x):=by
    rw [←gx];exact GC.continuousAt.tendsto
  filter_upwards [gt.eventually Law,gt.eventually (SC.eventually (by norm_num)),
    GC.eventually (by norm_num),right.eventually_nhds] with y ey sy gy ry
  have DS:= (sy.differentiableAt (by norm_num)).hasFDerivAt
  have DG:= (gy.differentiableAt (by norm_num)).hasFDerivAt
  have K:=DS.comp y DG
  have K0 := K.congr_of_eventuallyEq (ry.mono fun z e=>e.symm)
  have K1:=K0.unique (hasFDerivAt_id y)
  have A:=ey.comp y DG
  rw [ContinuousLinearMap.comp_assoc,K1,ContinuousLinearMap.comp_id] at A
  simpa only [state_gradient_covector_eq] using A

namespace RealStaticStateResponse
variable (M:RealStaticStateResponse)

theorem state_hessian_pairing_quadratic (v:ℝ×ℝ):
    statePairing (M.stateGradientHessian v) v=M.quadratic v.1 v.2:=by
  simp [statePairing,stateGradientHessian,realThermalJacobian,quadratic,smul_eq_mul]
  ring

theorem actual_nonlinear_state_chart_thermodynamic_minimum
    {F S:(ℝ×ℝ)→(ℝ×ℝ)} {E:(ℝ×ℝ)→ℝ} {x:ℝ×ℝ} {p u:ℝ}
    (un:u≠0) (sn:M.σ≠0) (an:M.αa≠0)
    (C:ContDiffAt ℝ 1 S x)
    (SD:HasFDerivAt S (M.horizonStateJacobian p u) x)
    (FD:HasFDerivAt F (M.horizonSourceJacobian p u) x)
    (Law:∀ᶠ z in 𝓝 x,HasFDerivAt E ((physicalEnergyWork (F z) M.N).comp (fderiv ℝ S z)) z)
    (pos:∀s a:ℝ,s≠0∨a≠0→0<M.quadratic s a):
    ∃g:(ℝ×ℝ)→(ℝ×ℝ),g (S x)=x∧ContDiffAt ℝ 1 g (S x)∧
      (∀ᶠ z in 𝓝 x,g (S z)=z)∧(∀ᶠ y in 𝓝 (S x),S (g y)=y)∧
      HasFDerivAt ((physicalEnergyGradientScaling M.N) ∘ F ∘ g) M.stateGradientHessian (S x)∧
      (∀ᶠ y in 𝓝 (S x),HasFDerivAt (E ∘ g) (physicalEnergyWork (F (g y)) M.N) y)∧
      (∀ᶠ y in 𝓝 (S x),y≠S x→
        E x<E (g y)-(physicalEnergyWork (F x) M.N (y-S x))):=by
  let L:=M.horizonStateEquiv p u un sn an
  have SD0:HasFDerivAt S (L:(ℝ×ℝ)→L[ℝ](ℝ×ℝ)) x:=by
    rw [M.horizon_state_equiv_eq];exact SD
  have strict:=C.hasStrictFDerivAt SD0 (by norm_num)
  let g:=C.localInverse SD0 (by norm_num)
  have gx:g (S x)=x:=C.localInverse_apply_image SD0 (by norm_num)
  have GC:ContDiffAt ℝ 1 g (S x):=C.to_localInverse SD0 (by norm_num)
  have l:∀ᶠ z in 𝓝 x,g (S z)=z:=strict.eventually_left_inverse
  have r:∀ᶠ y in 𝓝 (S x),S (g y)=y:=strict.eventually_right_inverse
  have gi:HasFDerivAt g (L.symm:(ℝ×ℝ)→L[ℝ](ℝ×ℝ)) (S x):=strict.to_localInverse.hasFDerivAt
  have FF:HasFDerivAt F (M.horizonSourceJacobian p u) (g (S x)):=by rwa [gx]
  have GG:HasFDerivAt ((physicalEnergyGradientScaling M.N) ∘ F ∘ g) M.stateGradientHessian (S x):=by
    simpa only [L,M.horizon_state_inverse_gradient_derivative p u un sn an] using
      (physicalEnergyGradientScaling M.N).hasFDerivAt.comp (S x) (FF.comp (S x) gi)
  have law:=actual_local_state_first_law_transport gx GC C r Law
  have P(v:ℝ×ℝ)(vn:v≠0):0<statePairing (M.stateGradientHessian v) v:=by
    rw [M.state_hessian_pairing_quadratic]
    apply pos
    by_contra H
    push_neg at H
    exact vn (Prod.ext H.1 H.2)
  have minimum:=actual_nonlinear_state_strict_local_minimum GG P law
  refine ⟨g,gx,GC,l,r,GG,?_,?_⟩
  · filter_upwards [law] with y e
    simpa only [state_gradient_covector_eq] using e
  · filter_upwards [minimum] with y e
    intro ne
    have E0:=e ne
    change E (g (S x))<E (g y)-statePairing (physicalEnergyGradientScaling M.N (F (g (S x)))) (y-S x) at E0
    rw [gx,←state_pair_covector_apply,state_gradient_covector_eq] at E0
    exact E0

end RealStaticStateResponse

#print axioms RealStaticStateResponse.actual_nonlinear_state_chart_thermodynamic_minimum
end AdS4CFT3.Scalar.Thermal.Homogeneous
