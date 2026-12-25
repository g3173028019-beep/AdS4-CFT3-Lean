import AdS4CFT3.ThermalHairHomogeneousGenuineHorizonChartObservation

/-! # Ordinary physical source-coordinate Gibbs Hessian from genuine nonlinear branch observations

The source-coordinate first law is transported through the true C¹
local intensive chart inverse. With no separate assumed gradient
law, the actual Gibbs gradient derivative is the canonical static
source Hessian. The nearby horizon first law is obtained from
the genuine physical nonlinear branch curves, not from the
formal Legendre Hessian alone.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Homogeneous
open Filter
open scoped Topology

theorem actual_local_source_gibbs_law_transport
    {S g F:(ℝ×ℝ)→(ℝ×ℝ)} {G:(ℝ×ℝ)→ℝ} {x y₀:ℝ×ℝ} {N:ℝ}
    (gx:g y₀=x) (GC:ContDiffAt ℝ 1 g y₀) (FC:ContDiffAt ℝ 1 F x)
    (right:∀ᶠ y in 𝓝 y₀,F (g y)=y)
    (Law:∀ᶠ z in 𝓝 x,HasFDerivAt G
      ((physicalThermalWork (S z) N).comp (fderiv ℝ F z)) z):
    ∀ᶠ y in 𝓝 y₀,HasFDerivAt (G ∘ g) (physicalThermalWork (S (g y)) N) y:=by
  have gt:Tendsto g (𝓝 y₀) (𝓝 x):=by
    rw [←gx];exact GC.continuousAt.tendsto
  filter_upwards [gt.eventually Law,gt.eventually (FC.eventually (by norm_num)),
    GC.eventually (by norm_num),right.eventually_nhds] with y ey fy gy ry
  have DF:= (fy.differentiableAt (by norm_num)).hasFDerivAt
  have DG:= (gy.differentiableAt (by norm_num)).hasFDerivAt
  have K:=DF.comp y DG
  have K0 := K.congr_of_eventuallyEq (ry.mono fun z e=>e.symm)
  have K1:=K0.unique (hasFDerivAt_id y)
  have A:=ey.comp y DG
  rw [ContinuousLinearMap.comp_assoc,K1,ContinuousLinearMap.comp_id] at A
  exact A

namespace GenuineHorizonChartObservation
variable {N:ℝ} {F S:(ℝ×ℝ)→(ℝ×ℝ)} {G:(ℝ×ℝ)→ℝ} {x:ℝ×ℝ}
    (O:GenuineHorizonChartObservation N F S G x)

theorem actual_source_chart_gibbs_hessian_from_physical_curves
    (un:O.u≠0) (dn:O.response.det≠0)
    (D:ContDiffAt ℝ 1 F x) (SD:ContDiffAt ℝ 1 S x) (GD:ContDiffAt ℝ 1 G x)
    (obs:∀ᶠ z in 𝓝 x,Nonempty (GenuineHorizonChartObservation N F S G z)):
    ∃g:(ℝ×ℝ)→(ℝ×ℝ),g (F x)=x∧ContDiffAt ℝ 1 g (F x)∧
      (∀ᶠ z in 𝓝 x,g (F z)=z)∧(∀ᶠ y in 𝓝 (F x),F (g y)=y)∧
      HasFDerivAt (S ∘ g) O.response.sourceStateJacobian (F x)∧
      (∀ᶠ y in 𝓝 (F x),HasFDerivAt (G ∘ g) (physicalThermalWork (S (g y)) N) y)∧
      HasFDerivAt (RealStaticStateResponse.gibbsGradient (G ∘ g)) O.response.sourceGradientHessian (F x):=by
  have ⟨FJ,SJ⟩:=O.actual_horizon_chart_jets (D.differentiableAt (by norm_num)) (SD.differentiableAt (by norm_num))
  let L:=O.response.horizonSourceEquiv O.p O.u un dn
  have FD0:HasFDerivAt F (L:(ℝ×ℝ)→L[ℝ](ℝ×ℝ)) x:=by
    rw [O.response.horizon_source_equiv_eq];exact FJ
  have strict:=D.hasStrictFDerivAt FD0 (by norm_num)
  let g:=D.localInverse FD0 (by norm_num)
  have gx:g (F x)=x:=D.localInverse_apply_image FD0 (by norm_num)
  have GC:ContDiffAt ℝ 1 g (F x):=D.to_localInverse FD0 (by norm_num)
  have l:∀ᶠ z in 𝓝 x,g (F z)=z:=strict.eventually_left_inverse
  have r:∀ᶠ y in 𝓝 (F x),F (g y)=y:=strict.eventually_right_inverse
  have gi:HasFDerivAt g (L.symm:(ℝ×ℝ)→L[ℝ](ℝ×ℝ)) (F x):=strict.to_localInverse.hasFDerivAt
  have SS:HasFDerivAt S (O.response.horizonStateJacobian O.p O.u) (g (F x)):=by rwa [gx]
  have state:HasFDerivAt (S ∘ g) O.response.sourceStateJacobian (F x):=by
    simpa only [L,O.response.horizon_source_state_inverse_derivative O.p O.u un dn] using SS.comp (F x) gi
  have H:= (genuine_physical_nearby_horizon_first_laws D SD GD obs).mono fun _ e=>e.1
  have Law:=actual_local_source_gibbs_law_transport gx GC D r H
  refine ⟨g,gx,GC,l,r,state,Law,?_⟩
  apply O.response.actual_nonlinear_gibbs_gradient_hessian state
  rw [←O.normalization] at Law
  exact Law

end GenuineHorizonChartObservation

#print axioms GenuineHorizonChartObservation.actual_source_chart_gibbs_hessian_from_physical_curves
end AdS4CFT3.Scalar.Thermal.Homogeneous
