import AdS4CFT3.ThermalHairHomogeneousCompactGravityProfileConstruction
import AdS4CFT3.ThermalHairHomogeneousLegacyWeakOriginalEnergyResponse

/-! # Genuine moving scalar horizon terminal from the original compact scalar profile

The compact scalar's ordinary Banach profile supplies its
true value along the moving original exterior. Its base
ordinary radial differentiability follows from the actual
compact branch. The real terminal derivative is the
Eulerian regular scalar seed a plus the moving-radius
contribution p_H δR. This is the true nonlinear horizon
control φ_H, without joint C¹ through the old areal horizon.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Homogeneous
open Set Filter Complex
open Polar.Flux Polar.Flux.DynamicChart Polar.Flux.DynamicChart.UVScale
open Polar.Frequency
open scoped Topology

theorem actual_compact_original_scalar_profile_exists
    {γ t:ℝ} {V v1 v2:ℝ→ℝ} {R:ℝ→ℝ} {m χ φ P dm dχ dφ dP:ℝ→ℝ→ℝ}
    (Q:LegacyCompactOnShellFamily γ t V v1 v2 R m χ φ P dm dχ dφ dP)
    {δR:ℝ} (DR:HasDerivAt R δR t) (Rp:0<R t)
    (VQ:CompactHorizonBandProfile t φ):
    ∃L:LocalMovingHorizonProfile t R (fun s r=>(legacyCompactChart R φ (s,r):ℂ)),
      L.path=VQ.path:=by
  have B:R t<3*R t/2:=by linarith
  have H:∀ᶠ s in 𝓝 t,∀r∈Ioo (R s) (3*R t/2),
      (legacyCompactChart R φ (s,r):ℂ)=VQ.path s (movingPhysicalCompactCoordinate R s r):=by
    filter_upwards [moving_areal_horizon_band DR.continuousAt Rp,VQ.represents] with s HS HQ
    intro r hr
    exact (HQ _ (HS.2 r hr)).symm
  have A:=Q.actual_weak_areal_equilibria DR Rp
  have Fd:∀r>R t,DifferentiableAt ℝ (fun x=>(legacyCompactChart R φ (t,x):ℂ)) r:=fun r hr=>
    (A.scalarJet.fixed_radial_jet hr).hasDerivAt.ofReal_comp.differentiableAt
  obtain ⟨L,e,_⟩:=localMovingHorizonProfile_of_areal Rp B VQ.parameter H Fd
  exact ⟨L,e⟩

theorem LegacyUniformArealEquilibria.actual_weak_compact_scalar_horizon_jet
    {R γ lam μ t h:ℝ} {m χ φ p:QBFArealChart→ℝ}
    (A:LegacyUniformArealEquilibria R γ t (qBFPotential h) (qBFQuarticForce h)
      (qBFQuarticCurvature h) m χ φ p)
    (I:LegacyQuarticPhysicalInputs R γ lam μ t h m χ φ)
    (W:LegacyWeakRegularTangent R t χ φ)
    {rH:ℝ→ℝ} {δR:ℝ} (r0:rH t=R) (r1:HasDerivAt rH δR t)
    (Q:LocalMovingHorizonProfile t rH (fun s r=>(φ (s,r):ℂ))):
    (Q.terminal t).re=I.H.φH∧
    HasDerivAt (fun s=>(Q.terminal s).re) (W.a+I.H.pH*δR) t:=by
  let F:=fun s r:ℝ=>(φ (s,r):ℂ)
  have Rp:0<rH t:=by rw [r0];exact A.radius
  have T:Tendsto (F t) (𝓝[>]rH t) (𝓝 (I.H.φH:ℂ)):=by
    rw [r0]
    exact Complex.continuous_ofReal.continuousAt.tendsto.comp I.H.scalarTip
  have B:=Q.terminal_base_value r1.continuousAt Rp T
  have N:Tendsto (deriv (F t)) (𝓝[>]rH t) (𝓝 (I.H.pH:ℂ)):=by
    rw [r0]
    apply (Complex.continuous_ofReal.continuousAt.tendsto.comp I.H.gradientTip).congr'
    filter_upwards [self_mem_nhdsWithin] with r hr
    exact (A.scalarJet.fixed_radial_jet hr).hasDerivAt.ofReal_comp.deriv.symm
  have H:Tendsto (legacyUniformVariation φ t) (𝓝[>]R) (𝓝 W.a):=by
    rw [←W.scalarTip]
    exact W.scalarCont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have D:Tendsto (fun r=>deriv (fun s=>F s r) t) (𝓝[>]rH t) (𝓝 (W.a:ℂ)):=by
    rw [r0]
    apply (Complex.continuous_ofReal.continuousAt.tendsto.comp H).congr'
    filter_upwards [self_mem_nhdsWithin] with r hr
    exact (A.scalarJet.parameter_jet hr).ofReal_comp.deriv.symm
  have J:=Q.terminal_complex_derivative r1 Rp N D
  refine ⟨by rw [B,Complex.ofReal_re],?_⟩
  apply (Complex.reCLM.hasFDerivAt.comp_hasDerivAt t J).congr_deriv
  simp only [Complex.reCLM_apply,Complex.add_re,Complex.real_smul,Complex.mul_re,
    Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  ring

#print axioms actual_compact_original_scalar_profile_exists
#print axioms LegacyUniformArealEquilibria.actual_weak_compact_scalar_horizon_jet
end AdS4CFT3.Scalar.Thermal.Homogeneous
