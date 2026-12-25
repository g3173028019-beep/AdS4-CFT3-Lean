import AdS4CFT3.ThermalHairHomogeneousStaticForcedReality
import AdS4CFT3.ThermalHairHomogeneousActualStaticThermalMatrix

/-!
# Actual real independent static BF and thermal metric matrix

For real independent scalar and charge data, conjugation
preserves the true regular static solution. The scalar
and derivative are real throughout the exterior; their
true BF normal and response limits therefore have zero
imaginary part. The actual lapse primitive has real
derivative and zero UV integration constant, hence
is real including the horizon value. Thus the true
temperature and Robin source matrix can be interpreted
over ℝ without an unproved reality condition.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Homogeneous
open Set Filter Complex ComplexConjugate
open Polar.Flux Polar.Flux.DynamicChart Polar.Flux.DynamicChart.UVScale
open Polar.Frequency
open scoped Topology

theorem static_scalar_real_deriv {R:ℝ} {v:ℝ→ℂ}
    (V:∀r>R,DifferentiableAt ℝ v r) (Q:∀r≥R,(v r).im=0) {r:ℝ} (hr:R<r):
    (deriv v r).im=0:=by
  apply Complex.conj_eq_iff_im.mp
  have D:=static_scalar_conjugate_jet (V r hr)
  have E: (fun t=>conj (v t))=ᶠ[𝓝 r] v:=by
    filter_upwards [Ioi_mem_nhds hr] with t ht
    exact Complex.conj_eq_iff_im.mpr (Q t (show R<t from ht).le)
  exact (D.congr_of_eventuallyEq E.symm).deriv.symm

theorem static_scalar_real_BF_endpoints {P:PhysicalWeylProblem} (B:WeylBackground P)
    {v:ℝ→ℂ} (V:∀r>P.R,DifferentiableAt ℝ v r) (Q:∀r≥P.R,(v r).im=0)
    {α β:ℂ} (H:HomogeneousBFTrace P.mu P.s (masterField v) (masterOpticalNormal (realLift P.s) v (deriv v)) α β):
    α.im=0∧β.im=0:=by
  have v0:∀r>P.R,conj (masterField v r)=masterField v r:=by
    intro r hr
    unfold masterField
    simp only [map_mul,Complex.conj_ofReal,Complex.conj_eq_iff_im.mpr (Q r hr.le)]
  have v1:∀r>P.R,conj (masterOpticalNormal (realLift P.s) v (deriv v) r)=
      masterOpticalNormal (realLift P.s) v (deriv v) r:=by
    intro r hr
    unfold masterOpticalNormal scalarMomentum realLift
    simp only [map_add,map_mul,map_div₀,map_pow,Complex.conj_ofReal,
      Complex.conj_eq_iff_im.mpr (Q r hr.le),Complex.conj_eq_iff_im.mpr (static_scalar_real_deriv V Q hr)]
  have normal:∀ᶠ r in atTop,(homogeneousBFNormal P.s (masterField v) (masterOpticalNormal (realLift P.s) v (deriv v)) r).im=0:=by
    filter_upwards [eventually_gt_atTop P.R] with r hr
    apply Complex.conj_eq_iff_im.mp
    unfold homogeneousBFNormal homogeneousBFValue
    simp only [map_mul,map_add,map_div₀,Complex.conj_ofReal,v0 r hr,v1 r hr,map_ofNat]
  have α0:α.im=0:=tendsto_nhds_unique
    (Complex.continuous_im.continuousAt.tendsto.comp (actual_homogeneous_BF_normal_limit B.mupos H))
    (tendsto_const_nhds.congr' (normal.mono fun _ e=>e.symm))
  have response:∀ᶠ r in atTop,(homogeneousBFValue (masterField v) r-dynBFLog P.mu r*α).im=0:=by
    filter_upwards [eventually_gt_atTop P.R] with r hr
    apply Complex.conj_eq_iff_im.mp
    unfold homogeneousBFValue dynBFLog
    simp only [map_sub,map_mul,map_div₀,Complex.conj_ofReal,v0 r hr,Complex.conj_eq_iff_im.mpr α0]
  exact ⟨α0,tendsto_nhds_unique (Complex.continuous_im.continuousAt.tendsto.comp H.response)
    (tendsto_const_nhds.congr' (response.mono fun _ e=>e.symm))⟩

theorem ActualStaticMetricSolution.actual_static_lapse_real
    {P:PhysicalWeylProblem} {a J α β uH:ℂ} {v ρ:ℝ→ℂ}
    (H:ActualStaticMetricSolution P a J α β uH v ρ)
    (V:∀r≥P.R,(v r).im=0):
    ∀r≥P.R,(ρ r).im=0:=by
  let L:=fun r:ℝ=>2*(P.g:ℂ)*(r:ℂ)*realLift P.p r*deriv v r
  have D(r:ℝ)(hr:P.R<r):HasDerivAt (fun t=>conj (ρ t)) (L r) r:=by
    have E:conj (L r)=L r:=by
      unfold L realLift
      simp only [map_mul,map_ofNat,Complex.conj_ofReal,
        Complex.conj_eq_iff_im.mpr (static_scalar_real_deriv H.scalar.field V hr)]
    have L':HasDerivAt (fun t=>conj (ρ t)) (conj (L r)) r:=by
      simpa only [Complex.star_def,L] using (H.constraints.density r hr).star
    rwa [E] at L'
  have U:Tendsto (fun r=>conj (ρ r)) atTop (𝓝 0):=by
    simpa only [Function.comp_def,map_zero] using Complex.continuous_conj.continuousAt.tendsto.comp H.lapseUV
  have E:=normalized_radial_primitive_unique D H.constraints.density U H.lapseUV
  intro r hr
  rcases hr.eq_or_lt with e|hr
  · subst r
    apply Complex.conj_eq_iff_im.mp
    have a:Tendsto (fun r=>conj (ρ r)) (𝓝[>]P.R) (𝓝 (conj (ρ P.R))):=
      (Complex.continuous_conj.comp H.lapseCont).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have b:Tendsto ρ (𝓝[>]P.R) (𝓝 (ρ P.R)):=H.lapseCont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    exact tendsto_nhds_unique a (b.congr' (by
      filter_upwards [self_mem_nhdsWithin] with t ht
      exact (E ht).symm))
  · exact Complex.conj_eq_iff_im.mp (E hr)

theorem StaticMetricBasis.actual_static_basis_real
    {P:PhysicalWeylProblem} (M:StaticMetricBasis P) {τ:ℝ→ℝ} (A:ActualHomogeneousJostData P τ)
    (B:WeylBackground P) {d₀ p₀ p₁ l B₀ U₀:ℝ}
    (T:HorizonLimits P.R A.k d₀ p₀ p₁ l B₀ U₀ P.d P.s P.p P.b P.M):
    M.boundary.αa.im=0∧M.boundary.βa.im=0∧M.boundary.αJ.im=0∧M.boundary.βJ.im=0∧
      (M.ρa P.R).im=0∧(M.ρJ P.R).im=0:=by
  have H:=A.actual_static_forced_real B T M.scalarMetric.scalar (by simp) (by simp)
  have Q:=A.actual_static_forced_real B T M.thermalMetric.scalar (by simp) (by simp)
  obtain ⟨a,b⟩:=static_scalar_real_BF_endpoints B M.scalarMetric.scalar.field H M.scalarMetric.BF
  obtain ⟨c,d⟩:=static_scalar_real_BF_endpoints B M.thermalMetric.scalar.field Q M.thermalMetric.BF
  exact ⟨a,b,c,d,M.scalarMetric.actual_static_lapse_real H P.R le_rfl,
    M.thermalMetric.actual_static_lapse_real Q P.R le_rfl⟩

#print axioms StaticMetricBasis.actual_static_basis_real
end AdS4CFT3.Scalar.Thermal.Homogeneous
