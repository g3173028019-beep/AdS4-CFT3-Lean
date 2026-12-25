import AdS4CFT3.ThermalHairHomogeneousNonnegativeStaticPair
import AdS4CFT3.ThermalHairHomogeneousRealBFRatioUV
import AdS4CFT3.ThermalHairHomogeneousCanonicalJostData

/-! # Actual selected static source is positive for a nonnegative deformed potential

On the true static J=0 normalized selected wave the BF value
has horizon limit R√R>0 and the weighted radial normal has
horizon limit zero. Under nonnegative deformation, the static
real BF pair is positive/nonnegative throughout the true exterior.
Whenever the potential is strictly positive at one point, its
weighted normal has strictly positive actual BF terminal α₀.
This removes the extra nonzero static BF source premise in
the corresponding physical Robin stability region.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Homogeneous
open Set Filter Complex
open Polar.Flux Polar.Flux.DynamicChart Polar.Flux.DynamicChart.UVScale
open Polar.Frequency
open scoped Topology

theorem homogeneous_static_weighted_BF_tip {R:ℝ} (rp:0<R)
    {s τ:ℝ→ℝ} {ψ η b c:ℝ→ℂ} {bH cH:ℂ}
    (T:HomogeneousAdvancedTrace R s τ 0 ψ η b c bH cH)
    (st:Tendsto s (𝓝[>]R) (𝓝 0)) (sn:∀r>R,s r≠0):
    Tendsto (homogeneousBFValue ψ) (𝓝[>]R) (𝓝 ((Real.sqrt R:ℂ)*bH))∧
      Tendsto (homogeneousBFWeightedNormal s ψ η) (𝓝[>]R) (𝓝 0):=by
  have v:Tendsto ψ (𝓝[>]R) (𝓝 bH):=by
    apply T.size.congr'
    filter_upwards [T.field] with r e
    simpa only [zero_mul,Complex.exp_zero,one_mul] using e.symm
  have s0:Tendsto (fun r=>(s r:ℂ)) (𝓝[>]R) (𝓝 0):=by
    simpa only [Function.comp_def,Complex.ofReal_zero] using (Complex.continuous_ofReal.tendsto 0).comp st
  have η0:Tendsto η (𝓝[>]R) (𝓝 0):=by
    apply (show Tendsto (fun r=>(s r:ℂ)*c r) (𝓝[>]R) (𝓝 0) by simpa using s0.mul T.gradient).congr'
    filter_upwards [T.normal] with r e
    simpa only [zero_mul,Complex.exp_zero,zero_add,one_mul] using e.symm
  have rad:Tendsto (fun r:ℝ=>(r:ℂ)) (𝓝[>]R) (𝓝 (R:ℂ)):=
    Complex.continuous_ofReal.continuousAt.tendsto.comp nhdsWithin_le_nhds
  have sqr:Tendsto (fun r:ℝ=>(Real.sqrt r:ℂ)) (𝓝[>]R) (𝓝 (Real.sqrt R:ℂ)):=
    ((Complex.continuous_ofReal.comp Real.continuous_sqrt).continuousAt.tendsto).mono_left nhdsWithin_le_nhds
  have rn:(R:ℂ)≠0:=Complex.ofReal_ne_zero.mpr rp.ne'
  have X:Tendsto (homogeneousBFValue ψ) (𝓝[>]R) (𝓝 ((Real.sqrt R:ℂ)*bH)):=sqr.mul v
  have W:Tendsto (homogeneousBFWeightedNormal s ψ η) (𝓝[>]R) (𝓝 0):=by
    apply (show Tendsto (fun r=>(Real.sqrt r:ℂ)/(r:ℂ)*η r+
      (s r:ℂ)/(r:ℂ)^2*(homogeneousBFValue ψ r/2)) (𝓝[>]R) (𝓝 0)
      by simpa only [Pi.div_apply,zero_div,zero_mul,mul_zero,zero_add] using
        ((sqr.div rad rn).mul η0).add ((s0.div (rad.pow 2) (pow_ne_zero 2 rn)).mul (X.div_const 2))).congr'
    filter_upwards [self_mem_nhdsWithin] with r hr
    exact (actual_homogeneous_weighted_normal_readout (rp.trans hr) (sn r hr) ψ η).symm
  exact ⟨X,W⟩

theorem ActualHomogeneousJostData.actual_nonnegative_deformation_static_positive_pair
    {P:PhysicalWeylProblem} {τ:ℝ→ℝ} (J:ActualHomogeneousJostData P τ)
    (B:WeylBackground P) {d₀ p₀ p₁ l B₀ U₀:ℝ}
    (T:HorizonLimits P.R J.k d₀ p₀ p₁ l B₀ U₀ P.d P.s P.p P.b P.M)
    (nonneg:∀r>P.R,0≤actualHomogeneousDeformedPotential P r):
    (∀r>P.R,Real.sqrt P.R*P.R≤(homogeneousBFValue (J.ψ 0) r).re∧
      0≤(homogeneousBFWeightedNormal P.s (J.ψ 0) (J.η 0) r).re)∧
      ((∃r>P.R,0<actualHomogeneousDeformedPotential P r)→0<(J.α 0).re):=by
  have z0:(0:ℂ)∈closedLaplace:=by change 0≤(0:ℂ).re;norm_num
  obtain ⟨st,_⟩:=StaticFrequency.actual_horizon_real_speed_redshift_limits T B.geom
  obtain ⟨Xt,Wt⟩:=homogeneous_static_weighted_BF_tip T.radius (J.physical_rows B T z0).2 st (fun r hr=>(T.speed r hr).ne')
  let x:=fun r=>(homogeneousBFValue (J.ψ 0) r).re
  let w:=fun r=>(homogeneousBFWeightedNormal P.s (J.ψ 0) (J.η 0) r).re
  let a:=fun r=>r/P.s r
  let b:=fun r=>actualHomogeneousDeformedPotential P r/(r*P.s r)
  let c:=Real.sqrt P.R*P.R
  have cp:0<c:=mul_pos (Real.sqrt_pos.mpr T.radius) T.radius
  have x0:Tendsto x (𝓝[>]P.R) (𝓝 c):=by
    simpa [x,c,Function.comp_def,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im] using
      Complex.continuous_re.continuousAt.tendsto.comp Xt
  have w0:Tendsto w (𝓝[>]P.R) (𝓝 0):=by
    simpa [w,Function.comp_def] using Complex.continuous_re.continuousAt.tendsto.comp Wt
  have H:RealBFPair P.R 0 P.s (actualHomogeneousDeformedPotential P) x w:=
    actual_homogeneous_real_parts_BF_pair B (by simpa using J.real_rows B T z0)
  have X(r:ℝ)(hr:P.R<r):HasDerivAt x (a r*w r) r:=H.field r hr
  have W(r:ℝ)(hr:P.R<r):HasDerivAt w (b r*x r) r:=by simpa [b] using H.normal r hr
  have ap(r:ℝ)(hr:P.R<r):0<a r:=div_pos (T.radius.trans hr) (T.speed r hr)
  have bn(r:ℝ)(hr:P.R<r):0≤b r:=div_nonneg (nonneg r hr) (mul_pos (T.radius.trans hr) (T.speed r hr)).le
  have E:=nonnegative_cooperative_static_pair cp X W ap bn x0 w0
  refine ⟨E.1,?_⟩
  rintro ⟨r,hr,pr⟩
  have UV:Tendsto w atTop (𝓝 (J.α 0).re):=
    Complex.continuous_re.continuousAt.tendsto.comp (actual_homogeneous_weighted_BF_normal_limit B (J.physical_BF B T z0))
  exact positive_terminal_of_strict_static_load cp X W ap bn x0 w0 UV
    ⟨r,hr,div_pos pr (mul_pos (T.radius.trans hr) (T.speed r hr))⟩

#print axioms ActualHomogeneousJostData.actual_nonnegative_deformation_static_positive_pair
end AdS4CFT3.Scalar.Thermal.Homogeneous
