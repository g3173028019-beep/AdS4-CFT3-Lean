import AdS4CFT3.ThermalHairPolarUVRadialGauge

/-!
# The strong BF response is invariant under the source-preserving radial gauge

The scalar transforms by v↦v−φ′ξʳ. The background condensate may include
a logarithm. Both the weighted value and the logarithmically weighted
normal of that displacement nevertheless vanish. The proof uses the
true second-normal estimate and the actual gauge generator jet.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.UV
open Real Set Filter Hamilton
open scoped Topology

def matterLie (φ : ℝ→ℝ) (ξ : ℝ→ℂ) (r : ℝ) := ((deriv φ r:ℝ):ℂ)*ξ r
def gaugeMatterField (φ : ℝ→ℝ) (ξ v : ℝ→ℂ) (r : ℝ) := v r-matterLie φ ξ r

lemma log_over_root {μ : ℝ} (m : 0<μ) : Tendsto (fun r : ℝ=>qCutScaleLog μ r/r^(1/2:ℝ)) atTop (𝓝 0) := by
  have a:=(isLittleO_log_rpow_atTop (by norm_num : (0:ℝ)<1/2)).tendsto_div_nhds_zero
  have b:=tendsto_inv_atTop_zero.comp (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/2))
  apply (show Tendsto (fun r : ℝ=>log r/r^(1/2:ℝ)-log μ*(r^(1/2:ℝ))⁻¹) atTop (𝓝 0) by
    simpa only [Function.comp_def,Pi.div_def,mul_zero,sub_zero] using a.sub (b.const_mul (log μ))).congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with r p;simp [qCutScaleLog,Real.log_div p.ne' m.ne'];ring

theorem matter_lie_strong_zero {g γ R : ℝ} {D S φ : ℝ→ℝ} (A : QPolarBackData g γ R D S φ)
    (F : Rates D S φ) (P : ∀r,R<r → DifferentiableAt ℝ (deriv φ) r)
    {H ξ : ℝ→ℂ} {h : ℂ} (G : RadialGauge R D S H ξ h) {μ : ℝ} (m : 0<μ) :
    StrongBF μ (matterLie φ ξ) 0 0 := by
  have n0:Tendsto (fun r : ℝ=>r^2*deriv φ r) atTop (𝓝 0):=F.normalFast.congr' (Eventually.of_forall (by intro r;ring))
  have n:Tendsto (fun r : ℝ=>(r:ℂ)^2*((deriv φ r:ℝ):ℂ)) atTop (𝓝 0):=by
    simpa only [Function.comp_def,Complex.ofReal_mul,Complex.ofReal_pow,Complex.ofReal_zero] using
      (Complex.continuous_ofReal.tendsto (0:ℝ)).comp n0
  have n':Tendsto (fun r : ℝ=>(r:ℂ)^3*((deriv (deriv φ) r:ℝ):ℂ)) atTop (𝓝 0):=by
    simpa only [Function.comp_def,Complex.ofReal_mul,Complex.ofReal_pow,Complex.ofReal_zero] using
      (Complex.continuous_ofReal.tendsto (0:ℝ)).comp (true_scalar_second_normal A F P)
  have inv0:=tendsto_inv_atTop_zero.comp (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/2))
  have inv:Tendsto (fun r : ℝ=>((r^(1/2:ℝ):ℝ):ℂ)⁻¹) atTop (𝓝 0):=by
    simpa only [Function.comp_def,Complex.ofReal_zero,Complex.ofReal_inv] using (Complex.continuous_ofReal.tendsto (0:ℝ)).comp inv0
  have logl:Tendsto (fun r : ℝ=>(qCutScaleLog μ r:ℂ)/((r^(1/2:ℝ):ℝ):ℂ)) atTop (𝓝 0):=by
    simpa only [Function.comp_def,Complex.ofReal_zero,Complex.ofReal_div] using (Complex.continuous_ofReal.tendsto (0:ℝ)).comp (log_over_root m)
  have half (r : ℝ) (p : 0<r) : ((r^(3/2:ℝ):ℝ):ℂ)*((r^(1/2:ℝ):ℝ):ℂ)=(r:ℂ)^2:=by
    rw [←Complex.ofReal_mul,←Real.rpow_add p,show (3/2+1/2:ℝ)=2 by norm_num,Real.rpow_two,Complex.ofReal_pow]
  constructor
  · apply (show Tendsto (fun r : ℝ=>((r^(1/2:ℝ):ℝ):ℂ)⁻¹*((r:ℂ)^2*((deriv φ r:ℝ):ℂ))*ξ r) atTop (𝓝 0) by
      simpa only [mul_zero,zero_mul] using (inv.mul n).mul G.tip).congr'
    filter_upwards [eventually_gt_atTop R] with r e
    have p:=A.radius.trans e;have eq:=half r p
    simp only [weighted,matterLie,mul_zero,sub_zero];rw [←eq]
    field_simp [Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos p (1/2:ℝ)).ne']
  · have K:=(((n.const_mul (3/2:ℂ)).add n').mul G.tip).add (n.mul G.velocity)
    apply (show Tendsto (fun r : ℝ=>(qCutScaleLog μ r:ℂ)/((r^(1/2:ℝ):ℝ):ℂ)*
      (((3/2)*((r:ℂ)^2*((deriv φ r:ℝ):ℂ))+(r:ℂ)^3*((deriv (deriv φ) r:ℝ):ℂ))*ξ r+
        ((r:ℂ)^2*((deriv φ r:ℝ):ℂ))*((r:ℂ)*deriv ξ r))) atTop (𝓝 0) by
      simpa only [mul_zero,zero_mul,zero_add,add_zero] using logl.mul K).congr'
    filter_upwards [eventually_gt_atTop R] with r e
    have p:=A.radius.trans e
    have xp:(DifferentiableAt ℝ ξ r):=(G.jet r e).differentiableAt
    have j:=((P r e).hasDerivAt.ofReal_comp).fun_mul xp.hasDerivAt
    have jd:deriv (matterLie φ ξ) r=((deriv (deriv φ) r:ℝ):ℂ)*ξ r+((deriv φ r:ℝ):ℂ)*deriv ξ r:=j.deriv
    simp only [physicalNormal,jd,matterLie,sub_zero]
    field_simp [Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos p (1/2:ℝ)).ne']
    rw [←half r p];ring

theorem StrongBF.gauge_invariant {g γ R : ℝ} {D S φ : ℝ→ℝ} (A : QPolarBackData g γ R D S φ)
    (F : Rates D S φ) (P : ∀r,R<r → DifferentiableAt ℝ (deriv φ) r)
    {H ξ v : ℝ→ℂ} {h α β : ℂ} (G : RadialGauge R D S H ξ h) {μ : ℝ} (m : 0<μ)
    (U : StrongBF μ v α β) (V : ∀r,R<r → DifferentiableAt ℝ v r) : StrongBF μ (gaugeMatterField φ ξ v) α β := by
  have Z:=matter_lie_strong_zero A F P G m
  constructor
  · apply (show Tendsto (fun r=>weighted v r-(qCutScaleLog μ r:ℂ)*α-weighted (matterLie φ ξ) r) atTop (𝓝 β) by
      simpa only [mul_zero,sub_zero] using U.response.sub Z.response).congr'
    filter_upwards with r;dsimp [weighted,gaugeMatterField];ring
  · apply (show Tendsto (fun r : ℝ=>(qCutScaleLog μ r:ℂ)*(physicalNormal v r-α)-
        (qCutScaleLog μ r:ℂ)*physicalNormal (matterLie φ ξ) r) atTop (𝓝 0) by
      simpa only [sub_zero] using U.slope.sub Z.slope).congr'
    filter_upwards [eventually_gt_atTop R] with r e
    have lj:DifferentiableAt ℝ (matterLie φ ξ) r:=((P r e).hasDerivAt.ofReal_comp.fun_mul (G.jet r e)).differentiableAt
    have eq:deriv (gaugeMatterField φ ξ v) r=deriv v r-deriv (matterLie φ ξ) r:=((V r e).hasDerivAt.fun_sub lj.hasDerivAt).deriv
    simp only [physicalNormal,eq,gaugeMatterField];ring

#print axioms matter_lie_strong_zero
#print axioms StrongBF.gauge_invariant
end AdS4CFT3.Scalar.Thermal.Polar.UV
