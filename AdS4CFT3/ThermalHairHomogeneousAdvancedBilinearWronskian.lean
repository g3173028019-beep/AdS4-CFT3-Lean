import AdS4CFT3.ThermalHairHomogeneousOpticalInitialUniqueness
import AdS4CFT3.ThermalHairHomogeneousPhysicalFluxEndpoints

/-!
# One-dimensional true homogeneous regular advanced solution space

At the same complex Laplace frequency the bilinear (not Hermitian)
Wronskian of two true optical master waves is constant. On the
regular advanced horizon both have bounded advanced value and
slope; their Wronskian is exp(2 z tau) S times a bounded expression.
For Re z≥0 this tends to zero, including the oscillatory axis.
Near a nonzero normalized advanced seed the quotient is therefore
constant and has the ratio of the actual horizon amplitudes as
its value. True exterior initial-data uniqueness extends this
proportionality across all possible nodes.

Thus the selected normalized physical Jost family spans the
whole regular advanced homogeneous master solution space, not
merely a selected subfamily. No claim is made about the omitted
static thermal integration-constant variation at z=0.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Homogeneous
open Set Filter Complex
open Polar.Flux Polar.Flux.DynamicChart Polar.Flux.DynamicChart.UVScale
open Polar.Frequency
open scoped Topology

def homogeneousBilinearWronskian (ψ η φ χ:ℝ→ℂ) (r:ℝ):ℂ:=ψ r*χ r-η r*φ r

theorem same_frequency_homogeneous_Wronskian_jet
    {R:ℝ} {s U:ℝ→ℝ} {z:ℂ} {ψ η φ χ:ℝ→ℂ}
    (F:RealOpticalMasterRows R z s U ψ η) (G:RealOpticalMasterRows R z s U φ χ)
    {r:ℝ} (hr:R<r):
    HasDerivAt (homogeneousBilinearWronskian ψ η φ χ) 0 r:=by
  apply (((F.field r hr).fun_mul (G.normal r hr)).fun_sub
    ((F.normal r hr).fun_mul (G.field r hr))).congr_deriv
  ring

theorem same_frequency_advanced_Wronskian_tip
    {R:ℝ} {z:ℂ} {s τ:ℝ→ℝ} {ψ η φ χ b c B C:ℝ→ℂ} {bH cH BH CH:ℂ}
    (F:HomogeneousAdvancedTrace R s τ z ψ η b c bH cH)
    (G:HomogeneousAdvancedTrace R s τ z φ χ B C BH CH)
    (st:Tendsto s (𝓝[>]R) (𝓝 0)) (opt:Tendsto τ (𝓝[>]R) atBot)
    (zp:0≤z.re):
    Tendsto (homogeneousBilinearWronskian ψ η φ χ) (𝓝[>]R) (𝓝 0):=by
  have s0:Tendsto (fun r=>(s r:ℂ)) (𝓝[>]R) (𝓝 0):=by
    simpa only [Function.comp_def,Complex.ofReal_zero] using (Complex.continuous_ofReal.tendsto 0).comp st
  have V:Tendsto (fun r=>(s r:ℂ)*(b r*C r-c r*B r)) (𝓝[>]R) (𝓝 0):=by
    simpa only [zero_mul] using s0.mul ((F.size.mul G.gradient).sub (F.gradient.mul G.size))
  have Q:∀ᶠ r in 𝓝[>]R,‖Complex.exp (z*(τ r:ℂ))‖≤1:=by
    filter_upwards [opt.eventually (eventually_le_atBot (0:ℝ))] with r h
    rw [Complex.norm_exp,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero,←Real.exp_zero]
    exact Real.exp_le_exp.mpr (mul_nonpos_of_nonneg_of_nonpos zp h)
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall (fun _=>norm_nonneg _)) _ (by
    simpa only [norm_zero] using V.norm)
  filter_upwards [Q,F.field,F.normal,G.field,G.normal] with r q e1 e2 e3 e4
  have W:homogeneousBilinearWronskian ψ η φ χ r=
      (Complex.exp (z*(τ r:ℂ)))^2*((s r:ℂ)*(b r*C r-c r*B r)):=by
    unfold homogeneousBilinearWronskian
    rw [e1,e2,e3,e4]
    ring
  rw [W,norm_mul,norm_pow]
  exact (mul_le_mul_of_nonneg_right (show ‖Complex.exp (z*(τ r:ℂ))‖^2≤1 by
    simpa only [one_pow] using pow_le_pow_left₀ (norm_nonneg (Complex.exp (z*(τ r:ℂ)))) q 2)
    (norm_nonneg _)).trans_eq (one_mul _)

theorem same_frequency_regular_advanced_Wronskian_zero
    {R:ℝ} {s U τ:ℝ→ℝ} {z:ℂ} {ψ η φ χ b c B C:ℝ→ℂ} {bH cH BH CH:ℂ}
    (F:RealOpticalMasterRows R z s U ψ η) (G:RealOpticalMasterRows R z s U φ χ)
    (A:HomogeneousAdvancedTrace R s τ z ψ η b c bH cH)
    (T:HomogeneousAdvancedTrace R s τ z φ χ B C BH CH)
    (st:Tendsto s (𝓝[>]R) (𝓝 0)) (opt:Tendsto τ (𝓝[>]R) atBot) (zp:0≤z.re):
    ∀r>R,homogeneousBilinearWronskian ψ η φ χ r=0:=by
  let W:=homogeneousBilinearWronskian ψ η φ χ
  obtain ⟨k,hk⟩:=isOpen_Ioi.exists_is_const_of_deriv_eq_zero isPreconnected_Ioi
    (fun r hr=>(same_frequency_homogeneous_Wronskian_jet F G hr).differentiableAt.differentiableWithinAt)
    (fun r hr=>(same_frequency_homogeneous_Wronskian_jet F G hr).deriv)
  have K:Tendsto W (𝓝[>]R) (𝓝 k):=
    tendsto_const_nhds.congr' (by
      filter_upwards [self_mem_nhdsWithin] with r hr
      exact (hk r hr).symm)
  have k0:=tendsto_nhds_unique K (same_frequency_advanced_Wronskian_tip A T st opt zp)
  intro r hr
  exact (hk r hr).trans k0

#print axioms same_frequency_regular_advanced_Wronskian_zero
end AdS4CFT3.Scalar.Thermal.Homogeneous
