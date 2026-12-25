import AdS4CFT3.ThermalHairPolarDynamicUVBackgroundRates

/-! # A true BF normal row upgrades a finite normal trace to a strong logarithmic trace

The normal derivative has the actual BF form
N′=[A(N−3X/2)+C X]/r. Finite limits of r² A,r² C,
N→α and X/r→0 imply r²N′→0. L'Hôpital against 1/r
gives r(N−α)→0, so the physical BF logarithm times
the difference tends to zero. This is an ordinary
radial theorem and does not assume differentiability
of infinite cutoff limits in a parameter.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Homogeneous
open Set Filter Real
open Polar.Flux.DynamicChart.UVScale
open scoped Topology

theorem BF_normal_radial_rate {R α a c:ℝ} {X N A C:ℝ→ℝ}
    (X0:Tendsto (fun r=>X r/r) atTop (𝓝 0))
    (N0:Tendsto N atTop (𝓝 α))
    (A0:Tendsto (fun r=>r^2*A r) atTop (𝓝 a))
    (C0:Tendsto (fun r=>r^2*C r) atTop (𝓝 c))
    (J:∀r>R,HasDerivAt N ((A r*(N r-(3/2)*X r)+C r*X r)/r) r):
    Tendsto (fun r=>r*(N r-α)) atTop (𝓝 0):=by
  have Nr:Tendsto (fun r=>N r/r) atTop (𝓝 0):=by
    simpa only [div_eq_mul_inv,mul_zero] using N0.mul (tendsto_inv_atTop_zero (𝕜:=ℝ))
  have K:=((A0.mul (Nr.sub (X0.const_mul (3/2:ℝ)))).add (C0.mul X0)).neg
  simp only [mul_zero,sub_zero,add_zero,neg_zero] at K
  have q:Tendsto (fun r=>((A r*(N r-(3/2)*X r)+C r*X r)/r)/(-(r^2)⁻¹)) atTop (𝓝 0):=by
    apply K.congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with r rp
    field_simp [rp.ne'] <;> ring
  have dN:∀ᶠ r in atTop,HasDerivAt (fun x=>N x-α) ((A r*(N r-(3/2)*X r)+C r*X r)/r) r:=
    (eventually_gt_atTop R).mono fun r hr=>(J r hr).sub_const α
  have dI:∀ᶠ r:ℝ in atTop,HasDerivAt (fun x=>x⁻¹) (-(r^2)⁻¹) r:=
    (eventually_ne_atTop (0:ℝ)).mono fun r rn=>hasDerivAt_inv rn
  have nI:∀ᶠ r:ℝ in atTop,-(r^2)⁻¹≠0:=
    (eventually_ne_atTop (0:ℝ)).mono fun r rn=>neg_ne_zero.mpr (inv_ne_zero (pow_ne_zero 2 rn))
  have lim0:Tendsto (fun r=>N r-α) atTop (𝓝 0):=by simpa only [sub_self] using N0.sub_const α
  have L:=HasDerivAt.lhopital_zero_atTop dN dI nI lim0 (tendsto_inv_atTop_zero (𝕜:=ℝ)) q
  apply L.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with r rp
  field_simp [rp.ne']

theorem BF_normal_logarithmic_rate {μ α:ℝ} {N:ℝ→ℝ} (mp:0<μ)
    (N1:Tendsto (fun r=>r*(N r-α)) atTop (𝓝 0)):
    Tendsto (fun r=>Real.log (r/μ)*(N r-α)) atTop (𝓝 0):=by
  have L:Tendsto (fun r:ℝ=>Real.log (r/μ)/r) atTop (𝓝 0):=by
    simpa only [Real.rpow_one] using shifted_log_small_power mp zero_lt_one
  have E:=L.mul N1
  simp only [mul_zero] at E
  apply E.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with r rp
  field_simp [rp.ne']

#print axioms BF_normal_radial_rate
#print axioms BF_normal_logarithmic_rate
end AdS4CFT3.Scalar.Thermal.Homogeneous
