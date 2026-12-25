import AdS4CFT3.ThermalHairHomogeneousLegacyBFMassRatio

/-! # The physical normalized lapse has no inverse-radius or curvature term

The radial lapse equation is D′=γD r p². A true BF gradient
has r²p→0, so the derivative quotient against (r⁻¹)²
tends to zero. With D→1, L'Hôpital gives the sharper
r²(D−1)→0. This is sufficient for the actual positive
angular optical UV chart and compatible with the genuine
hyperbolic mass-curvature term in S.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Homogeneous
open Filter Set Real
open scoped Topology

theorem physical_lapse_second_radius_rate {R γ:ℝ} {D p:ℝ→ℝ}
    (J:∀r>R,HasDerivAt D (D r*γ*r*(p r)^2) r)
    (D1:Tendsto D atTop (𝓝 1))
    (P0:Tendsto (fun r=>r^2*p r) atTop (𝓝 0)):
    Tendsto (fun r=>r^2*(D r-1)) atTop (𝓝 0):=by
  have a:∀ᶠ r in atTop,HasDerivAt (fun x=>D x-1) (D r*γ*r*(p r)^2) r:=
    (eventually_gt_atTop R).mono fun r hr=>(J r hr).sub_const 1
  have b:∀ᶠ r:ℝ in atTop,HasDerivAt (fun x=>(x⁻¹)^2) (-2/r^3) r:=by
    filter_upwards [eventually_gt_atTop (0:ℝ)] with r rp
    apply ((hasDerivAt_inv rp.ne').fun_pow 2).congr_deriv
    field_simp [rp.ne'] <;> ring_nf <;> simp [rp.ne']
  have bn:∀ᶠ r:ℝ in atTop,-2/r^3≠0:=
    (eventually_ne_atTop (0:ℝ)).mono fun r rn=>div_ne_zero (by norm_num) (pow_ne_zero 3 rn)
  have q:Tendsto (fun r=>D r*γ*r*(p r)^2/(-2/r^3)) atTop (𝓝 0):=by
    have T:=((D1.mul (P0.pow 2)).const_mul (-(γ/2)))
    simp only [zero_pow (by norm_num:2≠0),mul_zero] at T
    apply T.congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with r hr
    field_simp [hr.ne'] <;> ring
  have da:Tendsto (fun r=>D r-1) atTop (𝓝 0):=by simpa only [sub_self] using D1.sub_const 1
  have db:Tendsto (fun r:ℝ=>(r⁻¹)^2) atTop (𝓝 0):=by
    simpa only [zero_pow (by norm_num:2≠0)] using (tendsto_inv_atTop_zero (𝕜:=ℝ)).pow 2
  have E:=HasDerivAt.lhopital_zero_atTop a b bn da db q
  apply E.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with r rp
  field_simp [rp.ne'] <;> ring

#print axioms physical_lapse_second_radius_rate
end AdS4CFT3.Scalar.Thermal.Homogeneous
