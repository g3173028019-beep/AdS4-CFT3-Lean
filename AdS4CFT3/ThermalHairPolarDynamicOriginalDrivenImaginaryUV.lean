import AdS4CFT3.ThermalHairPolarDynamicBFDrivenImaginaryPair
import AdS4CFT3.ThermalHairPolarDynamicRobinOriginalImaginaryUV

/-!
# Actual driven scalar imaginary Wronskian at zero metric source

The original canonical metric/scalar pair is not the probe
KG normal. The verified scaled normal correction and
gravitational decay reduce the true physical imaginary
energy to 2γ Im(conj β α), including finite background
hair and all complex frequencies. This provides the
correct sign for the physical scalar Weyl response.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart.UVScale
open Filter Set Complex ComplexConjugate Real
open scoped Topology

theorem original_driven_imaginary_uv_limit {g l μ:ℝ} {x:ℝ → Coordinates} {u:ℝ→Quad}
    {α β X0 C0 z:ℂ} (gn:g≠0) (ln:l≠0) (l2:l+2≠0) (mp:0<μ)
    (X:Tendsto x atTop (𝓝 (uvOrigin l)))
    (rho:∀ᶠ r in atTop,x r 5=(r⁻¹)^2)
    (bg:Tendsto (fun r=>r^(3/8:ℝ)*(x r 3)) atTop (𝓝 0))
    (src:Tendsto (fun r=>rawBFValue (fromCoordinates g l (x r)) r (u r)-
      (Real.log (r/μ):ℂ)*α) atTop (𝓝 β))
    (normal:Tendsto (fun r=>(Real.log (r/μ):ℂ)*
      (rawBFNormal (fromCoordinates g l (x r)) r (u r)-α)) atTop (𝓝 0))
    (geom:Tendsto (fun r=>(u r).grav) atTop (𝓝 X0))
    (area:Tendsto (fun r:ℝ=>(r:ℂ)*(u r).area) atTop (𝓝 C0)):
    Tendsto (fun r=>imaginaryEnergy (originalRobinCanonical (fromCoordinates g l (x r)) r z (u r)))
      atTop (𝓝 (2*g*(conj β*α).im)):=by
  let q:=fun r=>fromCoordinates g l (x r)
  let Y:=fun r=>reducedBFValue r (u r)
  let N:=fun r=>rawBFNormal (q r) r (u r)
  let E:=fun r=>scalarRobinNormalError (q r) r z (u r)
  have tr:=reduced_BF_Robin_trace mp X area src
  have A:=driven_BF_imaginary_pair_limit mp tr normal
  have fc:Tendsto (fun r=>(q r).F) atTop (𝓝 1):=by
    simpa [q,fromCoordinates,uvOrigin] using (tendsto_pi_nhds.mp X) 1
  have sc:Tendsto (fun r=>2*g*(q r).F*(conj (Y r)*N r).im)
      atTop (𝓝 (2*g*(conj β*α).im)):=by
    simpa only [mul_one] using (fc.const_mul (2*g)).mul A
  have E0:=complex_original_robin_error_pair_zero (z:=z) mp l2 X bg src normal geom area
  have EI:Tendsto (fun r=>(conj (Y r)*E r).im) atTop (𝓝 0):=
    Complex.continuous_im.continuousAt.tendsto.comp E0
  have GM:=original_robin_grav_momentum_from_physical_trace (z:=z) gn ln l2 mp X rho src normal area geom
  have G:Tendsto (fun r=>conj (u r).grav*originalRobinGravMomentum (q r) r z (u r)) atTop (𝓝 0):=by
    simpa only [Function.comp_apply,mul_zero] using (Complex.continuous_conj.continuousAt.tendsto.comp geom).mul GM
  have GI:Tendsto (fun r=>(conj (u r).grav*originalRobinGravMomentum (q r) r z (u r)).im) atTop (𝓝 0):=
    Complex.continuous_im.continuousAt.tendsto.comp G
  have full:Tendsto (fun r=>(conj (u r).grav*originalRobinGravMomentum (q r) r z (u r)).im+
    (2*g*(q r).F)*(conj (Y r)*N r).im+(conj (Y r)*E r).im) atTop (𝓝 (2*g*(conj β*α).im)):=by
    simpa only [zero_add,add_zero] using (GI.add sc).add EI
  have nd:=coordinates_eventually_nondegenerate gn ln l2 X
  apply full.congr'
  filter_upwards [rho,nd,fc.eventually (Ioi_mem_nhds (by norm_num:(0:ℝ)<1)),eventually_gt_atTop (0:ℝ)] with r h nd f rp
  rw [original_imaginary_scalar_robin_exact (q r) r 0 z (u r) rp f nd.total h]
  change _=(conj (u r).grav*originalRobinGravMomentum (q r) r z (u r)).im+
    (conj (Y r)*((2*g*(q r).F:ℝ)*(N r-(0:ℂ)*Y r)+E r)).im
  simp only [zero_mul,sub_zero]
  simp only [Complex.add_im,Complex.add_re,Complex.mul_im,Complex.mul_re,Complex.ofReal_im,Complex.ofReal_re,
    zero_mul,mul_zero,sub_zero,add_zero]
  ring

theorem original_robin_imaginary_uv_limit {g l μ κ:ℝ} {x:ℝ → Coordinates} {u:ℝ→Quad}
    {α X0 C0 z:ℂ} (gn:g≠0) (ln:l≠0) (l2:l+2≠0) (mp:0<μ)
    (X:Tendsto x atTop (𝓝 (uvOrigin l)))
    (rho:∀ᶠ r in atTop,x r 5=(r⁻¹)^2)
    (bg:Tendsto (fun r=>r^(3/8:ℝ)*(x r 3)) atTop (𝓝 0))
    (src:Tendsto (fun r=>rawBFValue (fromCoordinates g l (x r)) r (u r)-
      (Real.log (r/μ):ℂ)*α) atTop (𝓝 ((κ:ℂ)*α)))
    (normal:Tendsto (fun r=>(Real.log (r/μ):ℂ)*
      (rawBFNormal (fromCoordinates g l (x r)) r (u r)-α)) atTop (𝓝 0))
    (geom:Tendsto (fun r=>(u r).grav) atTop (𝓝 X0))
    (area:Tendsto (fun r:ℝ=>(r:ℂ)*(u r).area) atTop (𝓝 C0)):
    Tendsto (fun r=>imaginaryEnergy (originalRobinCanonical (fromCoordinates g l (x r)) r z (u r)))
      atTop (𝓝 0):=by
  have J:=original_driven_imaginary_uv_limit (z:=z) gn ln l2 mp X rho bg src normal geom area
  have e:(conj ((κ:ℂ)*α)*α).im=0:=by
    simp only [map_mul,Complex.conj_ofReal,Complex.mul_im,Complex.mul_re,
      Complex.ofReal_re,Complex.ofReal_im,Complex.conj_im,Complex.conj_re]
    ring
  simpa only [e,mul_zero] using J

#print axioms original_driven_imaginary_uv_limit
#print axioms original_robin_imaginary_uv_limit
end AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart.UVScale
