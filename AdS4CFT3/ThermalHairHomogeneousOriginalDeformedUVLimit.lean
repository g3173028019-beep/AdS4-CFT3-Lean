import AdS4CFT3.ThermalHairHomogeneousOriginalQuarticDeformedSign
import AdS4CFT3.ThermalHairHomogeneousLegacyQuarticPhysicalInputs

/-! # Universal UV positive limit of the actual homogeneous BF deformation

The true original quartic BF background has sublinear m/r,
rφ→0 and r²φ′→0. In the exact original homogeneous deformation
all hair corrections vanish at infinity, leaving the universal
hyperbolic curvature margin 3/4 in AdS-radius-one units. Thus
every genuine background in this class has a strictly positive
tail, even when its potential has a negative intermediate region.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Homogeneous
open Set Filter
open Polar.Flux Polar.Flux.DynamicChart Polar.Flux.DynamicChart.UVScale
open Polar.Frequency
open scoped Topology

theorem actual_original_quartic_deformed_UV_limit
    {R γ lam μ t h:ℝ} {m χ φ:QBFArealChart→ℝ}
    (I:LegacyQuarticPhysicalInputs R γ lam μ t h m χ φ):
    Tendsto (actualHomogeneousDeformedPotential (legacyQuarticProblem R γ lam μ t h m χ φ)) atTop (𝓝 (3/4)):=by
  let f:=qBFFamilySlice φ t
  let p:=deriv f
  let V:=fun r=>qBFPotential h (f r)
  let Vp:=fun r=>qBFQuarticForce h (f r)
  let P:=legacyQuarticProblem R γ lam μ t h m χ φ
  have M:Tendsto (fun r=>qBFFamilySlice m t r/r) atTop (𝓝 0):=
    actual_BF_energy_sublinear_mass I.scalePos I.γpos.ne' I.valueBF I.energyUV
  obtain ⟨P1,P2⟩:=strong_BF_amplitude_rates I.scalePos I.valueBF I.normalBF
  have f1:Tendsto (fun r=>r*f r) atTop (𝓝 0):=scaled_decay_unweighted P1
  have p1:Tendsto (fun r=>r^2*p r) atTop (𝓝 0):=scaled_decay_unweighted P2
  have fs:Tendsto (fun r=>(r*f r)^2) atTop (𝓝 0):=by simpa using f1.pow 2
  have F0:Tendsto f atTop (𝓝 0):=by
    apply (show Tendsto (fun r=>(r*f r)*r⁻¹) atTop (𝓝 0) by simpa using f1.mul (tendsto_inv_atTop_zero (𝕜:=ℝ))).congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with r rp
    field_simp [rp.ne']
  have V2:Tendsto (fun r=>r^2*V r) atTop (𝓝 0):=
    legacy_quartic_potential_scaled_zero (R:=R) (h:=h) (fun r hr=>rfl) f1
  have V0:Tendsto V atTop (𝓝 0):=by
    change Tendsto (fun r=>-(9/8)*(f r)^2+h/4*(f r)^4) _ _
    simpa using ((F0.pow 2).const_mul (-(9/8:ℝ))).add ((F0.pow 4).const_mul (h/4))
  have Q0:Tendsto (fun r=>r*Vp r) atTop (𝓝 0):=by
    have L:=f1.mul (((F0.pow 2).const_mul h).const_add (-(9/4:ℝ)))
    simp only [zero_pow (by norm_num:2≠0),mul_zero,zero_mul,zero_add] at L
    apply L.congr'
    filter_upwards with r
    unfold Vp qBFQuarticForce
    ring
  have GR:Tendsto (fun r=>r^2*(p r)^2*(3*r^2-1-2*γ*r^2*V r)) atTop (𝓝 0):=by
    have inv0:=tendsto_inv_atTop_zero (𝕜:=ℝ)
    have L: Tendsto (fun r=>(r^2*p r)^2*(3-(r⁻¹)^2-2*γ*V r)) atTop (𝓝 0):=by
      simpa only [zero_pow (by norm_num:2≠0),mul_zero,sub_zero,zero_mul] using
        (p1.pow 2).mul (((inv0.pow 2).const_sub 3).sub (V0.const_mul (2*γ)))
    apply L.congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with r rp
    field_simp [rp.ne'] <;> ring
  have CR:Tendsto (fun r=>r^3*Vp r*p r) atTop (𝓝 0):=by
    apply (show Tendsto (fun r=>(r*Vp r)*(r^2*p r)) atTop (𝓝 0) by simpa using Q0.mul p1).congr'
    filter_upwards with r
    ring
  have BR:Tendsto (fun r=>originalQuarticHomogeneousDeformedBracket γ h r (m (t,r)) (φ (t,r)) (p r)) atTop (𝓝 (3/4)):=by
    have L:=((((M.const_mul (9/2)).const_add (3/4:ℝ)).add (fs.const_mul (3*h))).sub (V2.const_mul (3*γ)) |>.sub
      (GR.const_mul (2*γ))).add (CR.const_mul (4*γ))
    simp only [mul_zero,zero_add,add_zero,sub_zero] at L
    apply L.congr'
    filter_upwards with r
    unfold originalQuarticHomogeneousDeformedBracket
    change 3/4+(9/2)*(m (t,r)/r)+3*h*(r*f r)^2-3*γ*(r^2*V r)-
      2*γ*(r^2*(p r)^2*(3*r^2-1-2*γ*r^2*V r))+4*γ*(r^3*Vp r*p r)=_
    change _=3/4+(9/2)*(m (t,r)/r)+3*h*r^2*(f r)^2-3*γ*r^2*V r-
      2*γ*(r^2*(p r)^2*(3*r^2-1-2*γ*r^2*V r))+4*γ*(r^3*Vp r*p r)
    ring
  have sp:Tendsto (fun r=>P.s r/r^2) atTop (𝓝 1):=by
    apply legacy_speed_scaled_limit I.lapseUV
    exact legacy_blackening_scaled_limit (Eventually.of_forall fun _=>rfl) M
  have dp:Tendsto P.d atTop (𝓝 1):=I.lapseUV
  have L: Tendsto (fun r=>(P.s r/r^2)*P.d r*originalQuarticHomogeneousDeformedBracket γ h r
      (m (t,r)) (φ (t,r)) (p r)) atTop (𝓝 (3/4)):=by simpa only [one_mul] using (sp.mul dp).mul BR
  apply L.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with r rp
  exact (original_quartic_homogeneous_deformed_readout R γ lam μ t h m χ φ rp.ne').symm

#print axioms actual_original_quartic_deformed_UV_limit
end AdS4CFT3.Scalar.Thermal.Homogeneous
