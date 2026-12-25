import AdS4CFT3.ThermalHairPolarUVCodazziAlgebra
import AdS4CFT3.ThermalHairPolarUVCodazziJets

/-!
# Cancellation of the background anisotropy in the pressure Ward contact

The raw radial extrinsic anisotropy and intrinsic time curvature differ
precisely at order r⁻². Their canonical difference has vanishing order-two
coefficient because the actual compact saddle has F−r²→−1. Merely
assuming an asymptotically planar redshift would give the wrong answer.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.UV
open Filter Set Real Hamilton
open scoped Topology

def cutoffAnisotropy (D S : ℝ→ℝ) (r : ℝ) := Codazzi.backgroundDifference (timeSlope D S r:ℂ) (radialWeight D S r:ℂ) (r:ℂ)

theorem second_redshift {g γ R : ℝ} {D S φ : ℝ→ℝ} (A : QPolarBackData g γ R D S φ) (F : Rates D S φ)
    (K : Tendsto (fun r : ℝ=>S r/D r-r^2) atTop (𝓝 (-1))) :
    Tendsto (fun r : ℝ=>r^2*(r*timeSlope D S r-2)) atTop (𝓝 2) := by
  let q:=fun r : ℝ=>r^2*D r/S r
  have Q:Tendsto q atTop (𝓝 1):=by
    apply (show Tendsto (fun r : ℝ=>D r/(S r/r^2)) atTop (𝓝 1) by simpa only [Pi.div_def,div_one] using F.lapse.div F.speed one_ne_zero).congr'
    filter_upwards [eventually_gt_atTop R] with r e;dsimp [q];field_simp [(A.speed r e).ne',(A.radius.trans e).ne'] <;> ring
  have V:Tendsto (fun r : ℝ=>r^2*qPotential g (φ r)) atTop (𝓝 0):=by
    apply (show Tendsto (fun r=>(r*φ r)^2*(-(9/8)+(g/4)*(φ r)^2)) atTop (𝓝 0) by
      simpa using (F.scalarFast.pow 2).mul (((F.scalar.pow 2).const_mul (g/4)).const_add (-(9/8)))).congr'
    filter_upwards with r;unfold qPotential;ring
  have N:Tendsto (fun r=>r^2*deriv φ r) atTop (𝓝 0):=F.normalFast.congr' (Eventually.of_forall (by intro r;ring))
  have T:=(((Q.neg.sub ((Q.const_mul 3).mul K)).sub ((Q.const_mul (2*γ)).mul V)).add ((N.pow 2).const_mul γ))
  apply (show Tendsto (fun r : ℝ=> -q r-3*q r*(S r/D r-r^2)-2*γ*q r*(r^2*qPotential g (φ r))+γ*(r^2*deriv φ r)^2) atTop (𝓝 2) by
    convert T using 1 <;> norm_num).congr'
  filter_upwards [eventually_gt_atTop R] with r e
  have rp:=(A.radius.trans e).ne';have dp:=(A.lapse r e).ne';have sp:=(A.speed r e).ne'
  have B:deriv S r=(-D r-S r-D r*r^2*qPolarMultiplier g γ φ r)/r:=by
    apply (eq_div_iff rp).mpr;linear_combination A.angular r e
  dsimp [q,timeSlope,qOrbitSlope];rw [B,A.logLapse r e];unfold qPolarMultiplier
  field_simp [rp,dp,sp] <;> ring

theorem canonical_anisotropy {g γ R : ℝ} {D S φ : ℝ→ℝ} (A : QPolarBackData g γ R D S φ) (F : Rates D S φ)
    (K : Tendsto (fun r : ℝ=>S r/D r-r^2) atTop (𝓝 (-1))) :
    Tendsto (fun r : ℝ=>(r:ℂ)^2*cutoffAnisotropy D S r) atTop (𝓝 0) := by
  have b:=second_redshift A F K
  have X:Tendsto (fun r : ℝ=>(r:ℂ)^2*((r:ℂ)*(timeSlope D S r:ℂ)-2)) atTop (𝓝 2):=by
    simpa only [Function.comp_def,Complex.ofReal_mul,Complex.ofReal_pow,Complex.ofReal_sub,Complex.ofReal_ofNat] using
      (Complex.continuous_ofReal.tendsto (2:ℝ)).comp b
  have w:Tendsto (fun r : ℝ=>(r:ℂ)*(radialWeight D S r:ℂ)) atTop (𝓝 1):=by
    simpa only [Function.comp_def,Complex.ofReal_mul,Complex.ofReal_one] using
      (Complex.continuous_ofReal.tendsto (1:ℝ)).comp (radial_weight_limit A F)
  apply (show Tendsto (fun r : ℝ=>(r:ℂ)^2*((r:ℂ)*(timeSlope D S r:ℂ)-2)/(2*((r:ℂ)*(radialWeight D S r:ℂ)))-1) atTop (𝓝 0) by
    simpa [Pi.div_def] using (X.div (w.const_mul 2) (by norm_num)).sub_const 1).congr'
  filter_upwards [eventually_gt_atTop R] with r e
  dsimp only [cutoffAnisotropy,Codazzi.backgroundDifference]
  field_simp [Complex.ofReal_ne_zero.mpr (A.radius.trans e).ne',Complex.ofReal_ne_zero.mpr (radial_weight_jet A e).1.ne'] <;> ring

#print axioms second_redshift
#print axioms canonical_anisotropy
end AdS4CFT3.Scalar.Thermal.Polar.UV
