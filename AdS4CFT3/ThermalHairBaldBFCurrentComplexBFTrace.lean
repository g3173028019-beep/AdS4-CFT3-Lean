import AdS4CFT3.ThermalHairBaldBFCurrentComplexKGRows

/-! # Actual complex scalar cells obey the real BF exclusion componentwise

The physical radial equation coefficients at real
growth frequency are real on the bald saddle. Any real
linear projection of the original complex scalar cells
therefore obeys the checked real master and exact strong
BF trace. Real and imaginary projections eliminate the
whole complex scalar sector, without assuming a real
basis for the actual incoming system.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.BF.ZeroBalanced
open Filter Set Complex Real
open Polar.Flux Polar.Flux.DynamicChart
open scoped Topology

theorem current_bald_BF_real_projection_trace {μ:ℝ} {w:ℝ→Cell} {α β:ℂ}
    (B:BFPacket (dynBFLog μ) dynBFWeight Bald.speed w α β) (L:ℂ→L[ℝ]ℝ):
    RealWeyl.StrongBF (fun r=>log (r/μ))
      (realCurrentBFValue (fun r=>L (w r 3))) (originalCurrentBFNormal (fun r=>L (w r 3)) (fun r=>L (w r 4)))
      (L α) (L β):=by
  have S(r:ℝ):Bald.speed r=(RealWeyl.f 1 r:ℂ):=by simp [Bald.speed,Bald.f,RealWeyl.f]
  have v(r:ℝ):dynBFWeight r=((r*Real.sqrt r:ℝ):ℂ):=by push_cast;rfl
  refine ⟨?_,?_⟩
  · have H:=L.continuous.continuousAt.tendsto.comp B.response
    apply H.congr'
    filter_upwards with r
    change L (dynBFWeight r*w r 3-dynBFLog μ r*α)=_
    rw [map_sub,v,realLinear_scalar_mul,dynBFLog,realLinear_scalar_mul]
    rfl
  · have H:=L.continuous.continuousAt.tendsto.comp B.normal
    have z0:L 0=0:=map_zero L
    rw [z0] at H
    apply H.congr'
    filter_upwards with r
    change L (dynBFLog μ r*(dynBFWeight r*((3/2)*w r 3+w r 4/((r:ℂ)*Bald.speed r))-α))=_
    rw [dynBFLog,realLinear_scalar_mul,map_sub,v,realLinear_scalar_mul,map_add,S,←Complex.ofReal_mul,
      realLinear_scalar_div,show (3/2:ℂ)=((3/2:ℝ):ℂ) by norm_num,realLinear_scalar_mul]
    rfl


#print axioms current_bald_BF_real_projection_trace

end AdS4CFT3.Scalar.Thermal.BF.ZeroBalanced
