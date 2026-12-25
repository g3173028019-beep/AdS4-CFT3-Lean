import AdS4CFT3.HydroElectricRNDyonicCompactWeightedAverage
/-! ## Restoring the physical integration limits
The fixed-segment operators are here identified with the true EF
horizon primitive and the weighted inverse on every exterior interval.
The horizon endpoint is included without dividing by 1−u. -/
noncomputable section
open Real Complex Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.Planar.Hydro.FluidGravity.DyonicEquilibrium.UniformOdd
open AdS4CFT3.Planar
theorem integral_substitution (F:X) (u:Dom):
    (primitive F) u=∫v in (u:ℝ)..1,DC.lift F v:=by
  have s:=intervalIntegral.smul_integral_comp_mul_add (a:=(0:ℝ)) (b:=1)
    (DC.lift F) ((u:ℝ)-1) 1
  have eq:(fun t:ℝ=>DC.lift F (((u:ℝ)-1)*t+1))=fun t=>term F 0 u t:=by
    funext t;unfold term ray;rw [pow_zero,one_mul];congr 1;ring
  rw [eq] at s
  simp only [mul_zero,zero_add,mul_one,sub_add_cancel] at s
  change (1-(u:ℂ))*(∫t in (0:ℝ)..1,term F 0 u t)=_
  change (((u:ℝ)-1:ℝ):ℂ)*(∫t in (0:ℝ)..1,term F 0 u t)=_ at s
  rw [intervalIntegral.integral_symm (f:=DC.lift F) (u:ℝ) 1] at s
  push_cast at s;linear_combination (norm:=ring) -s

theorem flux_substitution (D Φ F:X) (u:Dom):
    (1-(u:ℂ))^2*(inverseFlux D Φ F) u=
      D u*(∫v in (u:ℝ)..1,(1-(v:ℂ))*DC.lift (Φ*F) v):=by
  let a:=fun v:ℝ=>(1-(v:ℂ))*DC.lift (Φ*F) v
  have s:=intervalIntegral.smul_integral_comp_mul_add (a:=(0:ℝ)) (b:=1) a ((u:ℝ)-1) 1
  have eq:(fun t:ℝ=>a (((u:ℝ)-1)*t+1))=fun t=>(1-(u:ℂ))*term (Φ*F) 1 u t:=by
    funext t;unfold a term;rw [show ((u:ℝ)-1)*t+1=ray u t by unfold ray;ring]
    unfold ray;push_cast;ring
  rw [eq,intervalIntegral.integral_const_mul] at s
  simp only [mul_zero,zero_add,mul_one,sub_add_cancel] at s
  change (1-(u:ℂ))^2*(D u*(∫t in (0:ℝ)..1,term (Φ*F) 1 u t))=_
  change (((u:ℝ)-1:ℝ):ℂ)*((1-(u:ℂ))*(∫t in (0:ℝ)..1,term (Φ*F) 1 u t))=_ at s
  rw [intervalIntegral.integral_symm (f:=a) (u:ℝ) 1] at s
  change _=D u*(∫v in (u:ℝ)..1,a v)
  push_cast at s;linear_combination (norm:=ring) -(D u)*s

end AdS4CFT3.Planar.Hydro.FluidGravity.DyonicEquilibrium.UniformOdd
