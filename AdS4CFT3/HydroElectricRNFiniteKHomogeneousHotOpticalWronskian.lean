import AdS4CFT3.HydroElectricRNFiniteKHomogeneousHotOpticalGreen
/-!
# Exact all-frequency Wronskian with the physical static optical polynomial

The static normalized field X=1−γu, γ=4a/[3(1+a)],
has a genuine RN equation. For any normalized true
homogeneous optical wave Y_s, its Wronskian with X
minus 2s X Y_s satisfies the exact derivative
2s γ Y_s. Its cutoff endpoint integration gives the
pole-subtracted optical response as a continuous
radial moment, not an externally supplied Kubo jet.
-/
noncomputable section
set_option maxHeartbeats 350000
open Real Complex Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.HomogeneousOptical
open HomogeneousStatic

def staticX (a u:ℝ):ℂ:=1-(gamma a:ℂ)*(u:ℂ)
def staticDW (a:ℝ) (s:ℂ) (Y D:ℝ→ℂ) (u:ℝ):ℂ:=
  (f a u:ℂ)*(staticX a u*D u+(gamma a:ℂ)*Y u)-2*s*staticX a u*Y u

lemma staticX_derivative (a u:ℝ):HasDerivAt (staticX a) (-(gamma a:ℂ)) u:=by
  unfold staticX
  exact (((hasDerivAt_id' u).ofReal_comp.const_mul (gamma a:ℂ)).const_sub 1).congr_deriv (by simp)

lemma staticX_eq (a u:ℝ):staticX a u=HomogeneousStatic.optical a 1 u:=by simp [staticX,HomogeneousStatic.optical]

lemma actual_staticX_equation {a:ℝ} (ha:0≤a) (u:ℝ):
    (fp a u:ℂ)*(-(gamma a:ℂ))-(V a 0 0 u:ℂ)*staticX a u=0:=by
  have E:=actual_static_optical ha 1 u
  rw [lapseD_eq] at E
  rw [staticX_eq]
  unfold V at *
  simp [opticalD] at E ⊢
  exact E

lemma static_DW_derivative {a:ℝ} (ha:0≤a) {s:ℂ} {Y D:ℝ→ℂ}
    (A:RegularEF a 0 0 s Y D) {u:ℝ} (U:u∈Ioo 0 1):
    HasDerivAt (staticDW a s Y D) (2*s*(gamma a:ℂ)*Y u) u:=by
  obtain ⟨Z,P,Q,E⟩:=A.equation u U
  apply (((fp_is_deriv a u).ofReal_comp.fun_mul
    (((staticX_derivative a u).fun_mul Q).fun_add (P.const_mul (gamma a:ℂ)))).fun_sub
      (((staticX_derivative a u).const_mul (2*s)).fun_mul P)).congr_deriv
  have H:=actual_staticX_equation ha u
  linear_combination (norm:=ring) staticX a u*E-Y u*H

lemma static_DW_continuous {a:ℝ} {s:ℂ} {Y D:ℝ→ℂ} (A:RegularEF a 0 0 s Y D):
    ContinuousOn (staticDW a s Y D) (Icc 0 1):=by
  have F:ContinuousOn (fun u:ℝ=>(f a u:ℂ)) (Icc 0 1):=
    fun u _=>(fp_is_deriv a u).ofReal_comp.continuousAt.continuousWithinAt
  have X:ContinuousOn (staticX a) (Icc 0 1):=
    fun u _=>(staticX_derivative a u).continuousAt.continuousWithinAt
  exact (F.mul ((X.mul A.slopeC).add (A.fieldC.const_mul (gamma a:ℂ)))).sub
    ((X.const_mul (2*s)).mul A.fieldC)

theorem actual_hot_optical_Wronskian {a:ℝ} (ha:0≤a) {s:ℂ} {Y D:ℝ→ℂ}
    (A:RegularEF a 0 0 s Y D) (src:Y 0=1):
    canonical s Y D+(gamma a:ℂ)=
      s*(1-2*(1-(gamma a:ℂ))*Y 1-2*(gamma a:ℂ)*(∫u in (0:ℝ)..1,Y u)):=by
  have C:ContinuousOn (fun u=>2*s*(gamma a:ℂ)*Y u) (Icc 0 1):=
    A.fieldC.const_mul _
  have J:=intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one (static_DW_continuous A)
    (fun u U=>static_DW_derivative ha A U) (C.intervalIntegrable_of_Icc zero_le_one)
  have left:staticDW a s Y D 0=D 0+(gamma a:ℂ)-2*s:=by
    simp [staticDW,staticX,f,src]
  have right:staticDW a s Y D 1= -2*s*(1-(gamma a:ℂ))*Y 1:=by
    simp [staticDW,staticX,f]
  rw [intervalIntegral.integral_const_mul,left,right] at J
  unfold canonical
  rw [src,mul_one]
  linear_combination (norm:=ring) J

end AdS4CFT3.Planar.Hydro.FiniteKStability.HomogeneousOptical
