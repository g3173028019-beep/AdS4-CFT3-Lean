import AdS4CFT3.HydroElectricRNFiniteKHomogeneousHotOpticalWronskian
/-!
# Actual charged photon Wronskian with simultaneous momentum perturbation

The physical static homogeneous optical polynomial X=1−γu
is a genuine solution at K=c=s=0. For arbitrary finite-K
regular axial fields the modified Wronskian derivative
retains the exact momentum load difference K−cu. With unit
UV source it gives a radial moment identity for the full
Green response G+γ, including both frequency and momentum
corrections. This is the nonperturbative basis for the
hot longitudinal incoherent-diffusion coefficient.
-/
noncomputable section
set_option maxHeartbeats 220000
open Real Complex Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.HotPhotonHydro
open HomogeneousStatic HomogeneousOptical

def weightedOpticalMoment (a:ℝ) (n:ℕ) (Y:ℝ→ℂ):ℂ:=
  ∫u in (0:ℝ)..1,(u:ℂ)^n*staticX a u*Y u

lemma general_optical_DW_deriv {a K c:ℝ} (ha:0≤a) {s:ℂ} {Y D:ℝ→ℂ}
    (A:RegularEF a K c s Y D) {u:ℝ} (U:u∈Ioo 0 1):
    HasDerivAt (staticDW a s Y D)
      (2*s*(gamma a:ℂ)*Y u+(K:ℂ)*staticX a u*Y u-(c:ℂ)*(u:ℂ)*staticX a u*Y u) u:=by
  obtain ⟨Z,P,Q,E⟩:=A.equation u U
  apply (((fp_is_deriv a u).ofReal_comp.fun_mul
    (((staticX_derivative a u).fun_mul Q).fun_add (P.const_mul (gamma a:ℂ)))).fun_sub
      (((staticX_derivative a u).const_mul (2*s)).fun_mul P)).congr_deriv
  have H:=actual_staticX_equation ha u
  unfold V at H E
  push_cast at H E
  simp only [zero_mul,sub_zero,zero_sub,zero_add] at H
  linear_combination (norm:=ring) staticX a u*E-Y u*H

lemma general_optical_DW_cont {a K c:ℝ} {s:ℂ} {Y D:ℝ→ℂ}
    (A:RegularEF a K c s Y D):
    ContinuousOn (staticDW a s Y D) (Icc 0 1):=by
  have F:ContinuousOn (fun u:ℝ=>(f a u:ℂ)) (Icc 0 1):=
    fun u _=>(fp_is_deriv a u).ofReal_comp.continuousAt.continuousWithinAt
  have X:ContinuousOn (staticX a) (Icc 0 1):=
    fun u _=>(staticX_derivative a u).continuousAt.continuousWithinAt
  exact (F.mul ((X.mul A.slopeC).add (A.fieldC.const_mul (gamma a:ℂ)))).sub
    ((X.const_mul (2*s)).mul A.fieldC)

theorem actual_photon_momentum_Wronskian {a K c:ℝ} (ha:0≤a) {s:ℂ} {Y D:ℝ→ℂ}
    (A:RegularEF a K c s Y D) (src:Y 0=1):
    canonical s Y D+(gamma a:ℂ)=
      s*(1-2*(1-(gamma a:ℂ))*Y 1-2*(gamma a:ℂ)*(∫u in (0:ℝ)..1,Y u))-
      (K:ℂ)*weightedOpticalMoment a 0 Y+(c:ℂ)*weightedOpticalMoment a 1 Y:=by
  have X:ContinuousOn (staticX a) (Icc 0 1):=
    fun u _=>(staticX_derivative a u).continuousAt.continuousWithinAt
  let P0:=fun u:ℝ=>2*s*(gamma a:ℂ)*Y u
  let P1:=fun u:ℝ=>(K:ℂ)*staticX a u*Y u
  let P2:=fun u:ℝ=>(c:ℂ)*(u:ℂ)*staticX a u*Y u
  have C0:ContinuousOn P0 (Icc 0 1):=A.fieldC.const_mul _
  have C1:ContinuousOn P1 (Icc 0 1):=(X.const_mul _).mul A.fieldC
  have C2:ContinuousOn P2 (Icc 0 1):=
    (((Complex.continuous_ofReal.continuousOn.const_mul _).mul X).mul A.fieldC)
  have I0:IntervalIntegrable P0 volume 0 1:=C0.intervalIntegrable_of_Icc zero_le_one
  have I1:IntervalIntegrable P1 volume 0 1:=C1.intervalIntegrable_of_Icc zero_le_one
  have I2:IntervalIntegrable P2 volume 0 1:=C2.intervalIntegrable_of_Icc zero_le_one
  have CI:IntervalIntegrable (fun u=>P0 u+P1 u-P2 u) volume 0 1:=(I0.add I1).sub I2
  have J:=intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one (general_optical_DW_cont A)
    (fun u U=>general_optical_DW_deriv ha A U) CI
  have left:staticDW a s Y D 0=D 0+(gamma a:ℂ)-2*s:=by simp [staticDW,staticX,f,src]
  have right:staticDW a s Y D 1= -2*s*(1-(gamma a:ℂ))*Y 1:=by simp [staticDW,staticX,f]
  have E:(∫u in (0:ℝ)..1,P0 u+P1 u-P2 u)=
      (∫u in (0:ℝ)..1,P0 u)+(∫u in (0:ℝ)..1,P1 u)-(∫u in (0:ℝ)..1,P2 u):=by
    calc
      _ = (∫u in (0:ℝ)..1,P0 u+P1 u)-(∫u in (0:ℝ)..1,P2 u):=
        intervalIntegral.integral_sub (I0.add I1) I2
      _ = _:=by rw [intervalIntegral.integral_add I0 I1]
  change (∫u in (0:ℝ)..1,P0 u+P1 u-P2 u)=_ at J
  rw [E,left,right] at J
  have e0:(∫u in (0:ℝ)..1,P0 u)=2*s*(gamma a:ℂ)*(∫u in (0:ℝ)..1,Y u):=
    intervalIntegral.integral_const_mul _ _
  have e1:(∫u in (0:ℝ)..1,P1 u)=(K:ℂ)*weightedOpticalMoment a 0 Y:=by
    rw [weightedOpticalMoment,←intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro u U
    unfold P1
    ring
  have e2:(∫u in (0:ℝ)..1,P2 u)=(c:ℂ)*weightedOpticalMoment a 1 Y:=by
    rw [weightedOpticalMoment,←intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro u U
    unfold P2
    ring
  rw [e0,e1,e2] at J
  unfold canonical
  rw [src,mul_one]
  linear_combination (norm:=ring) J

end AdS4CFT3.Planar.Hydro.FiniteKStability.HotPhotonHydro
