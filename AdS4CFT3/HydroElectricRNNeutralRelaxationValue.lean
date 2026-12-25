import AdS4CFT3.HydroElectricRNTensorMomentIdentity
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
/-!
# Closed neutral AdS₄ relaxation integral

For a neutral brane the retarded tensor weight is (1+u²)/(1+u+u²).
A global real primitive and its endpoint values give the explicit
three-dimensional second-order shear coefficient. Reference normalization:
Bhattacharyya, Loganayagam, Mandal, Minwalla and Sharma, arXiv:0809.4272,
eqs. (4.9)--(4.10), with τΠ=b−τω, b=1/r_h.
-/
noncomputable section
set_option maxHeartbeats 250000
open Real Complex Set MeasureTheory
open scoped Interval
namespace AdS4CFT3.Planar.Hydro.FluidGravity.Relax.Neutral
open Kernel Moment

def denominator (u:ℝ) := 1+u+u^2
def integrand (u:ℝ) := (1+u^2)/denominator u
def primitive (u:ℝ) := u-Real.log (denominator u)/2+
  Real.arctan ((2*u+1)/Real.sqrt 3)/Real.sqrt 3
def coefficient:ℝ:=1-Real.log 3/2+Real.pi/(6*Real.sqrt 3)

theorem den_pos (x:ℝ):0<denominator x:=by unfold denominator;nlinarith only [sq_nonneg (2*x+1)]

theorem primitive_derivative (x:ℝ) : HasDerivAt primitive (integrand x) x := by
  have X:=hasDerivAt_id' x
  have D:HasDerivAt denominator (1+2*x) x:=by
    apply ((X.const_add 1).fun_add (X.fun_pow 2)).congr_deriv;ring
  have A:=((X.const_mul 2).add_const 1).div_const (Real.sqrt 3)
  have T:=(Real.hasDerivAt_arctan ((2*x+1)/Real.sqrt 3)).comp x A
  apply ((X.fun_sub ((D.log (den_pos x).ne').div_const 2)).fun_add (T.div_const (Real.sqrt 3))).congr_deriv
  have s:Real.sqrt (3:ℝ)^2=3:=Real.sq_sqrt (by norm_num)
  have p:0<1+((2*x+1)/Real.sqrt 3)^2:=by positivity
  unfold integrand;field_simp [(den_pos x).ne',p.ne',(show (Real.sqrt (3:ℝ))≠0 by positivity)]
  unfold denominator;ring_nf;norm_num [Real.sq_sqrt] <;>ring

theorem closed_integral : (∫u in (0:ℝ)..1,integrand u)=coefficient := by
  have ic:Continuous integrand:=by unfold integrand;apply Continuous.div (by fun_prop) (by unfold denominator;fun_prop) (fun x=>(den_pos x).ne')
  have E:=intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=(0:ℝ)) (b:=1) (fun x _=>primitive_derivative x) (ic.intervalIntegrable ..)
  rw [E];unfold primitive denominator coefficient
  have q:3/Real.sqrt (3:ℝ)=Real.sqrt 3:=by
    apply (div_eq_iff (show Real.sqrt (3:ℝ)≠0 by positivity)).mpr;nlinarith only [Real.sq_sqrt (show 0≤(3:ℝ) by norm_num)]
  norm_num [q,one_div,Real.arctan_sqrt_three,Real.arctan_inv_sqrt_three,Real.log_one] <;>ring 

theorem neutral_coefficient :
    DC.lift (op (show (0:ℝ)<3 by norm_num) (seed (show (0:ℝ)<3 by norm_num))) 0=(coefficient:ℂ) := by
  let hot:(0:ℝ)<3:=by norm_num
  rw [projected_operator hot,←closed_integral,←intervalIntegral.integral_ofReal]
  rw [←intervalIntegral.integral_neg];apply intervalIntegral.integral_congr;intro u hu
  rw [uIcc_of_le zero_le_one] at hu;unfold DC.lift seed
  change -((1+(u:ℂ)^2)*(-(1-(0:ℂ)*((DC.clip u:ℝ):ℂ))/((Tensor.regularizer 0 (DC.clip u):ℝ):ℂ)))=(integrand u:ℝ)
  rw [DC.clip_val hu];unfold Tensor.regularizer integrand denominator;push_cast;ring

end AdS4CFT3.Planar.Hydro.FluidGravity.Relax.Neutral
