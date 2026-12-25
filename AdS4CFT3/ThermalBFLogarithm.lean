import AdS4CFT3.ThermalBFRelative
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-! The zero-balanced Euler logarithm has a fixed normalization and a
finite constant. Both are obtained from the actual radial integral at
s=0, without commuting the ultraviolet and mass limits. -/
namespace AdS4CFT3.Scalar.Thermal
open Complex Real Set Filter MeasureTheory
open scoped Topology
noncomputable section

def refCore (u y:ℝ):ℝ:=1/((y+u)*(1+y))
lemma reference_core {u y:ℝ}(U:0<u)(Y:0<y):bfCore 1 1 u y=(refCore u y:ℂ):=by
  have T:0<y+u:=add_pos Y U;have Z:0<1+y:=by positivity
  rw[bfCore,posPower_one (div_pos Y T),posPower_neg,posPower_one Z,refCore]
  push_cast;field_simp [Complex.ofReal_ne_zero.mpr Y.ne'] <;> ring
lemma reference_integral {u:ℝ}(U:0<u)(N:u≠1):
    (∫y in Ioi (0:ℝ),refCore u y)= -Real.log u/(1-u):=by
  let f:=fun y:ℝ=>Real.log (y+u)-Real.log (1+y)
  have I:IntegrableOn (refCore u) (Ioi (0:ℝ)):=by
    apply (bfCore_int (a:=1) (b:=1) (by norm_num) (by norm_num) U).re.congr_fun _ measurableSet_Ioi
    intro y Y;change (bfCore 1 1 u y).re=_;rw[reference_core U Y,Complex.ofReal_re]
  have D (y:ℝ)(Y:y∈Ici (0:ℝ)):HasDerivAt f ((1-u)*refCore u y) y:=by
    have E:0<y+u:=by linarith [show 0≤y from Y]
    have H:0<1+y:=by linarith [show 0≤y from Y]
    have V:=(((hasDerivAt_id' y).add_const u).log E.ne').sub (((hasDerivAt_id' y).const_add 1).log H.ne')
    apply V.congr_deriv;unfold refCore;field_simp[E.ne',H.ne'] <;> ring
  have T:Tendsto (fun y:ℝ=>1+y) atTop atTop:=tendsto_atTop_add_const_left atTop _ tendsto_id
  have Q:= (T.const_div_atTop (u-1)).const_add 1
  rw[add_zero] at Q
  have L:Tendsto f atTop (𝓝 0):=by
    have J:=(Real.continuousAt_log one_ne_zero).tendsto.comp Q;rw[Real.log_one] at J
    apply J.congr';filter_upwards [eventually_gt_atTop (0:ℝ)] with y Y
    change Real.log (1+(u-1)/(1+y))=Real.log (y+u)-Real.log (1+y)
    rw[←Real.log_div (add_pos Y U).ne' (show 0<1+y by positivity).ne'];congr 1;field_simp[show 0<1+y by positivity] <;> ring
  have V:=integral_Ioi_of_hasDerivAt_of_tendsto' D (I.const_mul (1-u)) L
  rw[integral_const_mul] at V;change (1-u)*(∫y in Ioi (0:ℝ),refCore u y)=0-(Real.log (0+u)-Real.log (1+0)) at V
  simp only [zero_add,add_zero,Real.log_one,sub_zero,zero_sub] at V
  apply (eq_div_iff (sub_ne_zero.mpr N.symm)).mpr;simpa only[mul_comm] using V
lemma reference_euler {u:ℝ}(U:0<u)(N:u≠1):eulerMode 1 1 0 u=((-Real.log u/(1-u):ℝ):ℂ):=by
  rw[bfEuler_core 1 1 U,←reference_integral U N]
  calc _=∫y in Ioi (0:ℝ),(refCore u y:ℂ):=setIntegral_congr_fun measurableSet_Ioi (fun y Y=>reference_core U Y)
       _=_:=by simpa only[RCLike.ofReal_eq_complex_ofReal] using (integral_ofReal (𝕜:=ℂ) (μ:=volume.restrict (Ioi 0)) (f:=refCore u))
lemma reference_log:Tendsto (fun u:ℝ=>eulerMode 1 1 0 u+(Real.log u:ℂ)) (𝓝[>]0) (𝓝 0):=by
  have H:ContinuousAt (fun u:ℝ=> -(u*Real.log u)/(1-u)) 0:=Real.continuous_mul_log.continuousAt.neg.div (continuousAt_const.sub continuousAt_id) (by norm_num)
  have J:=Complex.continuous_ofReal.continuousAt.comp H
  have T:=J.continuousWithinAt.tendsto (s:=Ioi (0:ℝ))
  simp only[Function.comp_def,zero_mul,neg_zero,sub_zero,zero_div,Complex.ofReal_zero] at T
  apply T.congr';filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0:ℝ)<1)] with u U
  rw[reference_euler U.1 U.2.ne];push_cast;field_simp [show 1-(u:ℂ)≠0 by exact_mod_cast (sub_pos.mpr U.2).ne'] <;> ring

theorem endpoint_finite_part {a b:ℂ}(A:0<a.re)(B:0<b.re):
    Tendsto (fun u:ℝ=>eulerMode a b 0 u+(Real.log u:ℂ)) (𝓝[>]0) (𝓝 (bfConstant a+bfConstant b)):=by
  have X:=bf_change_second A B;have Y:=bf_change_second (a:=1) (by norm_num) A
  have Z:=(Y.add X).add reference_log;rw[add_zero] at Z
  apply Z.congr';filter_upwards [self_mem_nhdsWithin] with u U
  change (eulerMode 1 a 0 u-eulerMode 1 1 0 u)+(eulerMode a b 0 u-eulerMode a 1 0 u)+(eulerMode 1 1 0 u+_)=_
  rw[bfEuler_symmetric 1 a (show 0<u from U)];ring
#print axioms endpoint_finite_part
end
end AdS4CFT3.Scalar.Thermal
