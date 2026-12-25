import AdS4CFT3.ThermalQuotientRadialSlope
import AdS4CFT3.ThermalQuotientEinstein

/-! Order-α² metric forced by the regular BF zero mode. Gauge: horizon
area radius one, lapse normalized at the conformal boundary. γ=4πG. -/
namespace AdS4CFT3.Scalar.Thermal
open Real Filter Set MeasureTheory
open scoped Topology Interval
noncomputable section

def qNormSlope (u:ℝ):ℝ:=u*(deriv qStatic u)^2
def qLapse2 (γ u:ℝ):ℝ:=2*γ*∫s in (0:ℝ)..u,qNormSlope s
def qMass2 (γ u:ℝ):ℝ:= -γ*(qP u*deriv qStatic u)*qStatic u
def qMassLoad (u:ℝ):ℝ:=qP u*(deriv qStatic u)^2-(9/16)*u^(-(5/2):ℝ)*qStatic u^2
lemma qNorm_cont {u:ℝ}(U:0<u):ContinuousAt qNormSlope u:=continuousAt_id.mul ((qStatic_diff2 U).continuousAt.pow 2)
lemma qHalf_deriv {u:ℝ}(U:0<u):HasDerivAt (fun x=>qStatic x^2/2) (qStatic u*deriv qStatic u) u:=by
  apply (((qStatic_diff U).hasDerivAt.pow 2).div_const 2).congr_deriv;ring
lemma qHalf_integrable:IntervalIntegrable (fun u=>qStatic u*deriv qStatic u) volume 0 1:=by
  apply intervalIntegral.intervalIntegrable_deriv_of_nonneg (g:=fun u=>qStatic u^2/2)
  · rw[uIcc_of_le zero_le_one];exact (qStatic_cont.pow 2).div_const 2
  · rw[min_eq_left zero_le_one,max_eq_right zero_le_one];intro u U;exact qHalf_deriv U.1
  · rw[min_eq_left zero_le_one,max_eq_right zero_le_one];intro u U;exact mul_nonneg (qStatic_pos U.1).le (qStatic_dpos U.1).le
lemma qNorm_bounds {u:ℝ}(U:0<u):
    1/2*(qStatic u*deriv qStatic u)≤qNormSlope u ∧ qNormSlope u≤3/4*(qStatic u*deriv qStatic u):=by
  obtain ⟨L,B⟩:=qStatic_slope U;have D:=(qStatic_dpos U).le
  unfold qNormSlope;constructor <;> nlinarith [mul_le_mul_of_nonneg_right L D,mul_le_mul_of_nonneg_right B D]
lemma qNorm_integrable:IntervalIntegrable qNormSlope volume 0 1:=by
  rw[intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one];have A:=(intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp qHalf_integrable
  apply (A.const_mul (3/4:ℝ)).mono' ((show ContinuousOn qNormSlope (Ioo 0 1) from fun u U=>(qNorm_cont U.1).continuousWithinAt).aestronglyMeasurable measurableSet_Ioo)
  filter_upwards[ae_restrict_mem (μ:=volume) (measurableSet_Ioo (a:=(0:ℝ)) (b:=1))] with u U
  rw[Real.norm_eq_abs,abs_of_nonneg (show 0≤qNormSlope u from mul_nonneg U.1.le (sq_nonneg _))];exact (qNorm_bounds U.1).2
lemma qLapse_cont (γ:ℝ):ContinuousOn (qLapse2 γ) (Icc 0 1):=by
  have I:ContinuousOn (fun u=>∫s in (0:ℝ)..u,qNormSlope s) (Icc 0 1):=by simpa only[uIcc_of_le zero_le_one] using (intervalIntegral.continuousOn_primitive_interval' qNorm_integrable (left_mem_uIcc (a:=(0:ℝ)) (b:=1)))
  exact (continuousOn_const (c:=2*γ)).mul I
lemma qLapse_jet (γ:ℝ){u:ℝ}(U:u∈Ioc (0:ℝ) 1):HasDerivAt (qLapse2 γ) (2*γ*qNormSlope u) u:=by
  apply HasDerivAt.const_mul
  apply intervalIntegral.integral_hasDerivAt_right _ _ (qNorm_cont U.1)
  · apply qNorm_integrable.mono_set;rw[uIcc_of_le U.1.le,uIcc_of_le zero_le_one];exact Icc_subset_Icc_right U.2
  · exact ⟨Ioi 0,Ioi_mem_nhds U.1,(show ContinuousOn qNormSlope (Ioi 0) from fun _ V=>(qNorm_cont V).continuousWithinAt).aestronglyMeasurable measurableSet_Ioi⟩
lemma qMass_jet (γ:ℝ){u:ℝ}(U:u∈Ioo (0:ℝ) 1):HasDerivAt (qMass2 γ) (-(γ*qMassLoad u)) u:=by
  apply (((qPdiv_static U).const_mul (-γ)).fun_mul (qStatic_diff U.1).hasDerivAt).congr_deriv;unfold qMassLoad;ring
lemma qMass_horizon (γ:ℝ):qMass2 γ 1=0:=by simp[qMass2,qP]
lemma qLapse_boundary (γ:ℝ):qLapse2 γ 0=0:=by simp[qLapse2]
lemma qMass_negative {γ u:ℝ}(G:0<γ)(U:u∈Ioo (0:ℝ) 1):qMass2 γ u<0:=by
  unfold qMass2 qP;exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (neg_neg_of_pos G) (mul_pos (mul_pos (sub_pos.mpr U.2) (Real.rpow_pos_of_pos U.1 _)) (qStatic_dpos U.1))) (qStatic_pos U.1)
lemma qRedshift_bounds:qStatic 1^2/4≤(∫u in (0:ℝ)..1,qNormSlope u) ∧ (∫u in (0:ℝ)..1,qNormSlope u)≤3*qStatic 1^2/8:=by
  have I:=intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one ((qStatic_cont.pow 2).div_const 2) (fun u U=>qHalf_deriv U.1) qHalf_integrable
  change (∫u in (0:ℝ)..1,qStatic u*deriv qStatic u)=qStatic 1^2/2-qStatic 0^2/2 at I
  rw[qStatic_zero] at I;norm_num at I
  have M(c:ℝ): (∫u in (0:ℝ)..1,c*(qStatic u*deriv qStatic u))=c*(qStatic 1^2/2):=by rw[intervalIntegral.integral_const_mul,I]
  have L:=intervalIntegral.integral_mono_on_of_le_Ioo zero_le_one (qHalf_integrable.const_mul (1/2:ℝ)) qNorm_integrable (fun u U=>(qNorm_bounds U.1).1)
  have B:=intervalIntegral.integral_mono_on_of_le_Ioo zero_le_one qNorm_integrable (qHalf_integrable.const_mul (3/4:ℝ)) (fun u U=>(qNorm_bounds U.1).2)
  rw[M] at L B;constructor <;> linarith
#print axioms qMass_jet
#print axioms qRedshift_bounds
end
end AdS4CFT3.Scalar.Thermal
