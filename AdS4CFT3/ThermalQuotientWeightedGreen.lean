import AdS4CFT3.ThermalQuotientGreenNorm

/-! Continuous Jacobian and metric multipliers of the BF Green kernel:
one integrable majorant controls the full interval, and the observable
is computed at the logarithmic UV endpoint. -/
namespace AdS4CFT3.Scalar.Thermal
open Real Filter Set MeasureTheory
open scoped Topology Interval
noncomputable section

def qWS (e d:ℝ→ℝ)(u:ℝ):ℝ:=qLoad e u*qGreenSlope d u
def qWG (e d:ℝ→ℝ)(u:ℝ):ℝ:=∫x in (0:ℝ)..u,qWS e d x
lemma qWS_int {e d:ℝ→ℝ}(E:ContinuousOn e (Icc 0 1))(D:ContinuousOn d (Icc 0 1)):
    IntervalIntegrable (qWS e d) volume 0 1:=(qGreen_integrable D).continuousOn_mul (qLoad_cont E).continuousOn
lemma qWG_cont {e d:ℝ→ℝ}(E:ContinuousOn e (Icc 0 1))(D:ContinuousOn d (Icc 0 1)):
    ContinuousOn (qWG e d) (Icc 0 1):=by
  unfold qWG;simpa only[uIcc_of_le zero_le_one] using (intervalIntegral.continuousOn_primitive_interval' (qWS_int E D) (left_mem_uIcc (a:=(0:ℝ)) (b:=1)))
lemma qWG_jet {e d:ℝ→ℝ}(E:ContinuousOn e (Icc 0 1))(D:ContinuousOn d (Icc 0 1)){u:ℝ}(U:u∈Ioc (0:ℝ) 1):
    HasDerivAt (qWG e d) (qWS e d u) u:=by
  have C:ContinuousOn (qWS e d) (Ioi 0):=fun x X=>((qLoad_cont E).continuousAt.mul (qSlope_cont D X)).continuousWithinAt
  apply intervalIntegral.integral_hasDerivAt_right _ _ (C.continuousAt (Ioi_mem_nhds U.1))
  · apply (qWS_int E D).mono_set;rw[uIcc_of_le U.1.le,uIcc_of_le zero_le_one];exact Icc_subset_Icc_right U.2
  · exact ⟨Ioi 0,Ioi_mem_nhds U.1,C.aestronglyMeasurable measurableSet_Ioi⟩
lemma qWG_zero {e d:ℝ→ℝ}(E:ContinuousOn e (Icc 0 1))(D:ContinuousOn d (Icc 0 1)):
    Tendsto (qWG e d) (𝓝[>]0) (𝓝 0):=by
  have C:=qWG_cont E D 0 (left_mem_Icc.mpr zero_le_one)
  rw[ContinuousWithinAt,nhdsWithin_Icc_eq_nhdsGE zero_lt_one,show qWG e d 0=0 by simp[qWG] ] at C
  exact C.mono_left (nhdsWithin_mono _ Ioi_subset_Ici_self)
theorem qWG_response {e d:ℝ→ℝ}(E:ContinuousOn e (Icc 0 1))(D:ContinuousOn d (Icc 0 1)):
    Tendsto (fun u=>qRed u*qWG e d u) (𝓝[>]0) (𝓝 (e 0*(∫x in Ioo (0:ℝ) 1,d x))):=by
  let I:=∫x in Ioo (0:ℝ) 1,d x
  have C:=qNormSlope_cont D 1 0 (left_mem_Icc.mpr zero_le_one)
  rw[ContinuousWithinAt,nhdsWithin_Icc_eq_nhdsGE zero_lt_one,show qNormalizedSlope d 0=I by simp[qNormalizedSlope,qRel,qTailAvg_zero,I] ] at C
  have L:Tendsto (qLoad e) (𝓝[>]0) (𝓝 (e 0)):=by
    rw[←show qLoad e 0=e 0 by simp[qLoad,qClamp] ];exact (qLoad_cont E).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have V:=L.mul (C.mono_left (nhdsWithin_mono _ Ioi_subset_Ici_self))
  have A:Tendsto (fun u=>qWG e d u/qRef u) (𝓝[>]0) (𝓝 (e 0*I)):=by
    apply HasDerivAt.lhopital_zero_nhdsGT (f':=qWS e d) (g':=qRefD) _ _ _ (qWG_zero E D) qRef_zero _
    · filter_upwards[Ioo_mem_nhdsGT zero_lt_one] with x X;exact qWG_jet E D ⟨X.1,X.2.le⟩
    · filter_upwards[Ioo_mem_nhdsGT zero_lt_one] with x X;exact qRef_jet X
    · filter_upwards[Ioo_mem_nhdsGT zero_lt_one] with x X;unfold qRefD;positivity[X.1,qLarge_pos X]
    · apply V.congr';filter_upwards[Ioo_mem_nhdsGT zero_lt_one] with x X;unfold qWS;rw[qSlope_ratio d X];field_simp[show qRefD x≠0 by unfold qRefD;positivity[X.1,qLarge_pos X] ]
  have H:Tendsto (fun u=>(qLarge u/qRed u)⁻¹*(qWG e d u/qRef u)) (𝓝[>]0) (𝓝 (e 0*I)):=by simpa using (qRel_one.inv₀ one_ne_zero).mul A
  apply H.congr';filter_upwards[Ioo_mem_nhdsGT zero_lt_one] with x X;unfold qRef;field_simp[(qLarge_pos X).ne',(qRed_positive X.1).ne']

lemma qGS_linear {d f:ℝ→ℝ}(D:ContinuousOn d (Icc 0 1))(F:ContinuousOn f (Icc 0 1))(a b x:ℝ):
    qGreenSlope (fun u=>a*d u+b*f u) x=a*qGreenSlope d x+b*qGreenSlope f x:=by unfold qGreenSlope;rw[qTailAvg_linear D F];ring
lemma qWG_linear {e d f:ℝ→ℝ}(E:ContinuousOn e (Icc 0 1))(D:ContinuousOn d (Icc 0 1))(F:ContinuousOn f (Icc 0 1))(a b:ℝ){u:ℝ}(U:u∈Icc (0:ℝ) 1):
    qWG e (fun x=>a*d x+b*f x) u=a*qWG e d u+b*qWG e f u:=by
  have M:uIcc (0:ℝ) u⊆uIcc 0 1:=by rw[uIcc_of_le U.1,uIcc_of_le zero_le_one];exact Icc_subset_Icc_right U.2
  have Z(x:ℝ):qWS e (fun u=>a*d u+b*f u) x=a*qWS e d x+b*qWS e f x:=by unfold qWS;rw[qGS_linear D F];ring
  unfold qWG;simp_rw[Z];rw[intervalIntegral.integral_add (((qWS_int E D).mono_set M).const_mul a) (((qWS_int E F).mono_set M).const_mul b),intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul]
lemma qGS_dom {d b:ℝ→ℝ}(D:ContinuousOn d (Icc 0 1))(B:ContinuousOn b (Icc 0 1)){c:ℝ}(H:∀u∈Icc (0:ℝ) 1,|d u|≤c*b u){u:ℝ}(U:u∈Icc (0:ℝ) 1):
    |qGreenSlope d u|≤c*qGreenSlope b u:=by
  have G(a:ℝ)(A:∀x∈Icc (0:ℝ) 1,0≤a*d x+c*b x):0≤a*qGreenSlope d u+c*qGreenSlope b u:=by
    rw[←qGS_linear D B];exact qSlope_nonneg ((continuousOn_const.mul D).add (continuousOn_const.mul B)) A U
  exact abs_le.mpr ⟨by linarith [G 1 (fun x X=>by linarith[(abs_le.mp (H x X)).1])],by linarith[G (-1) (fun x X=>by linarith[(abs_le.mp (H x X)).2])]⟩
theorem qWG_bound {e d b:ℝ→ℝ}(D:ContinuousOn d (Icc 0 1))(B:ContinuousOn b (Icc 0 1))(P:∀u∈Icc (0:ℝ) 1,0≤b u){c k:ℝ}(C:0≤c)(K:0≤k)
    (A:∀x∈Icc (0:ℝ) 1,|e x|≤k)(H:∀x∈Icc (0:ℝ) 1,|d x|≤c*b x){u:ℝ}(U:u∈Icc (0:ℝ) 1):
    |qWG e d u|≤(k*c)*qGreen b 1:=by
  have J:=qGreen_int_sub B (left_mem_Icc.mpr zero_le_one) U
  have G:|qWG e d u|≤∫x in (0:ℝ)..u,(k*c)*qGreenSlope b x:=by
    unfold qWG;rw[←Real.norm_eq_abs];apply intervalIntegral.norm_integral_le_of_norm_le U.1 _ (J.const_mul _)
    filter_upwards with x X
    have V:x∈Icc (0:ℝ) 1:=⟨X.1.le,X.2.trans U.2⟩
    change |qLoad e x*qGreenSlope d x|≤_;rw[abs_mul,qLoad,qClamp_eq V]
    calc _≤k*(c*qGreenSlope b x):=mul_le_mul (A x V) (qGS_dom D B H V) (abs_nonneg _) K
         _=_:=by ring
  rw[intervalIntegral.integral_const_mul] at G
  exact G.trans (mul_le_mul_of_nonneg_left (qGreen_maximum B P U) (mul_nonneg K C))
#print axioms qWG_response
#print axioms qWG_bound
end
end AdS4CFT3.Scalar.Thermal
