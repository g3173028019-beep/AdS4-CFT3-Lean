import AdS4CFT3.ThermalQuotientGreenWeight
import Mathlib.Analysis.Calculus.LHopital
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Inhomogeneous static radial Green construction at logarithmic BF.
For any continuous radial load it simultaneously enforces regular horizon
flux and vanishing additional logarithmic source. Its *finite* boundary
response is the full load integral; no boundary Wronskian is postulated. -/
namespace AdS4CFT3.Scalar.Thermal
open Real Complex Set Filter MeasureTheory
open scoped Topology Interval
noncomputable section

def qGreenSlope (d:ℝ→ℝ)(u:ℝ):ℝ:=qTailAvg d u/(2*u*qRed u^2)
def qGreen (d:ℝ→ℝ)(u:ℝ):ℝ:=∫s in (0:ℝ)..u,qGreenSlope d s
def qNormalizedSlope (d:ℝ→ℝ)(u:ℝ):ℝ:=qTailAvg d u*qRel u^2
lemma qSlope_ratio (d:ℝ→ℝ){u:ℝ}(U:u∈Ioo (0:ℝ) 1):
    qGreenSlope d u=qRefD u*qNormalizedSlope d u:=by
  unfold qGreenSlope qRefD qNormalizedSlope qRel;rw[if_neg U.1.ne'];field_simp[U.1.ne',(qLarge_pos U).ne',(qRed_positive U.1).ne'] <;> ring
lemma qSlope_cont {d:ℝ→ℝ}(D:ContinuousOn d (Icc 0 1)){u:ℝ}(U:0<u):ContinuousAt (qGreenSlope d) u:=
  (qTailAvg_cont D).continuousAt.div ((continuousAt_const.mul continuousAt_id).mul ((qRed_cont U).pow 2)) (by positivity [qRed_positive U])
lemma qNormSlope_cont {d:ℝ→ℝ}(D:ContinuousOn d (Icc 0 1))(c:ℝ):ContinuousOn (qNormalizedSlope d) (Icc 0 c):=(qTailAvg_cont D).continuousOn.mul (qRel_cont.pow 2)
lemma qGreen_integrable {d:ℝ→ℝ}(D:ContinuousOn d (Icc 0 1)):IntervalIntegrable (qGreenSlope d) volume 0 1:=by
  let c:ℝ:=1/2
  have C:0<c:=by norm_num [c]
  have B:c<1:=by norm_num [c]
  have I:IntervalIntegrable qRefD volume 0 c:=(intervalIntegrable_iff_integrableOn_Ioc_of_le C.le).mpr (qRefD_int B)
  have J:=I.mul_continuousOn (show ContinuousOn (qNormalizedSlope d) [[0,c]] by rw[uIcc_of_le C.le];exact qNormSlope_cont D c)
  have A:IntervalIntegrable (qGreenSlope d) volume 0 c:=J.congr_uIoo (by intro u U;rw[uIoo_of_lt C] at U;exact (qSlope_ratio d ⟨U.1,U.2.trans B⟩).symm)
  apply A.trans;apply ContinuousOn.intervalIntegrable;rw[uIcc_of_le B.le];intro u U;exact (qSlope_cont D (C.trans_le U.1)).continuousWithinAt
lemma qGreen_cont {d:ℝ→ℝ}(D:ContinuousOn d (Icc 0 1)):ContinuousOn (qGreen d) (Icc 0 1):=by
  unfold qGreen;simpa only[uIcc_of_le zero_le_one] using (intervalIntegral.continuousOn_primitive_interval' (qGreen_integrable D) (left_mem_uIcc (a:=(0:ℝ)) (b:=1)))
lemma qGreen_zero {d:ℝ→ℝ}(D:ContinuousOn d (Icc 0 1)):Tendsto (qGreen d) (𝓝[>]0) (𝓝 0):=by
  have T:ContinuousWithinAt (qGreen d) (Icc 0 1) 0:=qGreen_cont D 0 ⟨le_refl _,zero_le_one⟩
  rw[ContinuousWithinAt,nhdsWithin_Icc_eq_nhdsGE zero_lt_one,show qGreen d 0=0 by simp[qGreen] ] at T
  exact T.mono_left (nhdsWithin_mono _ Ioi_subset_Ici_self)
lemma qGreen_jet {d:ℝ→ℝ}(D:ContinuousOn d (Icc 0 1)){u:ℝ}(U:u∈Ioc (0:ℝ) 1):
    HasDerivAt (qGreen d) (qGreenSlope d u) u:=by
  apply intervalIntegral.integral_hasDerivAt_right _ _ (qSlope_cont D U.1)
  · apply (intervalIntegrable_iff_integrableOn_Ioc_of_le U.1.le).mpr
    exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp (qGreen_integrable D)).mono_set (Ioc_subset_Ioc_right U.2)
  · have C:ContinuousOn (qGreenSlope d) (Ioi 0):=fun v V=>(qSlope_cont D V).continuousWithinAt
    exact ⟨Ioi 0,Ioi_mem_nhds U.1,C.aestronglyMeasurable measurableSet_Ioi⟩
lemma qGreen_over_ref {d:ℝ→ℝ}(D:ContinuousOn d (Icc 0 1)):
    Tendsto (fun u=>qGreen d u/qRef u) (𝓝[>]0) (𝓝 (∫v in Ioo (0:ℝ) 1,d v)):=by
  have V:Tendsto (qNormalizedSlope d) (𝓝[>]0) (𝓝 (∫v in Ioo (0:ℝ) 1,d v)):=by
    have C:ContinuousWithinAt (qNormalizedSlope d) (Icc 0 1) 0:=qNormSlope_cont D 1 0 ⟨le_refl _,zero_le_one⟩
    rw[ContinuousWithinAt,nhdsWithin_Icc_eq_nhdsGE zero_lt_one,show qNormalizedSlope d 0=(∫v in Ioo (0:ℝ) 1,d v) by simp [qNormalizedSlope,qRel,qTailAvg_zero] ] at C
    exact C.mono_left (nhdsWithin_mono _ Ioi_subset_Ici_self)
  apply HasDerivAt.lhopital_zero_nhdsGT (f':=qGreenSlope d) (g':=qRefD) _ _ _ (qGreen_zero D) qRef_zero _
  · filter_upwards[Ioo_mem_nhdsGT zero_lt_one] with u U;exact qGreen_jet D ⟨U.1,U.2.le⟩
  · filter_upwards[Ioo_mem_nhdsGT zero_lt_one] with u U;exact qRef_jet U
  · filter_upwards[Ioo_mem_nhdsGT zero_lt_one] with u U;unfold qRefD;positivity [qLarge_pos U,U.1]
  · apply V.congr';filter_upwards[Ioo_mem_nhdsGT zero_lt_one] with u U;rw[qSlope_ratio d U];field_simp[show qRefD u≠0 by unfold qRefD;positivity [qLarge_pos U,U.1] ]
theorem qGreen_response {d:ℝ→ℝ}(D:ContinuousOn d (Icc 0 1)):
    Tendsto (fun u=>qRed u*qGreen d u) (𝓝[>]0) (𝓝 (∫v in Ioo (0:ℝ) 1,d v)):=by
  have R:=qRel_one.inv₀ (by norm_num:(1:ℝ)≠0)
  have P:Tendsto (fun u=> (qLarge u/qRed u)⁻¹*(qGreen d u/qRef u)) (𝓝[>]0) (𝓝 (∫v in Ioo (0:ℝ) 1,d v)):=by simpa [Pi.mul_def,Pi.inv_def] using R.mul (qGreen_over_ref D)
  apply P.congr';filter_upwards[Ioo_mem_nhdsGT zero_lt_one] with u U;unfold qRef;field_simp[(qLarge_pos U).ne',(qRed_positive U.1).ne']
#print axioms qGreen_response
end
end AdS4CFT3.Scalar.Thermal
