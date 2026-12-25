import AdS4CFT3.ThermalQuotientCanonicalRadius
import AdS4CFT3.ThermalQuotientRenormalizedSeed

/-! Integrable-weight compact-parameter continuity for cutoff-free energy
integrals; fixed BF weights may be unbounded at the endpoint. -/
namespace AdS4CFT3.Scalar.Thermal
open Real Filter Set MeasureTheory
open scoped Topology Interval
noncomputable section

lemma qContParamEnergy {w:ℝ→ℝ}(I:IntervalIntegrable w volume 0 1){F:(ℝ×ℝ)→ℝ→ℝ}
    (H:Continuous (fun y:(ℝ×ℝ)×ℝ=>F y.1 (qClamp y.2))):Continuous (fun p:ℝ×ℝ=>∫x in (0:ℝ)..1,w x*F p x):=by
  let d:=Ioo (0:ℝ) 1
  have J:IntegrableOn w d:=(intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp I
  have E(p:ℝ×ℝ):(∫x in (0:ℝ)..1,w x*F p x)=∫x in d,w x*F p (qClamp x):=by
    rw[intervalIntegral.integral_of_le zero_le_one,integral_Ioc_eq_integral_Ioo]
    apply setIntegral_congr_fun measurableSet_Ioo;intro x X;change w x*F p x=w x*F p (qClamp x);rw[qClamp_eq (Ioo_subset_Icc_self X)]
  simp_rw[E];apply continuous_iff_continuousAt.mpr;intro p
  obtain ⟨M,B⟩:=((isCompact_closedBall p 1).prod (isCompact_Icc (a:=(0:ℝ)) (b:=1))).exists_bound_of_continuousOn H.continuousOn
  apply tendsto_integral_filter_of_dominated_convergence (fun u=>‖w u‖*|M|)
  · apply Filter.Eventually.of_forall;intro a
    have C:Continuous (fun x:ℝ=>F a (qClamp x)):=H.comp (continuous_const.prodMk continuous_id)
    exact J.aestronglyMeasurable.mul C.aestronglyMeasurable
  · filter_upwards[Metric.closedBall_mem_nhds p (show (0:ℝ)<1 by norm_num)] with a A
    filter_upwards[ae_restrict_mem (μ:=volume) measurableSet_Ioo] with u U
    rw[norm_mul];exact mul_le_mul_of_nonneg_left ((B (a,u) ⟨A,Ioo_subset_Icc_self U⟩).trans (le_abs_self _)) (norm_nonneg _)
  · exact J.norm.mul_const _
  · apply Filter.Eventually.of_forall;intro u
    have C:Continuous (fun a:ℝ×ℝ=>F a (qClamp u)):=H.comp (continuous_id.prodMk continuous_const)
    exact (continuousAt_const.mul C.continuousAt).tendsto

def qEnergyH (g γ u:ℝ):ℝ:= -qGreen (qEffectiveLoad g γ) u+qTemperatureCoeff γ/2*qWG qShapeMult qUnit u
def qEnergyP (g γ:ℝ):ℝ→ℝ:=qCanScaledD g γ 1
def qEnergyA (g γ u:ℝ):ℝ:=qDerivativeRatio (qCanRatio g γ 1) (qEnergyP g γ) u-1
lemma qEnergyH_cont (g γ:ℝ):ContinuousOn (qEnergyH g γ) (Icc 0 1):=(qGreen_cont (qEffective_cont g γ)).neg.add (continuousOn_const.mul (qWG_cont qShapeMult_cont.continuousOn (show ContinuousOn qUnit (Icc 0 1) from continuousOn_const)))
lemma qEnergyP_cont (g γ:ℝ):ContinuousOn (qEnergyP g γ) (Icc 0 1):=(qCanRatio_regular g γ 1).pcont
lemma qEnergyA_cont (g γ:ℝ):ContinuousOn (qEnergyA g γ) (Icc 0 1):=(qDerivativeRatio_cont (qCanRatio_regular g γ 1)).sub continuousOn_const
lemma qRatio_scale (g γ a u:ℝ):qCanRatio g γ a u=a*(1+a^2*qEnergyH g γ u) ∧ qCanScaledD g γ a u=a^3*qEnergyP g γ u ∧
    qDerivativeRatio (qCanRatio g γ a) (qCanScaledD g γ a) u=a*(1+a^2*qEnergyA g γ u):=by
  simp only[qCanRatio,qCanScaledD,qEnergyH,qEnergyP,qEnergyA,qDerivativeRatio];constructor;ring;constructor <;> ring
lemma qCanL_joint (g γ:ℝ):Continuous (fun y:(ℝ×ℝ)×ℝ=>qCanL g γ y.1.1 (qClamp y.2)):=by
  let x:=fun p:(ℝ×ℝ)×ℝ=>qClamp p.2;have X:Continuous x:=(show Continuous qClamp by unfold qClamp;fun_prop).comp continuous_snd
  have M(p:(ℝ×ℝ)×ℝ):x p∈Icc (0:ℝ) 1:=qClamp_mem _
  have V:=qCanonicalThird_seed g γ;have PF:=qMix_seed 1 1 qSeed_static V (fun _ Z=>qStatic_diff Z.1) (fun _ Z=>qCanonicalThird_jet g γ Z)
  have A:=(qLapse_cont γ).comp_continuous X M;have B:=(qSolvedLapse_cont PF γ).comp_continuous X M;have C:=(qSolvedLapse_cont V γ).comp_continuous X M
  have S:Continuous (fun p:(ℝ×ℝ)×ℝ=>p.1.1):=continuous_fst.comp continuous_fst
  exact (((continuous_const.sub S).mul A).add (S.mul B)).add (((S.pow 2).sub S).mul C)
#print axioms qContParamEnergy
end
end AdS4CFT3.Scalar.Thermal
