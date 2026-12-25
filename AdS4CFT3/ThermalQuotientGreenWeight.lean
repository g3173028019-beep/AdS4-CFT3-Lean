import AdS4CFT3.ThermalQuotientQuartic
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! Endpoint analysis for the static inhomogeneous radial Green operator.
The UV model is the genuine BF branch L(u)=−log(u)/2; the horizon tail
average is a divided difference with its *derived* removable value. -/
namespace AdS4CFT3.Scalar.Thermal
open Real Complex Filter Set MeasureTheory
open scoped Topology
noncomputable section

def qLarge (u:ℝ):ℝ:= -Real.log u/2
def qRef (u:ℝ):ℝ:=(qLarge u)⁻¹
def qRefD (u:ℝ):ℝ:=1/(2*u*qLarge u^2)
def qRel (u:ℝ):ℝ:=if u=0 then 1 else qLarge u/qRed u
lemma qLarge_pos {u:ℝ}(U:u∈Ioo (0:ℝ) 1):0<qLarge u:=by unfold qLarge;linarith [Real.log_neg U.1 U.2]
lemma qLarge_top:Tendsto qLarge (𝓝[>]0) atTop:=(tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero).atTop_div_const (by norm_num:0<(2:ℝ))
lemma qRef_zero:Tendsto qRef (𝓝[>]0) (𝓝 0):=tendsto_inv_atTop_zero.comp qLarge_top
lemma qRel_one:Tendsto (fun u=>qLarge u/qRed u) (𝓝[>]0) (𝓝 1):=by
  have J:Tendsto (fun u:ℝ=>qRed u-qLarge u) (𝓝[>]0) (𝓝 (3*Real.log 2)):=by simpa [qLarge,neg_div,sub_neg_eq_add] using qRed_trace
  have H:Tendsto (fun u:ℝ=>1+(qRed u-qLarge u)*qRef u) (𝓝[>]0) (𝓝 1):=by simpa using (J.mul qRef_zero).const_add 1
  have Q:=H.inv₀ (by norm_num:(1:ℝ)≠0)
  apply (show Tendsto (fun u:ℝ=>(1+(qRed u-qLarge u)*qRef u)⁻¹) (𝓝[>]0) (𝓝 1) by simpa [Pi.inv_def] using Q).congr'
  filter_upwards[Ioo_mem_nhdsGT zero_lt_one] with u U;unfold qRef;field_simp[(qLarge_pos U).ne',(qRed_positive U.1).ne'];ring
lemma qRef_jet {u:ℝ}(U:u∈Ioo (0:ℝ) 1):HasDerivAt qRef (qRefD u) u:=by
  have D:HasDerivAt qLarge (-(u⁻¹)/2) u:=((Real.hasDerivAt_log U.1.ne').neg.div_const _)
  apply (D.inv (qLarge_pos U).ne').congr_deriv;unfold qRefD;field_simp[U.1.ne',(qLarge_pos U).ne'] <;> ring
lemma qRef_cont {c:ℝ}(C:c<1):ContinuousOn qRef (Icc 0 c):=by
  intro u U;rcases U.1.eq_or_lt with E|V
  · subst u;have Z:ContinuousWithinAt qRef (Ioi 0) 0:=by simpa [ContinuousWithinAt,qRef,qLarge] using qRef_zero
    exact (continuousWithinAt_Ioi_iff_Ici.mp Z).mono Icc_subset_Ici_self
  · exact (qRef_jet ⟨V,U.2.trans_lt C⟩).continuousAt.continuousWithinAt
lemma qRefD_int {c:ℝ}(C:c<1):IntegrableOn qRefD (Ioc 0 c):=
  intervalIntegral.integrableOn_deriv_of_nonneg (qRef_cont C) (fun x X=>qRef_jet ⟨X.1,X.2.trans C⟩) (fun x X=>by unfold qRefD;positivity [X.1])
lemma qRel_cont {c:ℝ}:ContinuousOn qRel (Icc 0 c):=by
  intro u U;rcases U.1.eq_or_lt with E|V
  · subst u;have Z:ContinuousWithinAt qRel (Ioi 0) 0:=by
      rw[ContinuousWithinAt,show qRel 0=1 by simp[qRel]]
      apply qRel_one.congr';filter_upwards[self_mem_nhdsWithin] with x X;simp [qRel,(show 0<x from X).ne']
    exact (continuousWithinAt_Ioi_iff_Ici.mp Z).mono Icc_subset_Ici_self
  · have EQ:qRel=ᶠ[𝓝 u] fun x=>qLarge x/qRed x:=by filter_upwards[Ioi_mem_nhds V] with x X;simp[qRel,(show 0<x from X).ne']
    have LL:ContinuousAt qLarge u:=(Real.continuousAt_log V.ne').neg.div_const _
    exact ((LL.div (qRed_cont V) (qRed_positive V).ne').congr_of_eventuallyEq EQ).continuousWithinAt
def qClamp (u:ℝ):ℝ:=min 1 (max 0 u)
lemma qClamp_mem (u:ℝ):qClamp u∈Icc (0:ℝ) 1:=⟨le_min zero_le_one (le_max_left _ _),min_le_left _ _⟩
lemma qClamp_eq {u:ℝ}(U:u∈Icc (0:ℝ) 1):qClamp u=u:=by simp [qClamp,min_eq_right U.2,max_eq_right U.1]
def qLoad (d:ℝ→ℝ)(u:ℝ):ℝ:=d (qClamp u)
lemma qLoad_cont {d:ℝ→ℝ}(D:ContinuousOn d (Icc 0 1)):Continuous (qLoad d):=D.comp_continuous (by unfold qClamp;fun_prop) qClamp_mem
def qTail (d:ℝ→ℝ)(u:ℝ):ℝ:=∫x in u..1,qLoad d x
lemma qTail_d {d:ℝ→ℝ}(D:ContinuousOn d (Icc 0 1))(u:ℝ):HasDerivAt (qTail d) (-qLoad d u) u:=
  intervalIntegral.integral_hasDerivAt_left ((qLoad_cont D).intervalIntegrable _ _) (qLoad_cont D).aestronglyMeasurable.stronglyMeasurableAtFilter (qLoad_cont D).continuousAt
def qTailAvg (d:ℝ→ℝ)(u:ℝ):ℝ:= -(dslope (qTail d) 1 u)
lemma qTailAvg_cont {d:ℝ→ℝ}(D:ContinuousOn d (Icc 0 1)):Continuous (qTailAvg d):=by
  apply Continuous.neg;rw[continuous_iff_continuousAt];intro u
  by_cases U:u=1
  · subst u;exact continuousAt_dslope_same.mpr (qTail_d D 1).differentiableAt
  · exact (continuousAt_dslope_of_ne U).mpr (qTail_d D u).continuousAt
lemma qTailAvg_one {d:ℝ→ℝ}(D:ContinuousOn d (Icc 0 1)):qTailAvg d 1=d 1:=by rw[qTailAvg,dslope_same,(qTail_d D 1).deriv,neg_neg,qLoad,qClamp_eq (by constructor <;> norm_num)]
lemma qTailAvg_eq (d:ℝ→ℝ)(u:ℝ):(1-u)*qTailAvg d u=qTail d u:=by
  have E:=sub_smul_dslope (qTail d) 1 u;rw[smul_eq_mul,show qTail d 1=0 by simp[qTail],sub_zero] at E;unfold qTailAvg;linear_combination E
lemma qTailAvg_zero (d:ℝ→ℝ):qTailAvg d 0=∫x in Ioo (0:ℝ) 1,d x:=by
  have Q:=qTailAvg_eq d 0;rw[sub_zero,one_mul,qTail,intervalIntegral.integral_of_le zero_le_one,integral_Ioc_eq_integral_Ioo] at Q
  rw[Q];apply setIntegral_congr_fun measurableSet_Ioo;intro x X;rw[qLoad,qClamp_eq ⟨X.1.le,X.2.le⟩]
#print axioms qRefD_int
#print axioms qTailAvg_zero
end
end AdS4CFT3.Scalar.Thermal
