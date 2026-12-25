import AdS4CFT3.ThermalQuotientConstraintSolver

/-! The full source-matched cubic scalar is admissible for the exact
Einstein constraints despite its logarithmic UV branch. No cutoff is
silently introduced in the lapse normalization. -/
namespace AdS4CFT3.Scalar.Thermal
open Real Filter Set MeasureTheory
open scoped Topology Interval
noncomputable section

def qRedInv (u:ℝ):ℝ:=if u=0 then 0 else (qRed u)⁻¹
lemma qRedInv_cont:ContinuousOn qRedInv (Icc 0 1):=by
  intro u U;rcases U.1.eq_or_lt with E|P
  · subst u;have Z:ContinuousWithinAt qRedInv (Ioi (0:ℝ)) 0:=by
      rw[ContinuousWithinAt,show qRedInv 0=0 by simp[qRedInv] ]
      apply (by simpa using qRel_one.mul qRef_zero : Tendsto (fun x=>qLarge x/qRed x*qRef x) (𝓝[>]0) (𝓝 0)).congr'
      filter_upwards[self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds zero_lt_one)] with x X B
      have P:0<x:=X;rw[qRedInv,if_neg P.ne'];unfold qRef;field_simp[(qLarge_pos ⟨P,B⟩).ne',(qRed_positive P).ne']
    exact (continuousWithinAt_Ioi_iff_Ici.mp Z).mono Icc_subset_Ici_self
  · apply ContinuousAt.continuousWithinAt;apply ((qRed_cont P).inv₀ (qRed_positive P).ne').congr_of_eventuallyEq;filter_upwards[Ioi_mem_nhds P] with x X using (if_neg (show 0<x from X).ne')
def qGreenNormSquare (f:ℝ→ℝ)(u:ℝ):ℝ:=Real.sqrt u*(qTailAvg f u*qRedInv u/2)^2
lemma qGreenNormSquare_cont {f:ℝ→ℝ}(C:ContinuousOn f (Icc 0 1)):ContinuousOn (qGreenNormSquare f) (Icc 0 1):=
  Real.continuous_sqrt.continuousOn.mul ((((qTailAvg_cont C).continuousOn.mul qRedInv_cont).div_const 2).pow 2)
lemma qGreenNormSquare_value (f:ℝ→ℝ){u:ℝ}(U:0<u):qGreenNormSquare f u=u*(qStatic u*qGreenSlope f u)^2:=by
  have S:=(qRadialFactors U).2.2
  rw[qGreenNormSquare,qRedInv,if_neg U.ne',qGreenSlope,mul_pow,S];field_simp[U.ne',(qRed_positive U).ne'] <;> ring
lemma qCorrection_seed {f:ℝ→ℝ}(C:ContinuousOn f (Icc 0 1)):QGravitySeed (qCorrection f):=by
  have V:ContinuousOn (qCorrection f) (Icc 0 1):=qStatic_cont.neg.mul (qGreen_cont C)
  have O:ContinuousOn (deriv (qCorrection f)) (Ioc 0 1):=by
    have D:ContinuousOn (fun u=> -(deriv qStatic u)*qGreen f u-qStatic u*qGreenSlope f u) (Ioc 0 1):=
      (qSeed_static.regular.neg.mul ((qGreen_cont C).mono Ioc_subset_Icc_self)).sub ((qStatic_cont.mono Ioc_subset_Icc_self).mul (fun _ U=>(qSlope_cont C U.1).continuousWithinAt))
    exact D.congr (fun _ U=>(qCorrection_jet C U).deriv)
  refine ⟨V,O,?_⟩
  have J:IntervalIntegrable (fun u=>qNormSlope u*(qGreen f u)^2) volume 0 1:=qNorm_integrable.mul_continuousOn (by rw[uIcc_of_le zero_le_one];exact (qGreen_cont C).pow 2)
  have K:IntervalIntegrable (qGreenNormSquare f) volume 0 1:=(qGreenNormSquare_cont C).intervalIntegrable_of_Icc zero_le_one
  have B:IntervalIntegrable (fun u=>2*(qNormSlope u*(qGreen f u)^2+qGreenNormSquare f u)) volume 0 1:=(J.add K).const_mul 2
  rw[intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one] at B ⊢
  have M:ContinuousOn (qSeedNorm (qCorrection f)) (Ioo 0 1):=continuousOn_id.mul ((O.mono Ioo_subset_Ioc_self).pow 2)
  apply B.mono' (M.aestronglyMeasurable measurableSet_Ioo)
  filter_upwards[ae_restrict_mem (μ:=volume) (measurableSet_Ioo (a:=(0:ℝ)) (b:=1))] with u U
  rw[Real.norm_eq_abs,qSeedNorm,abs_of_nonneg (mul_nonneg U.1.le (sq_nonneg _)),(qCorrection_jet C ⟨U.1,U.2.le⟩).deriv,qGreenNormSquare_value f U.1,qNormSlope]
  nlinarith [mul_nonneg U.1.le (sq_nonneg (deriv qStatic u*qGreen f u-qStatic u*qGreenSlope f u))]
lemma qTaylor_seed (g γ a:ℝ):QGravitySeed (qTaylorScalar g γ a):=by
  have V:QGravitySeed (qThird g γ):=qCorrection_seed (qEffective_cont g γ)
  have C:ContinuousOn (qTaylorScalar g γ a) (Icc 0 1):=(continuousOn_const.mul qStatic_cont).add (continuousOn_const.mul V.trace)
  have O:ContinuousOn (deriv (qTaylorScalar g γ a)) (Ioc 0 1):=by
    have S:ContinuousOn (fun u=>a*deriv qStatic u+a^3*deriv (qThird g γ) u) (Ioc 0 1):=(continuousOn_const.mul qSeed_static.regular).add (continuousOn_const.mul V.regular)
    exact S.congr fun _ U=>(qTaylor_d g γ a U).deriv
  refine ⟨C,O,?_⟩
  have B:IntervalIntegrable (fun u=>2*(a^2*qSeedNorm qStatic u+(a^3)^2*qSeedNorm (qThird g γ) u)) volume 0 1:=((qSeed_static.finite.const_mul (a^2)).add (V.finite.const_mul ((a^3)^2))).const_mul 2
  rw[intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one] at B ⊢
  have M:ContinuousOn (qSeedNorm (qTaylorScalar g γ a)) (Ioo 0 1):=continuousOn_id.mul ((O.mono Ioo_subset_Ioc_self).pow 2)
  apply B.mono' (M.aestronglyMeasurable measurableSet_Ioo)
  filter_upwards[ae_restrict_mem (μ:=volume) (measurableSet_Ioo (a:=(0:ℝ)) (b:=1))] with u U
  rw[Real.norm_eq_abs,qSeedNorm,abs_of_nonneg (mul_nonneg U.1.le (sq_nonneg _)),(qTaylor_d g γ a ⟨U.1,U.2.le⟩).deriv,qSeedNorm,qSeedNorm]
  nlinarith [mul_nonneg U.1.le (sq_nonneg (a*deriv qStatic u-a^3*deriv (qThird g γ) u))]
theorem exact_metric_for_matched_scalar (g γ a:ℝ):
    let v:=qTaylorScalar g γ a
    qSolvedLapse γ v 0=0 ∧ qSolvedMass g γ v 1=0 ∧ ∀u∈Ioo (0:ℝ) 1,
      qMassConstraint g γ (qSolvedMass g γ v) v u=0 ∧ qLapseConstraint γ (qSolvedLapse γ v) v u=0:=
  exact_radial_constraints (qTaylor_seed g γ a) g γ
#print axioms exact_metric_for_matched_scalar
end
end AdS4CFT3.Scalar.Thermal
