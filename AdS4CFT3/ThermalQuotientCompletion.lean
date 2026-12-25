import AdS4CFT3.ThermalQuotientFreeEnergy

/-! Nonlinear ground-state transform for the horizon-regular scalar saddle.
The comparison profile need not obey its equation of motion or share its
source amplitude. Weighted finite kinetic energy, rather than a finite
unweighted normal derivative at the BF endpoint, is the natural class. -/
namespace AdS4CFT3.Scalar.Thermal
open Real Complex Set Filter MeasureTheory
open scoped Topology Interval
noncomputable section

def qPot (h:ℝ→ℝ)(u:ℝ):ℝ:=qQuarticDensity u*h u^4
def qLocalAction (g:ℝ)(h:ℝ→ℝ)(u:ℝ):ℝ:=qKinetic h u+g/4*qPot h u
def qEnergy (μ κ g:ℝ)(h:ℝ→ℝ):ℝ:=(∫ u in (0:ℝ)..1,qLocalAction g h u)+(κ-qCritical μ)*(h 0)^2/2
def qTrial (α t:ℝ)(r:ℝ→ℝ)(u:ℝ):ℝ:=qRatioField α t u*r u
def qRelative (α t:ℝ)(r:ℝ→ℝ)(u:ℝ):ℝ:=qM u*(qRatioField α t u*deriv r u)^2
def qMismatch (α t:ℝ)(r:ℝ→ℝ)(u:ℝ):ℝ:=qPower4 α t u*(r u^2-1)^2
def qFluxDiff (α t:ℝ)(r:ℝ→ℝ)(u:ℝ):ℝ:=(qRatioField α t u*qMomentum α t u)*(r u^2-1)
lemma qM_cont:ContinuousOn qM (Ioo (0:ℝ) 1):=by
  intro u U;apply ContinuousAt.continuousWithinAt
  exact (qP_jet U.1).continuousAt.mul ((qStatic_diff U.1).continuousAt.pow 2)
lemma qM_nonneg {u:ℝ}(U:u∈Ioo (0:ℝ) 1):0≤qM u:=by rw[qM,qP_mass U.1];exact mul_nonneg (mul_nonneg (sub_nonneg.mpr U.2.le) U.1.le) (sq_nonneg _)
lemma qPot_cont {h:ℝ→ℝ}(C:ContinuousOn h (Icc 0 1)):ContinuousOn (qPot h) (Icc 0 1):=qQuartic_cont.mul (C.pow 4)
lemma qLocal_int (g:ℝ){h:ℝ→ℝ}(C:ContinuousOn h (Icc 0 1))(K:IntervalIntegrable (qKinetic h) volume 0 1):
    IntervalIntegrable (qLocalAction g h) volume 0 1:=K.add (((qPot_cont C).intervalIntegrable_of_Icc zero_le_one).const_mul (g/4))
lemma qTrial_cont (α t:ℝ){r:ℝ→ℝ}(C:ContinuousOn r (Icc 0 1)):ContinuousOn (qTrial α t r) (Icc 0 1):=(qRatio_cont α t).mul C
lemma qTrial_jet (α t:ℝ){r:ℝ→ℝ}{u:ℝ}(U:u∈Ioo (0:ℝ) 1)(R:DifferentiableAt ℝ r u):
    HasDerivAt (qTrial α t r) (deriv (qRatioField α t) u*r u+qRatioField α t u*deriv r u) u:=
  (qRatio_jet α t ⟨U.1,U.2.le⟩).differentiableAt.hasDerivAt.fun_mul R.hasDerivAt
lemma qMismatch_cont (α t:ℝ){r:ℝ→ℝ}(C:ContinuousOn r (Icc 0 1)):ContinuousOn (qMismatch α t r) (Icc 0 1):=(qPower_cont α t).mul (((C.pow 2).sub continuousOn_const).pow 2)
lemma qRelative_int (α t:ℝ){r:ℝ→ℝ}(C:ContinuousOn r (Icc 0 1))(R:∀u∈Ioo (0:ℝ) 1,DifferentiableAt ℝ r u)
    (K:IntervalIntegrable (qKinetic (qTrial α t r)) volume 0 1):IntervalIntegrable (qRelative α t r) volume 0 1:=by
  have B:IntervalIntegrable (fun u=>2*(qKinetic (qTrial α t r) u+qKinetic (qRatioField α t) u*r u^2)) volume 0 1:=
    (K.add ((qKinetic_int α t).mul_continuousOn (by rw[uIcc_of_le zero_le_one];exact C.pow 2))).const_mul 2
  rw[intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one] at B ⊢
  have H:=((qRatio_cont α t).mono Ioo_subset_Icc_self).aestronglyMeasurable (μ:=volume) measurableSet_Ioo
  have M:=qM_cont.aestronglyMeasurable (μ:=volume) measurableSet_Ioo
  have D:=H.mul ((measurable_deriv r).aestronglyMeasurable (μ:=volume.restrict (Ioo (0:ℝ) 1)))
  apply B.mono' (M.mul (D.mul D) |>.congr (by filter_upwards with u;unfold qRelative;simp only[Pi.mul_apply,pow_two]))
  filter_upwards[ae_restrict_mem (μ:=volume) (measurableSet_Ioo (a:=(0:ℝ)) (b:=1))] with u U
  rw[Real.norm_eq_abs,qRelative,abs_of_nonneg (mul_nonneg (qM_nonneg U) (sq_nonneg _))]
  simp only[qKinetic,(qTrial_jet α t U (R u U)).deriv]
  nlinarith [mul_nonneg (qM_nonneg U) (sq_nonneg (2*deriv (qRatioField α t) u*r u+qRatioField α t u*deriv r u))]
lemma qFluxDiff_cont (α t:ℝ){r:ℝ→ℝ}(C:ContinuousOn r (Icc 0 1)):ContinuousOn (qFluxDiff α t r) (Icc 0 1):=
 ((qRatio_cont α t).mul (qMomentum_cont α t).continuousOn).mul ((C.pow 2).sub continuousOn_const)
/-- Local interacting square completion. -/
theorem nonlinear_ground_state_transform (α g:ℝ)(T:qSmall (g*α^2)){r:ℝ→ℝ}{u:ℝ}(U:u∈Ioo (0:ℝ) 1)(R:DifferentiableAt ℝ r u):
    HasDerivAt (qFluxDiff α (g*α^2) r)
      ((qLocalAction g (qTrial α (g*α^2) r) u-qLocalAction g (qRatioField α (g*α^2)) u)-
      (qRelative α (g*α^2) r u+g/4*qMismatch α (g*α^2) r u)) u:=by
  apply ((qVirial_jet α g T U).fun_mul ((R.hasDerivAt.pow 2).sub_const 1)).congr_deriv
  simp only[qLocalAction,qMismatch,qPot,qRelative,qPower4,qKinetic,(qTrial_jet α (g*α^2) U R).deriv,qTrial,←qMomentum_value α (g*α^2) ⟨U.1,U.2.le⟩,Pi.pow_apply];ring
lemma qEnergy_branch (μ κ g α:ℝ):qEnergy μ κ g (qRatioField α (g*α^2))=qProbeEnergy μ κ g α:=by
  let t:=g*α^2
  have K:=qKinetic_int α t;have V:=qPower_int α t
  unfold qEnergy qProbeEnergy qKineticEnergy qQuarticPower
  change (∫u in (0:ℝ)..1,qKinetic (qRatioField α t) u+g/4*qPower4 α t u)+_ = _
  rw[intervalIntegral.integral_add K (V.const_mul _),intervalIntegral.integral_const_mul,intervalIntegral.integral_of_le zero_le_one,integral_Ioc_eq_integral_Ioo,intervalIntegral.integral_of_le zero_le_one,integral_Ioc_eq_integral_Ioo,qRatio_zero]
#print axioms nonlinear_ground_state_transform
end
end AdS4CFT3.Scalar.Thermal
