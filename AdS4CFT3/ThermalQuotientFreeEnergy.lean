import AdS4CFT3.ThermalQuotientAction
import AdS4CFT3.ThermalQuotientPitchfork

/-! Renormalized homogeneous mixed-Robin probe free energy. The kinetic
and interaction terms are real bulk integrals; a finite reference
quadratic term specifies the Robin scheme. The on-shell virial identity
is derived by differentiating the computed bulk momentum. -/
namespace AdS4CFT3.Scalar.Thermal
open Real Complex Set Filter MeasureTheory
open scoped Topology
noncomputable section

def qPower4 (α t u:ℝ):ℝ:=qQuarticDensity u*qRatioField α t u^4
def qQuarticPower (α t:ℝ):ℝ:=∫u in Ioo (0:ℝ) 1,qPower4 α t u
def qKineticEnergy (α t:ℝ):ℝ:=∫u in Ioo (0:ℝ) 1,qKinetic (qRatioField α t) u
def qProbeEnergy (μ κ g α:ℝ):ℝ:=qKineticEnergy α (g*α^2)+g/4*qQuarticPower α (g*α^2)+(κ-qCritical μ)*α^2/2
lemma qPower_cont (α t:ℝ):ContinuousOn (qPower4 α t) (Icc 0 1):=qQuartic_cont.mul ((qRatio_cont α t).pow 4)
lemma qPower_int (α t:ℝ):IntervalIntegrable (qPower4 α t) volume 0 1:=(qPower_cont α t).intervalIntegrable_of_Icc zero_le_one
lemma qKinetic_int (α t:ℝ):IntervalIntegrable (qKinetic (qRatioField α t)) volume 0 1:=by
  have I:=((qGreen_integrable (qBranchLoad_cont t)).const_mul (-(α*t))).mul_continuousOn (qMomentum_cont α t).continuousOn
  apply I.congr_uIoo;intro u U;rw[uIoo_of_lt zero_lt_one] at U;change (-(α*t)*qGreenSlope (qBranchLoad t) u)*qMomentum α t u=qKinetic (qRatioField α t) u
  rw[←(qRatio_jet α t ⟨U.1,U.2.le⟩).deriv,←qMomentum_value α t ⟨U.1,U.2.le⟩,qKinetic];ring
lemma qVirial_jet (α g:ℝ)(T:qSmall (g*α^2)){u:ℝ}(U:u∈Ioo (0:ℝ) 1):
    HasDerivAt (fun x=>qRatioField α (g*α^2) x*qMomentum α (g*α^2) x)
      (qKinetic (qRatioField α (g*α^2)) u+g/2*qPower4 α (g*α^2) u) u:=by
  have R:=(qRatio_jet α (g*α^2) ⟨U.1,U.2.le⟩).differentiableAt.hasDerivAt
  apply (R.fun_mul (qMomentum_source α g T ⟨U.1.le,U.2.le⟩)).congr_deriv
  rw[←qMomentum_value α (g*α^2) ⟨U.1,U.2.le⟩,qKinetic,qPower4];ring
theorem on_shell_virial (α g:ℝ)(T:qSmall (g*α^2)):
    qKineticEnergy α (g*α^2)+g/2*qQuarticPower α (g*α^2)=α^2*(g*α^2)*qBranchCoeff (g*α^2)/2:=by
  let t:=g*α^2
  have K:=qKinetic_int α t;have P:=qPower_int α t
  have I:IntervalIntegrable (fun u=>qKinetic (qRatioField α t) u+g/2*qPower4 α t u) volume 0 1:=K.add (P.const_mul _)
  have H:=intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one ((qRatio_cont α t).mul (qMomentum_cont α t).continuousOn) (fun u U=>qVirial_jet α g T U) I
  rw[intervalIntegral.integral_add K (P.const_mul _),intervalIntegral.integral_const_mul,intervalIntegral.integral_of_le zero_le_one,integral_Ioc_eq_integral_Ioo,intervalIntegral.integral_of_le zero_le_one,integral_Ioc_eq_integral_Ioo] at H
  change _=qRatioField α t 1*qMomentum α t 1-qRatioField α t 0*qMomentum α t 0 at H
  rw[qMomentum_one,qMomentum_zero,qRatio_zero,mul_zero,zero_sub] at H
  change qKineticEnergy α t+g/2*qQuarticPower α t=α^2*t*qBranchCoeff t/2
  unfold qKineticEnergy qQuarticPower;linear_combination H
theorem probe_free_energy_identity (μ κ g α:ℝ)(T:qSmall (g*α^2)):
    qProbeEnergy μ κ g α=α/2*(κ*α-qBeta μ α (g*α^2))-g/4*qQuarticPower α (g*α^2):=by
  unfold qProbeEnergy qBeta qCritical;linear_combination on_shell_virial α g T
theorem qPower_nonzero {α t:ℝ}(A:α≠0)(T:qSmall t):0<qQuarticPower α t:=by
  have U:(3/4:ℝ)^4*α^4*qQuarticOverlap≤qQuarticPower α t:=by
    unfold qQuarticPower qQuarticOverlap;rw[←integral_const_mul]
    apply integral_mono_ae (qQuartic_integrable.const_mul _) ((qPower_cont α t).integrableOn_Icc.mono_set Ioo_subset_Icc_self)
    filter_upwards[ae_restrict_mem (μ:=volume) (measurableSet_Ioo (a:=(0:ℝ)) (b:=1))] with u V
    rw[qPower4,qRatio_state T α ⟨V.1.le,V.2.le⟩,mul_pow]
    have B:=pow_le_pow_left₀ (by norm_num:0≤(3/4:ℝ)) (qExt_tube T u).1 4
    nlinarith [mul_le_mul_of_nonneg_left B (mul_nonneg (qD_nonneg u) (by positivity:0≤α^4))]
  exact (mul_pos (mul_pos (by norm_num:0<(3/4:ℝ)^4) (lt_of_le_of_ne (by positivity) (Ne.symm (pow_ne_zero 4 A)))) qQuartic_positive).trans_le U
lemma qTrivial_energy (μ κ g:ℝ):qProbeEnergy μ κ g 0=0:=by
  have Z:qRatioField 0 0=(fun _=>0):=by funext u;simp[qRatioField]
  simp[qProbeEnergy,qKineticEnergy,qKinetic,qQuarticPower,qPower4,Z]
/-- A nontrivial small regular Robin saddle is strictly preferred to the
uncondensed scalar saddle in the renormalized probe action. This is not
a claim about the full gravitational partition function or global minima. -/
theorem condensed_free_energy {μ κ g α:ℝ}(G:0<g)(A:α≠0)(T:qSmall (g*α^2))(R:qBeta μ α (g*α^2)=κ*α):
    qProbeEnergy μ κ g α= -(g/4)*qQuarticPower α (g*α^2) ∧ qProbeEnergy μ κ g α<qProbeEnergy μ κ g 0:=by
  rw[probe_free_energy_identity μ κ g α T,R,qTrivial_energy];constructor
  · ring
  · have N:=mul_pos (by linarith:0<g/4) (qPower_nonzero A T);linarith
#print axioms on_shell_virial
#print axioms condensed_free_energy
end
end AdS4CFT3.Scalar.Thermal
