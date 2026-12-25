import AdS4CFT3.ThermalQuotientCompletion

/-! Global comparison in the homogeneous **probe** sector for the compact
hyperbolic black hole. The competitor need not be a saddle, or perturbatively
small. We only require its normalized radial trace to be continuous, interior
differentiable, and have finite weighted kinetic action. -/
namespace AdS4CFT3.Scalar.Thermal
open Real Complex Set Filter MeasureTheory
open scoped Topology Interval
noncomputable section

theorem robin_square_completion {μ κ g α:ℝ}(T:qSmall (g*α^2))(V:qBeta μ α (g*α^2)=κ*α){r:ℝ→ℝ}
    (C:ContinuousOn r (Icc 0 1))(R:∀u∈Ioo (0:ℝ) 1,DifferentiableAt ℝ r u)
    (K:IntervalIntegrable (qKinetic (qTrial α (g*α^2) r)) volume 0 1):
    qEnergy μ κ g (qTrial α (g*α^2) r)-qProbeEnergy μ κ g α=
      (∫u in (0:ℝ)..1,qRelative α (g*α^2) r u)+g/4*(∫u in (0:ℝ)..1,qMismatch α (g*α^2) r u):=by
  let t:=g*α^2
  have A:=qLocal_int g (qTrial_cont α t C) K
  have B:=qLocal_int g (qRatio_cont α t) (qKinetic_int α t)
  have J:=qRelative_int α t C R K
  have L:IntervalIntegrable (qMismatch α t r) volume 0 1:=(qMismatch_cont α t C).intervalIntegrable_of_Icc zero_le_one
  have I:IntervalIntegrable (fun u=>(qLocalAction g (qTrial α t r) u-qLocalAction g (qRatioField α t) u)-(qRelative α t r u+g/4*qMismatch α t r u)) volume 0 1:=(A.sub B).sub (J.add (L.const_mul _))
  have H:=intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one (qFluxDiff_cont α t C) (fun u U=>nonlinear_ground_state_transform α g T U (R u U)) I
  rw[intervalIntegral.integral_sub (A.sub B) (J.add (L.const_mul _)),intervalIntegral.integral_sub A B,intervalIntegral.integral_add J (L.const_mul _),intervalIntegral.integral_const_mul,qFluxDiff,qFluxDiff,qMomentum_one,qRatio_zero,mul_zero,zero_mul,zero_sub] at H
  have Q:(κ-qCritical μ)*α^2/2=α*qMomentum α t 0:=by rw[qMomentum_zero];unfold qBeta at V;unfold qCritical t;linear_combination -(α/2)*V
  rw[←qEnergy_branch];unfold qEnergy;change (_+(κ-qCritical μ)*(qTrial α t r 0)^2/2)-(_+(κ-qCritical μ)*(qRatioField α t 0)^2/2)=_
  rw[qTrial,qRatio_zero];linear_combination H+(r 0^2-1)*Q
lemma qNonnegSlab {f:ℝ→ℝ}(F:∀u∈Ioo (0:ℝ) 1,0≤f u):0≤∫u in (0:ℝ)..1,f u:=by
  rw[intervalIntegral.integral_of_le zero_le_one,integral_Ioc_eq_integral_Ioo];apply integral_nonneg_of_ae
  filter_upwards[ae_restrict_mem (μ:=volume) (measurableSet_Ioo (a:=(0:ℝ)) (b:=1))] with u U using F u U
lemma qRelative_nonneg (α t:ℝ)(r:ℝ→ℝ){u:ℝ}(U:u∈Ioo (0:ℝ) 1):0≤qRelative α t r u:=mul_nonneg (qM_nonneg U) (sq_nonneg _)
lemma qMismatch_nonneg (α t:ℝ)(r:ℝ→ℝ)(u:ℝ):0≤qMismatch α t r u:=by unfold qMismatch qPower4;positivity [qD_nonneg u]
lemma qRatio_ne {α t:ℝ}(A:α≠0)(T:qSmall t){u:ℝ}(U:u∈Icc (0:ℝ) 1):qRatioField α t u≠0:=by
  rw[qRatio_state T α U];exact mul_ne_zero A (lt_of_lt_of_le (by norm_num) (qExt_tube T u).1).ne'
structure QAdmissible (h:ℝ→ℝ):Prop where
  trace:ContinuousOn h (Icc 0 1)
  diff:∀u∈Ioo (0:ℝ) 1,DifferentiableAt ℝ h u
  finite:IntervalIntegrable (qKinetic h) volume 0 1
lemma qKinetic_congr {h k:ℝ→ℝ}(E:EqOn h k (Icc 0 1)){u:ℝ}(U:u∈Ioo (0:ℝ) 1):qKinetic h u=qKinetic k u:=by
  have X:h=ᶠ[𝓝 u]k:=by filter_upwards[Icc_mem_nhds U.1 U.2] with x V using E V
  rw[qKinetic,qKinetic,X.deriv_eq]
lemma qEnergy_congr {h k:ℝ→ℝ}(E:EqOn h k (Icc 0 1))(μ κ g:ℝ):qEnergy μ κ g h=qEnergy μ κ g k:=by
  have Z:h 0=k 0:=E (left_mem_Icc.mpr zero_le_one)
  unfold qEnergy;rw[Z];congr 1
  rw[intervalIntegral.integral_of_le zero_le_one,intervalIntegral.integral_of_le zero_le_one,integral_Ioc_eq_integral_Ioo,integral_Ioc_eq_integral_Ioo]
  apply integral_congr_ae;filter_upwards[ae_restrict_mem (μ:=volume) (measurableSet_Ioo (a:=(0:ℝ)) (b:=1))] with u U
  rw[qLocalAction,qLocalAction,qKinetic_congr E U,qPot,qPot,E (Ioo_subset_Icc_self U)]
/-- The exact positive decomposition is valid for every regular finite-energy
competitor, on writing it as the positive saddle times its actual ratio. -/
theorem finite_energy_comparison {μ κ g α:ℝ}(A:α≠0)(T:qSmall (g*α^2))(V:qBeta μ α (g*α^2)=κ*α){v:ℝ→ℝ}(F:QAdmissible v):
    let t:=g*α^2
    let r:=fun u=>v u/qRatioField α t u
    qEnergy μ κ g v-qProbeEnergy μ κ g α=(∫u in (0:ℝ)..1,qRelative α t r u)+g/4*(∫u in (0:ℝ)..1,qMismatch α t r u):=by
  dsimp only;let t:=g*α^2;let r:=fun u=>v u/qRatioField α t u
  have C:ContinuousOn r (Icc 0 1):=F.trace.div (qRatio_cont α t) (fun _ U=>qRatio_ne A T U)
  have R(u:ℝ)(U:u∈Ioo (0:ℝ) 1):DifferentiableAt ℝ r u:=(F.diff u U).div (qRatio_jet α t ⟨U.1,U.2.le⟩).differentiableAt (qRatio_ne A T (Ioo_subset_Icc_self U))
  have E:EqOn (qTrial α t r) v (Icc 0 1):=by intro u U;change qRatioField α t u*(v u/qRatioField α t u)=v u;have Z:qRatioField α t u≠0:=qRatio_ne A T U;field_simp[Z]
  have K:IntervalIntegrable (qKinetic (qTrial α t r)) volume 0 1:=by
    apply F.finite.congr_uIoo;intro u U;rw[uIoo_of_lt zero_lt_one] at U;exact (qKinetic_congr E U).symm
  change qEnergy μ κ g v-qProbeEnergy μ κ g α=_
  rw[←qEnergy_congr E μ κ g];exact robin_square_completion T V C R K
theorem robin_global_probe_minimum {μ κ g α:ℝ}(G:0<g)(A:α≠0)(T:qSmall (g*α^2))(V:qBeta μ α (g*α^2)=κ*α){v:ℝ→ℝ}(F:QAdmissible v):
    qProbeEnergy μ κ g α≤qEnergy μ κ g v:=by
  have E:=finite_energy_comparison A T V F;dsimp only at E
  have N:=qNonnegSlab (fun u U=>qRelative_nonneg α (g*α^2) (fun z=>v z/qRatioField α (g*α^2) z) U)
  have P:=qNonnegSlab (fun u _=>qMismatch_nonneg α (g*α^2) (fun z=>v z/qRatioField α (g*α^2) z) u)
  linarith [mul_nonneg (by linarith:0≤g/4) P]
#print axioms finite_energy_comparison
#print axioms robin_global_probe_minimum
end
end AdS4CFT3.Scalar.Thermal
