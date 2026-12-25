import AdS4CFT3.ThermalQuotientMinimum
import AdS4CFT3.ThermalQuotientCriticalScaling

/-! All global minimizers in the radial probe class: above the critical
coupling the zero vacuum is unique. Just below it the **only** global
minimizers are the two opposite, fully nonlinear regular fields already
constructed. No smallness hypothesis is imposed on competitors. -/
namespace AdS4CFT3.Scalar.Thermal
open Real Complex Set Filter MeasureTheory
open scoped Topology Interval
noncomputable section

lemma qD_positive {u:ℝ}(U:u∈Ioo (0:ℝ) 1):0<qQuarticDensity u:=by unfold qQuarticDensity;positivity [qRed_positive U.1,Real.rpow_pos_of_pos U.1 (1/8:ℝ)]
lemma qWeighted_rigid {w h:ℝ→ℝ}(W:ContinuousOn w (Icc 0 1))(H:ContinuousOn h (Icc 0 1))(P:∀u∈Ioo (0:ℝ) 1,0<w u)
    (Z:(∫u in (0:ℝ)..1,w u*(h u)^2)=0):EqOn h 0 (Icc 0 1):=by
  rw[intervalIntegral.integral_of_le zero_le_one,integral_Ioc_eq_integral_Ioo] at Z
  have C:ContinuousOn (fun u=>w u*(h u)^2) (Icc 0 1):=W.mul (H.pow 2)
  have N:∀ᵐ u ∂volume.restrict (Ioo (0:ℝ) 1),0≤w u*(h u)^2:=by filter_upwards[ae_restrict_mem (μ:=volume) (measurableSet_Ioo (a:=(0:ℝ)) (b:=1))] with u U using mul_nonneg (P u U).le (sq_nonneg _)
  have V: (fun u=>w u*(h u)^2)=ᵐ[volume.restrict (Ioo (0:ℝ) 1)]0:=(integral_eq_zero_iff_of_nonneg_ae N (C.integrableOn_Icc.mono_set Ioo_subset_Icc_self)).mp Z
  have E:=Measure.eqOn_open_of_ae_eq V isOpen_Ioo (C.mono Ioo_subset_Icc_self) continuousOn_const
  have S:EqOn h 0 (Ioo (0:ℝ) 1):=by intro u U;exact sq_eq_zero_iff.mp ((mul_eq_zero.mp (E U)).resolve_left (P u U).ne')
  exact S.of_subset_closure H continuousOn_const Ioo_subset_Icc_self (by rw[closure_Ioo (zero_ne_one : (0:ℝ)≠1)])
lemma qSign_rigid {r:ℝ→ℝ}(C:ContinuousOn r (Icc 0 1))(S:∀u∈Icc (0:ℝ) 1,r u^2=1):EqOn r 1 (Icc 0 1) ∨ EqOn r (-1) (Icc 0 1):=by
  by_cases L:∀u∈Icc (0:ℝ) 1,r u=1
  · exact Or.inl (fun _ U=>L _ U)
  push Not at L;obtain ⟨b,B,N⟩:=L
  have M:r b= -1:=(sq_eq_one_iff.mp (S b B)).resolve_left N
  right;intro u U
  rcases sq_eq_one_iff.mp (S u U) with P|P
  · obtain ⟨y,Y,V⟩:=isPreconnected_Icc.intermediate_value B U C (show (0:ℝ)∈Icc (r b) (r u) by rw[M,P];constructor <;> norm_num)
    have B0:=S y Y;rw[V] at B0;norm_num at B0
  · exact P
lemma qEnergy_neg (μ κ g:ℝ)(h:ℝ→ℝ):qEnergy μ κ g (-h)=qEnergy μ κ g h:=by
  simp[qEnergy,qLocalAction,qKinetic,qPot,deriv.neg,(show Even 4 by decide).neg_pow]
theorem condensed_minimizer_iff {μ κ g α:ℝ}(G:0<g)(A:α≠0)(T:qSmall (g*α^2))(V:qBeta μ α (g*α^2)=κ*α){v:ℝ→ℝ}(F:QAdmissible v):
    qEnergy μ κ g v=qProbeEnergy μ κ g α ↔ EqOn v (qRatioField α (g*α^2)) (Icc 0 1) ∨ EqOn v (-(qRatioField α (g*α^2))) (Icc 0 1):=by
  let t:=g*α^2;let r:=fun u=>v u/qRatioField α t u
  constructor
  · intro E
    have I:=finite_energy_comparison A T V F;dsimp only at I;rw[E,sub_self] at I
    have N:=qNonnegSlab (fun u U=>qRelative_nonneg α t r U)
    have P:=qNonnegSlab (fun u _=>qMismatch_nonneg α t r u)
    have Z:(∫u in (0:ℝ)..1,qMismatch α t r u)=0:=by
      change 0=_+g/4*(∫u in (0:ℝ)..1,qMismatch α t r u) at I
      apply le_antisymm _ P;by_contra! Z;have X:=mul_pos (by linarith:0<g/4) Z;linarith
    have W(u:ℝ)(U:u∈Ioo (0:ℝ) 1):0<qPower4 α t u:=by
      unfold qPower4;apply mul_pos (qD_positive U);exact lt_of_le_of_ne (by positivity) (Ne.symm (pow_ne_zero 4 (qRatio_ne A T (Ioo_subset_Icc_self U))))
    have C:ContinuousOn r (Icc 0 1):=F.trace.div (qRatio_cont α t) (fun _ U=>qRatio_ne A T U)
    have V0:=qWeighted_rigid (qPower_cont α t) ((C.pow 2).sub continuousOn_const) W Z
    have S(u:ℝ)(U:u∈Icc (0:ℝ) 1):r u^2=1:=sub_eq_zero.mp (V0 U)
    obtain L|L:=qSign_rigid C S
    · left;intro u U
      have B:r u=1:=L U
      exact (div_eq_one_iff_eq (qRatio_ne A T U)).mp B
    · right;intro u U
      have B:v u/qRatioField α t u= -1:=L U
      have D:=(div_eq_iff (qRatio_ne A T U)).mp B;simpa using D
  · rintro (E|E)
    · rw[qEnergy_congr E μ κ g,qEnergy_branch]
    · rw[qEnergy_congr E μ κ g,qEnergy_neg,qEnergy_branch]
lemma qEnergy_split (μ κ g:ℝ){v:ℝ→ℝ}(F:QAdmissible v):qEnergy μ κ g v=
    (∫u in (0:ℝ)..1,qKinetic v u)+g/4*(∫u in (0:ℝ)..1,qPot v u)+(κ-qCritical μ)*(v 0)^2/2:=by
  have P:IntervalIntegrable (qPot v) volume 0 1:=(qPot_cont F.trace).intervalIntegrable_of_Icc zero_le_one
  unfold qEnergy qLocalAction;rw[intervalIntegral.integral_add F.finite (P.const_mul _),intervalIntegral.integral_const_mul]
theorem disordered_unique_minimum {μ κ g:ℝ}(G:0<g)(K:qCritical μ≤κ){v:ℝ→ℝ}(F:QAdmissible v):
    0≤qEnergy μ κ g v ∧ (qEnergy μ κ g v=0 ↔ EqOn v 0 (Icc 0 1)):=by
  have B:=qNonnegSlab (fun u U=>show 0≤qKinetic v u from mul_nonneg (qM_nonneg U) (sq_nonneg _))
  have P:=qNonnegSlab (fun u _=>show 0≤qPot v u from mul_nonneg (qD_nonneg u) (by positivity))
  have A:0≤(κ-qCritical μ)*v 0^2/2:=by positivity [sub_nonneg.mpr K]
  have G4:0<g/4:=by linarith
  constructor
  · rw[qEnergy_split μ κ g F];linarith [mul_nonneg G4.le P]
  · constructor
    · intro E;rw[qEnergy_split μ κ g F] at E
      have Z:(∫u in (0:ℝ)..1,qPot v u)=0:=by apply le_antisymm _ P;by_contra! D;linarith [mul_pos G4 D]
      have Z2:(∫u in (0:ℝ)..1,qQuarticDensity u*(v u^2)^2)=0:=by simpa only[←pow_mul,show 2*2=4 by decide,qPot] using Z
      have D:=qWeighted_rigid qQuartic_cont (F.trace.pow 2) (fun _ U=>qD_positive U) Z2
      intro u U;exact sq_eq_zero_iff.mp (D U)
    · intro E;rw[qEnergy_congr E μ κ g];simp[qEnergy,qLocalAction,qKinetic,qPot]
#print axioms condensed_minimizer_iff
#print axioms disordered_unique_minimum
end
end AdS4CFT3.Scalar.Thermal
