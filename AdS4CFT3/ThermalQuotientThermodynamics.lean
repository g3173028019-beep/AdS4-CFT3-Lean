import AdS4CFT3.ThermalQuotientCriticalScaling

/-! One-sided quadratic free-energy singularity vs the external Robin
coupling. The coefficient is determined by a bulk quartic integral,
not a phenomenological Landau potential. -/
namespace AdS4CFT3.Scalar.Thermal
open Real Complex Set Filter MeasureTheory
open scoped Topology
noncomputable section

lemma qPower_factor (α t:ℝ):qQuarticPower α t=α^4*qQuarticPower 1 t:=by
  unfold qQuarticPower;rw[←integral_const_mul];apply integral_congr_ae
  filter_upwards with u;unfold qPower4 qRatioField;ring
lemma qFourth_est {t:ℝ}(T:qSmall t):|qQuarticPower 1 t-qQuarticOverlap|≤(32*(|t| * qOperatorCap))*qQuarticOverlap:=by
  unfold qQuarticPower qQuarticOverlap
  have A:IntegrableOn (qPower4 1 t) (Ioo (0:ℝ) 1):=(qPower_cont 1 t).integrableOn_Icc.mono_set Ioo_subset_Icc_self
  rw[←integral_sub A qQuartic_integrable,←Real.norm_eq_abs,←integral_const_mul]
  apply norm_integral_le_of_norm_le (qQuartic_integrable.const_mul _)
  filter_upwards[ae_restrict_mem (μ:=volume) (measurableSet_Ioo (a:=(0:ℝ)) (b:=1))] with u U
  rw[Real.norm_eq_abs,qPower4,qRatio_state T 1 ⟨U.1.le,U.2.le⟩,one_mul]
  let x:=qEvaluate (qState t) u
  have X:x∈Icc (3/4:ℝ) (5/4):=qExt_tube T u
  have P:0≤x:=by linarith [X.1]
  have Z:|x-1|≤4*(|t| * qOperatorCap):=qState_eval T ⟨qClamp u,qClamp_mem u⟩
  have Y:x^2≤(5/4:ℝ)^2:=pow_le_pow_left₀ P X.2 2
  have B:(x+1)*(x^2+1)≤8:=by
    calc
      _≤((5/4:ℝ)+1)*((5/4:ℝ)^2+1):=mul_le_mul (by linarith [X.2]) (by linarith) (by positivity) (by norm_num)
      _≤_:=by norm_num
  change |qQuarticDensity u*x^4-qQuarticDensity u|≤_
  rw[show qQuarticDensity u*x^4-qQuarticDensity u=qQuarticDensity u*((x-1)*((x+1)*(x^2+1))) by ring,abs_mul,abs_of_nonneg (qD_nonneg _),abs_mul,abs_of_nonneg (by positivity:0≤(x+1)*(x^2+1)),mul_comm (32*_)]
  apply mul_le_mul_of_nonneg_left _ (qD_nonneg _)
  calc
    _≤(4*(|t| * qOperatorCap))*8:=mul_le_mul Z B (by positivity) (by positivity [qOperatorCap_pos])
    _=_:=by ring
lemma qFourth_lim:Tendsto (qQuarticPower 1) (𝓝 0) (𝓝 qQuarticOverlap):=by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have L:Tendsto (fun t:ℝ=>32*(|t| * qOperatorCap)*qQuarticOverlap) (𝓝 0) (𝓝 0):=by
    simpa using (show Continuous (fun t:ℝ=>32*(|t| * qOperatorCap)*qQuarticOverlap) by fun_prop).continuousAt (x:=(0:ℝ)) |>.tendsto
  apply squeeze_zero' (.of_forall fun _=>norm_nonneg _) _ L
  filter_upwards[qSmall_nhds] with t T;simpa only[Real.norm_eq_abs] using qFourth_est T

def qCondensedEnergy (μ g δ:ℝ):ℝ:=qProbeEnergy μ (qCritical μ-δ) g (qCondensate g δ)
lemma qCondensed_identity {g δ:ℝ}(μ:ℝ)(G:0<g)(H:δ∈Ioo (0:ℝ) (qDeficit qWindow)):
    qCondensedEnergy μ g δ/δ^2 = -qQuarticPower 1 (qGapParam δ)/(4*g*qBranchCoeff (qGapParam δ)^2):=by
  obtain ⟨A,S,T⟩:=qCondensate_facts G H
  have P:=condensed_free_energy G A.ne' (S ▸ T) (qCondensate_robin μ G H)
  rw[qCondensedEnergy,P.1,qPower_factor,S]
  have D:=(qGap_spec H).2;change qGapParam δ*qBranchCoeff (qGapParam δ)=δ at D
  have B (a j v x d:ℝ)(N:a≠0)(J:j≠0)(U:g*a^2=x)(V:x*j=d): -(g/4)*(a^4*v)/d^2= -v/(4*g*j^2):=by subst x;subst d;field_simp[G.ne',N,J] <;> ring
  exact B _ _ _ _ _ A.ne' (qCoeff_pos T).ne' S D
/-- Approaching from the condensed side, ΔF/(κc−κ)² tends to a finite
strictly negative number. It vanishes identically on the trivial branch.
This is a Peano quadratic germ, not an assertion about second derivatives
of the unspecified kinetic or gravitational sectors. -/
theorem condensation_free_energy_germ (μ:ℝ){g:ℝ}(G:0<g):
    Tendsto (fun δ:ℝ=>qCondensedEnergy μ g δ/δ^2) (𝓝[>]0) (𝓝 (-(1/(4*g*qQuarticOverlap)))):=by
  have J:=qCoeff_critical.comp qGap_lim;have Q:=qFourth_lim.comp qGap_lim
  have L:Tendsto (fun δ:ℝ=> -qQuarticPower 1 (qGapParam δ)/(4*g*qBranchCoeff (qGapParam δ)^2)) (𝓝[>]0) (𝓝 (-qQuarticOverlap/(4*g*qQuarticOverlap^2))):=
    Q.neg.div ((J.pow 2).const_mul (4*g)) (by positivity [qQuartic_positive])
  have B:-(1/(4*g*qQuarticOverlap))= -qQuarticOverlap/(4*g*qQuarticOverlap^2):=by field_simp[G.ne',qQuartic_positive.ne']
  rw[B];apply L.congr';filter_upwards[qGap_near] with δ H using (qCondensed_identity μ G H).symm
theorem uncondensed_side (μ g:ℝ){δ:ℝ}(D:δ≤0):qCondensedEnergy μ g δ=0:=by
  have H:δ∉Ioo (0:ℝ) (qDeficit qWindow):=fun A=>not_lt_of_ge D A.1
  simp[qCondensedEnergy,qCondensate,qGapParam,H,qTrivial_energy]
#print axioms condensation_free_energy_germ
#print axioms uncondensed_side
end
end AdS4CFT3.Scalar.Thermal
