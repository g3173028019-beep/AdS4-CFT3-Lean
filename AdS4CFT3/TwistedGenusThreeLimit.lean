import AdS4CFT3.TwistedWeightExact
/-! # Genus-three finite weight versus the independent S³ free energy
At every rank the *entire unexpanded* localization handle is evaluated on the
explicit globally regular, asymptotically Bethe trial. The diagonal determinant
and the ordinary Jacobian are not dropped. This is a limit of trial weights,
not a proof of a genuine finite-rank saddle or of dominance in the sum over vacua. -/
noncomputable section
namespace AdS4CFT3.Twisted.RadialBethe
open Complex Finset Set Filter MeasureTheory AlgebraicBethe
open scoped Topology
private theorem vol_shift:Tendsto (fun N:ℕ=>scaleVol (N+1)/scaleVol N) atTop (𝓝 1):=by
  have z:Tendsto (fun N:ℕ=>(1:ℝ)/(N:ℝ)) atTop (𝓝 0):=tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have q:Tendsto (fun N:ℕ=>((N+1:ℕ):ℝ)/(N:ℝ)) atTop (𝓝 1):=by
    have e:=tendsto_const_nhds (x:=(1:ℝ)) |>.add z
    rw [add_zero] at e;apply e.congr';filter_upwards [eventually_gt_atTop (0:ℕ)] with N hn
    have H:(N:ℝ)≠0:=by exact_mod_cast hn.ne'
    push_cast;field_simp [H] <;>ring
  have s:=Real.continuous_sqrt.continuousAt.tendsto.comp q
  change Tendsto (fun n:ℕ=>Real.sqrt (((n+1:ℕ):ℝ)/(n:ℝ))) atTop (𝓝 (Real.sqrt 1)) at s
  rw [Real.sqrt_one] at s;have e:=q.mul s;rw [one_mul] at e
  apply e.congr;intro N;rw [Real.sqrt_div (by positivity)];unfold scaleVol;ring
private theorem rescale {p:ℕ→ℝ}{c:ℝ}(h:Tendsto (fun N=>p N/scaleVol (N+1)) atTop (𝓝 c)):
  Tendsto (fun N=>p N/scaleVol N) atTop (𝓝 c):=by
  have e:=h.mul vol_shift;rw [mul_one] at e;apply e.congr;intro N
  have hp:scaleVol (N+1)≠0:=by unfold scaleVol;positivity
  field_simp [hp]
private theorem diag_lower_order:Tendsto (fun N:ℕ=>Real.log ((N:ℝ)+1)/scaleVol N) atTop (𝓝 0):=by
  have s:=tendsto_const_nhds (x:=(1:ℝ)) |>.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  apply squeeze_zero' (.of_forall (fun N=>div_nonneg (Real.log_nonneg (by linarith [Nat.cast_nonneg (α:=ℝ) N])) (by unfold scaleVol;positivity))) _ s
  filter_upwards [eventually_gt_atTop (0:ℕ)] with N hN
  have hn:0<(N:ℝ):=by exact_mod_cast hN
  have L:=Real.log_le_sub_one_of_pos (x:=(N:ℝ)+1) (by positivity)
  change Real.log ((N:ℝ)+1)/((N:ℝ)*Real.sqrt N)≤1/Real.sqrt N
  rw [←div_div];apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _);apply (div_le_iff₀ hn).mpr;linarith
private theorem spacing_pos:0<symSpacing:=by unfold symSpacing;positivity
theorem vector_pairs_limit:Tendsto (fun N:ℕ=>openPairs symSpacing (-(Real.pi/2)) (Real.pi/2) N/scaleVol N)
    atTop (𝓝 (Real.pi^2/(6*symSpacing))):=by
  have h:=open_full_limit (D:=symSpacing) (a:=-(Real.pi/2)) (b:=Real.pi/2) spacing_pos (fun q hq=>by simp [Real.pi_pos.le])
  apply rescale;convert h using 2
  simp only [neg_add_cancel,zero_mul,gp];rw [setIntegral_const,Real.volume_real_Ico_of_le (by norm_num : (0:ℝ)≤1)];simp;ring
theorem matter_pairs_limit:Tendsto (fun N:ℕ=>openPairs (2*symSpacing) Real.pi Real.pi N/scaleVol N) atTop (𝓝 0):=by
  have D:=spacing_pos
  have h:=open_full_limit (D:=2*symSpacing) (a:=Real.pi) (b:=Real.pi) (by positivity) (fun q hq=>by
    constructor
    · exact mul_nonneg (by positivity) hq.1
    · nlinarith [mul_nonneg Real.pi_pos.le (sub_nonneg.mpr hq.2.le)])
  apply rescale;convert h using 2
  let E:=2*(2*symSpacing)
  have hd (q:ℝ):HasDerivAt (fun x:ℝ=>(Real.pi^2/E)*(2*x^3/3-x^2+x/3))
      (gp 1 Real.pi ((Real.pi+Real.pi)*q)/E) q:=by
    convert ((((((hasDerivAt_id' q).pow 3).const_mul 2).div_const 3).sub ((hasDerivAt_id' q).pow 2)).add ((hasDerivAt_id' q).div_const 3)).const_mul (Real.pi^2/E) using 1
    unfold gp;ring
  rw [integral_Ico_eq_integral_Ioc,←intervalIntegral.integral_of_le (by norm_num : (0:ℝ)≤1)]
  change 0=∫q in (0:ℝ)..1,gp 1 Real.pi ((Real.pi+Real.pi)*q)/E
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _=>hd x) ((by unfold gp;fun_prop:Continuous (fun q:ℝ=>gp 1 Real.pi ((Real.pi+Real.pi)*q)/E)).intervalIntegrable ..)];ring
theorem genus_three_trial_weight:
    Tendsto (fun N:ℕ=>Real.log ‖universalWeight N‖/scaleVol N) atTop (𝓝 (2*(Real.pi/3*Real.sqrt 2))):=by
  have v:=vector_pairs_limit.const_mul 4;have m:=matter_pairs_limit.const_mul 2
  have j:=ordinary_det_negligible
  change Tendsto (fun N:ℕ=>Real.log ‖(ordinaryJ N 1).det‖/scaleVol N) atTop (𝓝 0) at j
  have H:=((j.add diag_lower_order).add (v.sub m)).const_mul 2
  have cl:2*(0+0+(4*(Real.pi^2/(6*symSpacing))-2*0))=2*(Real.pi/3*Real.sqrt 2):=by
    unfold symSpacing
    field_simp [Real.pi_ne_zero,show Real.sqrt 2≠0 by positivity];rw [Real.sq_sqrt (show (0:ℝ)≤2 by norm_num)];ring
  rw [cl] at H;apply H.congr;intro N;rw [log_weight];ring
theorem finite_handle_over_round:
    Tendsto (fun N:ℕ=>Real.log ‖universalWeight N‖/(-Real.log (QuantumGas.reducedPartition 1 N))) atTop (𝓝 2):=by
  let C:=Real.pi/3*Real.sqrt 2
  have hp:0<C:=by dsimp [C];positivity
  have f:Tendsto (fun N:ℕ=> -Real.log (QuantumGas.reducedPartition 1 N)/scaleVol N) atTop (𝓝 C):=by simpa [C,scaleVol] using QuantumGas.reduced_partition_large_N (k:=1) (by decide)
  have H:=genus_three_trial_weight.div f hp.ne'
  change Tendsto _ atTop (𝓝 (2*C/C)) at H;rw [show 2*C/C=2 by field_simp [hp.ne']] at H
  apply H.congr';filter_upwards [eventually_gt_atTop (0:ℕ)] with N hn
  have hn':0<(N:ℝ):=by exact_mod_cast hn
  exact div_div_div_cancel_right₀ (show scaleVol N≠0 by unfold scaleVol;positivity) _ _
#print axioms genus_three_trial_weight
#print axioms finite_handle_over_round
end AdS4CFT3.Twisted.RadialBethe
