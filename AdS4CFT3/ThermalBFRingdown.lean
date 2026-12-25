import AdS4CFT3.ThermalBFPulse

/-! The exact retarded response to an arbitrary integrable past pulse is an
absolutely convergent sum of the two quasinormal towers. At k=0 the towers
ring coherently with a doubled late-time amplitude, not a t exp(-t) term. -/
namespace AdS4CFT3.Scalar.Thermal
open Real Complex Filter Set MeasureTheory
open scoped Topology BigOperators
noncomputable section

lemma bfMass_nonneg (F:ℝ→ℂ):0≤bfHistoryMass F:=integral_nonneg fun _=>norm_nonneg _
lemma bfPhase_norm (x:ℝ):‖Complex.exp (I*(x:ℂ))‖=1:=by simp [Complex.norm_exp,Complex.mul_re]
lemma bfRate_norm_geom (n:ℕ)(k t:ℝ):‖Complex.exp (bfRate n k*(t:ℂ))‖=
    Real.exp (-(2*t))^n*Real.exp (-t):=by
  rw[bfRate_power,norm_mul,norm_pow,norm_mul,bfPhase_norm,mul_one]
  simp only[Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
lemma bf_driven_geom {F:ℝ→ℂ}(H:IntegrableOn F (Ici 0))(n:ℕ)(k t:ℝ):
    ‖bfDrivenMode n k F t‖≤(2*Real.exp (-t)*bfHistoryMass F)*Real.exp (-(2*t))^n:=by
  unfold bfDrivenMode;apply (norm_add_le _ _).trans
  rw[norm_mul,norm_mul,bfRate_norm_geom,bfRate_norm_geom]
  calc
    _≤Real.exp (-(2*t))^n*Real.exp (-t)*bfHistoryMass F+Real.exp (-(2*t))^n*Real.exp (-t)*bfHistoryMass F:=by gcongr <;> exact bf_history_mode_bound H _ _
    _=_:=by ring
theorem postpulse_absolute_ringdown {F:ℝ→ℂ}(H:IntegrableOn F (Ici 0))(k:ℝ){t:ℝ}(T:0<t):
    Summable (fun n=>‖bfDrivenMode n k F t‖) ∧ HasSum (fun n=>bfDrivenMode n k F t) (bfAfter k F t):=by
  have Q:Real.exp (-(2*t))<1:=Real.exp_lt_one_iff.mpr (by linarith)
  have S:=summable_geometric_of_lt_one (Real.exp_pos (-(2*t))).le Q
  have G:Summable (fun n=>‖bfDrivenMode n k F t‖):=Summable.of_nonneg_of_le (fun _=>norm_nonneg _) (fun n=>bf_driven_geom H n k t) (S.mul_left _)
  refine ⟨G,(hasSum_iff_tendsto_nat_of_summable_norm G).mpr (tendsto_iff_dist_tendsto_zero.mpr ?_)⟩
  apply squeeze_zero (fun _=>dist_nonneg) (fun n=>?_)
      (show Tendsto (fun n:ℕ=>Real.exp (-(2*t))^n/Real.sinh t*bfHistoryMass F) atTop (𝓝 0) by simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one (Real.exp_pos _).le Q).div_const (Real.sinh t)).mul_const (bfHistoryMass F))
  rw[dist_comm,dist_eq_norm];exact driven_ringdown_error H n k T
theorem switched_drive_hasSum {J:ℝ→ℂ}(Z:∀v>0,J v=0)(H:IntegrableOn (fun u=>J (-u)) (Ici 0))(k μ:ℝ){t:ℝ}(T:0<t):
    HasSum (fun n=>bfDrivenMode n k (fun u=>J (-u)) t) (bfDrive k μ J t):=by
  rw[bf_switch_off k μ Z T];exact (postpulse_absolute_ringdown H k T).2

def bfLead (k:ℝ)(F:ℝ→ℂ)(t:ℝ):ℂ:=Complex.exp (I*(k*t:ℝ))*bfHistoryMode 0 k F+Complex.exp (I*(-k*t:ℝ))*bfHistoryMode 0 (-k) F
lemma bfLead_norm {F:ℝ→ℂ}(H:IntegrableOn F (Ici 0))(k t:ℝ):‖bfLead k F t‖≤2*bfHistoryMass F:=by
  unfold bfLead;apply (norm_add_le _ _).trans;rw[norm_mul,norm_mul,bfPhase_norm,bfPhase_norm,one_mul,one_mul];linarith [bf_history_mode_bound H 0 k,bf_history_mode_bound H 0 (-k)]
lemma bf_exp_cancel (t:ℝ):(Real.exp t:ℂ)*(Real.exp (-t):ℂ)=1:=by norm_cast;rw[← Real.exp_add];simp
lemma bfLead_eq (k:ℝ)(F:ℝ→ℂ)(t:ℝ):(Real.exp t:ℂ)*bfDrivenMode 0 k F t=bfLead k F t:=by
  rw[bfDrivenMode,bfLead,bfRate_power,bfRate_power];simp only[pow_zero,one_mul];linear_combination (Complex.exp (I*(k*t:ℝ))*bfHistoryMode 0 k F+Complex.exp (I*(-k*t:ℝ))*bfHistoryMode 0 (-k) F)*(bf_exp_cancel t)
def bfRemScale (t:ℝ):ℝ:=2*Real.exp (-(2*t))/(1-Real.exp (-(2*t)))
lemma bfRemScale_eq {t:ℝ}(T:0<t):bfRemScale t=Real.exp t*(Real.exp (-(2*t))/Real.sinh t):=by
  have E:Real.exp t*Real.exp (-t)=1:=by rw[←Real.exp_add];simp
  rw[bfRemScale,bf_time_den];field_simp [(Real.sinh_pos_iff.mpr T).ne',(Real.exp_pos (-t)).ne'];linear_combination -E
lemma bfRemScale_zero:Tendsto bfRemScale atTop (𝓝 0):=by
  have A:Tendsto (fun t:ℝ=>Real.exp (-(2*t))) atTop (𝓝 0):=Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop (by norm_num:0<(2:ℝ)))
  change Tendsto (fun t:ℝ=>2*Real.exp (-(2*t))/(1-Real.exp (-(2*t)))) atTop (𝓝 0)
  simpa [Pi.div_def] using (A.const_mul 2).div ((tendsto_const_nhds (x:=(1:ℝ))).sub A) (by norm_num:1-(0:ℝ)≠0)
theorem leading_ringdown_error {F:ℝ→ℂ}(H:IntegrableOn F (Ici 0))(k:ℝ){t:ℝ}(T:0<t):
    ‖(Real.exp t:ℂ)*bfAfter k F t-bfLead k F t‖≤bfRemScale t*bfHistoryMass F:=by
  rw[←bfLead_eq,←mul_sub,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),bfRemScale_eq T,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  simpa only[Finset.sum_range_one,pow_one] using driven_ringdown_error H 1 k T
theorem coherent_zero_momentum_tail {F:ℝ→ℂ}(H:IntegrableOn F (Ici 0)):
    Tendsto (fun t:ℝ=>(Real.exp t:ℂ)*bfAfter 0 F t) atTop (𝓝 (2*bfHistoryMode 0 0 F)):=by
  apply tendsto_iff_dist_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall fun _=>dist_nonneg) _ (show Tendsto (fun t:ℝ=>bfRemScale t*bfHistoryMass F) atTop (𝓝 0) by simpa using bfRemScale_zero.mul_const (bfHistoryMass F))
  filter_upwards[eventually_gt_atTop (0:ℝ)] with t T;rw[dist_eq_norm];simpa [bfLead,two_mul] using leading_ringdown_error H 0 T
#print axioms switched_drive_hasSum
#print axioms coherent_zero_momentum_tail
end
end AdS4CFT3.Scalar.Thermal
