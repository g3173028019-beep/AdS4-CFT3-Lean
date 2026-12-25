import AdS4CFT3.ThermalBFPacketData

/-! Recovery of individual QNM pairs from the single complex retarded
time trace. Subtract the lower overtones and rescale by exp((2n+1)t):
the remainder is the nth travelling pair up to a uniform O(exp(-2t))
error, for every n and every integrable source. -/
namespace AdS4CFT3.Scalar.Thermal
open Real Complex Filter Set MeasureTheory
open scoped Topology BigOperators ComplexConjugate
noncomputable section

def bfPoleScale (n:ℕ)(t:ℝ):ℝ:=Real.exp ((2*(n:ℝ)+1)*t)
def bfTravellingPair (k:ℝ)(A B:ℂ)(t:ℝ):ℂ:=bfUnit (k*t)*A+bfUnit (-(k*t))*B
def bfOvertone (n:ℕ)(k:ℝ)(F:ℝ→ℂ)(t:ℝ):ℂ:=bfTravellingPair k (bfHistoryMode n k F) (bfHistoryMode n (-k) F) t
def bfResidual (n:ℕ)(k:ℝ)(F:ℝ→ℂ)(t:ℝ):ℂ:=(bfPoleScale n t:ℂ)*(bfAfter k F t-∑j∈Finset.range n,bfDrivenMode j k F t)
lemma bfScale_geom (n:ℕ)(t:ℝ):bfPoleScale n t*Real.exp (-(2*t))^n=Real.exp t:=by
  rw[bfPoleScale,←Real.exp_natCast_mul,←Real.exp_add];congr 1;ring
lemma bfOvertone_eq (n:ℕ)(k:ℝ)(F:ℝ→ℂ)(t:ℝ):(bfPoleScale n t:ℂ)*bfDrivenMode n k F t=bfOvertone n k F t:=by
  have C:(bfPoleScale n t:ℂ)*(Real.exp (-(2*t)):ℂ)^n*(Real.exp (-t):ℂ)=1:=by
    rw[←Complex.ofReal_pow,←Complex.ofReal_mul,bfScale_geom,bf_exp_cancel]
  rw[bfDrivenMode,bfRate_power,bfRate_power,bfOvertone,bfTravellingPair,bfUnit,bfUnit,neg_mul]
  linear_combination (Complex.exp (I*(k*t:ℝ))*bfHistoryMode n k F+Complex.exp (I*(-(k*t):ℝ))*bfHistoryMode n (-k) F)*C
lemma bfScale_tail {t:ℝ}(T:0<t)(n:ℕ):bfPoleScale n t*(Real.exp (-(2*t))^(n+1)/Real.sinh t)=bfRemScale t:=by
  rw[bfRemScale_eq T,pow_succ,←mul_div_assoc,←mul_assoc,bfScale_geom,mul_div_assoc]
theorem overtone_projection_error {F:ℝ→ℂ}(H:IntegrableOn F (Ici 0))(n:ℕ)(k:ℝ){t:ℝ}(T:0<t):
    ‖bfResidual n k F t-bfOvertone n k F t‖≤bfRemScale t*bfHistoryMass F:=by
  rw[bfResidual,←bfOvertone_eq,←mul_sub,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (show 0<bfPoleScale n t from Real.exp_pos _),sub_sub,←bfScale_tail T n,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le;simpa [Finset.sum_range_succ] using driven_ringdown_error H (n+1) k T
theorem overtone_projection {F:ℝ→ℂ}(H:IntegrableOn F (Ici 0))(n:ℕ)(k:ℝ):
    Tendsto (fun t=>bfResidual n k F t-bfOvertone n k F t) atTop (𝓝 0):=by
  apply squeeze_zero_norm';filter_upwards[eventually_gt_atTop (0:ℝ)] with t T;exact overtone_projection_error H n k T
  simpa using bfRemScale_zero.mul_const (bfHistoryMass F)
lemma bfUnit_pi_two:bfUnit (Real.pi/2)=I:=by unfold bfUnit;push_cast;rw[mul_comm I];exact Complex.exp_pi_div_two_mul_I
lemma bfUnit_neg (x:ℝ):bfUnit (-x)=conj (bfUnit x):=by simpa only[neg_neg] using (bfUnit_negconj (-x)).symm
lemma bfUnit_neg_pi_two:bfUnit (-(Real.pi/2))= -I:=by rw[bfUnit_neg,bfUnit_pi_two];exact Complex.conj_I
def bfQuarter (k:ℝ):ℝ:=Real.pi/(2*k)
lemma bf_quarter_phase {k:ℝ}(K:k≠0):k*bfQuarter k=Real.pi/2:=by unfold bfQuarter;field_simp
lemma bfPair_quarter {k:ℝ}(K:k≠0)(A B:ℂ)(t:ℝ):
    bfTravellingPair k A B (t+bfQuarter k)=I*(bfUnit (k*t)*A-bfUnit (-(k*t))*B):=by
  rw[bfTravellingPair,mul_add,bf_quarter_phase K,neg_add,bfUnit_add,bfUnit_add,bfUnit_pi_two,bfUnit_neg_pi_two];ring
lemma bfPair_split {k:ℝ}(K:k≠0)(A B:ℂ)(t:ℝ):
    bfTravellingPair k A B t-I*bfTravellingPair k A B (t+bfQuarter k)=2*(bfUnit (k*t)*A) ∧
    bfTravellingPair k A B t+I*bfTravellingPair k A B (t+bfQuarter k)=2*(bfUnit (-(k*t))*B):=by
  rw[bfPair_quarter K,bfTravellingPair];constructor
  · linear_combination -(bfUnit (k*t)*A-bfUnit (-(k*t))*B)*Complex.I_sq
  · linear_combination (bfUnit (k*t)*A-bfUnit (-(k*t))*B)*Complex.I_sq
lemma bfPair_nonvanishing {k:ℝ}(K:k≠0){A B:ℂ}(P:Tendsto (bfTravellingPair k A B) atTop (𝓝 0)):A=0 ∧ B=0:=by
  have Q:Tendsto (fun t:ℝ=>bfTravellingPair k A B (t+bfQuarter k)) atTop (𝓝 0):=P.comp (tendsto_atTop_add_const_right atTop _ tendsto_id)
  have Z:Tendsto (fun t:ℝ=>I*bfTravellingPair k A B (t+bfQuarter k)) atTop (𝓝 0):=by simpa using Q.const_mul I
  have U:=P.sub Z;have V:=P.add Z
  have TA:Tendsto (fun _:ℝ=>2*‖A‖) atTop (𝓝 0):=by
    apply (show Tendsto (fun t:ℝ=>‖bfTravellingPair k A B t-I*bfTravellingPair k A B (t+bfQuarter k)‖) atTop (𝓝 0) by simpa [Pi.sub_def] using U.norm).congr'
    exact Eventually.of_forall fun t=>by change ‖bfTravellingPair k A B t-I*bfTravellingPair k A B (t+bfQuarter k)‖=2*‖A‖;rw[(bfPair_split K A B t).1,norm_mul,norm_mul,bfUnit_norm];simp
  have TB:Tendsto (fun _:ℝ=>2*‖B‖) atTop (𝓝 0):=by
    apply (show Tendsto (fun t:ℝ=>‖bfTravellingPair k A B t+I*bfTravellingPair k A B (t+bfQuarter k)‖) atTop (𝓝 0) by simpa [Pi.add_def] using V.norm).congr'
    exact Eventually.of_forall fun t=>by change ‖bfTravellingPair k A B t+I*bfTravellingPair k A B (t+bfQuarter k)‖=2*‖B‖;rw[(bfPair_split K A B t).2,norm_mul,norm_mul,bfUnit_norm];simp
  have a:2*‖A‖=0:=tendsto_nhds_unique tendsto_const_nhds TA
  have b:2*‖B‖=0:=tendsto_nhds_unique tendsto_const_nhds TB
  constructor <;> apply norm_eq_zero.mp <;> linarith
#print axioms overtone_projection_error
#print axioms bfPair_nonvanishing
end
end AdS4CFT3.Scalar.Thermal
