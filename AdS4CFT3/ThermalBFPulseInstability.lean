import AdS4CFT3.ThermalBFPulseUnique
import AdS4CFT3.ThermalBFRingdown

/-! Mathematical one-tower reconstruction is *not* uniformly stable.
Explicit unit-L¹ pulses translated far into the past suppress every mode
and every late-time response simultaneously, with exponential bounds. -/
namespace AdS4CFT3.Scalar.Thermal
open Real Complex Filter Set MeasureTheory
open scoped Topology
noncomputable section

def bfFarPulse (R:ℝ):ℝ→ℂ:=(Ioc R (R+1)).indicator (fun _=>1)
lemma bfFar_int (R:ℝ):IntegrableOn (bfFarPulse R) (Ici 0):=by
  apply Integrable.integrableOn
  rw[bfFarPulse,integrable_indicator_iff measurableSet_Ioc]
  exact (continuousOn_const.integrableOn_Icc (μ:=volume)).mono_set Ioc_subset_Icc_self
lemma bfFar_mass {R:ℝ}(P:0≤R):bfHistoryMass (bfFarPulse R)=1:=by
  have E(u:ℝ):‖bfFarPulse R u‖=(Ioc R (R+1)).indicator (fun _:ℝ=>(1:ℝ)) u:=by by_cases U:u∈Ioc R (R+1) <;> simp [bfFarPulse,U]
  unfold bfHistoryMass;simp_rw[E];rw[integral_indicator measurableSet_Ioc,Measure.restrict_restrict_of_subset (show Ioc R (R+1)⊆Ici 0 from fun _ U=>P.trans U.1.le),setIntegral_const,Real.volume_real_Ioc_of_le (by linarith:R≤R+1),smul_eq_mul];ring
lemma bfFar_modes {R:ℝ}(P:0≤R)(k:ℝ)(n:ℕ):‖bfHistoryMode n k (bfFarPulse R)‖≤Real.exp (-R):=by
  rw[←mul_one (Real.exp (-R)),←bfFar_mass P,bfHistoryMass,←integral_const_mul]
  apply norm_integral_le_of_norm_le ((bfFar_int R).norm.const_mul _);filter_upwards with u
  rw[norm_mul];by_cases K:u∈Ioc R (R+1)
  · apply mul_le_mul_of_nonneg_right _ (norm_nonneg _);rw[bfRate_norm];apply Real.exp_le_exp.mpr;nlinarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) n) (P.trans K.1.le),K.1]
  · simp [bfFarPulse,K]
lemma bf_sinh_delay {R:ℝ}(P:0≤R)(t:ℝ):Real.exp R*Real.sinh t≤Real.sinh (t+R):=by
  have E:=mul_nonneg (Real.exp_pos (-t)).le (Real.sinh_nonneg_iff.mpr P)
  rw[←Real.cosh_sub_sinh] at E;rw[←Real.cosh_add_sinh,Real.sinh_add];nlinarith
lemma bfFar_record {R t:ℝ}(P:0≤R)(T:0<t)(k:ℝ):‖bfAfter k (bfFarPulse R) t‖≤Real.exp (-R)/Real.sinh t:=by
  rw[←mul_one (Real.exp (-R)/Real.sinh t),←bfFar_mass P,bfHistoryMass,←integral_const_mul]
  apply norm_integral_le_of_norm_le ((bfFar_int R).norm.const_mul _);filter_upwards with u
  rw[norm_mul];by_cases K:u∈Ioc R (R+1)
  · apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    have D:=bfImpulse_bound k (t:=t+R) (u:=u-R) (by linarith) (by linarith [K.1])
    rw[show t+R+(u-R)=t+u by ring] at D
    apply D.trans;rw[Real.exp_neg,←one_div (Real.exp R),div_div];exact one_div_le_one_div_of_le (mul_pos (Real.exp_pos _) (Real.sinh_pos_iff.mpr T)) (bf_sinh_delay P t)
  · simp [bfFarPulse,K]
/-- Even measuring *both* towers at *all* real momenta and *all* times
after a fixed τ>0 admits arbitrarily weak records of unit-size sources. -/
theorem no_uniform_pulse_reconstruction {τ ε:ℝ}(T:0<τ)(E:0<ε):
    ∃F:ℝ→ℂ,IntegrableOn F (Ici 0) ∧ bfHistoryMass F=1 ∧
      (∀n k,‖bfHistoryMode n k F‖<ε) ∧ ∀t≥τ,∀k,‖bfAfter k F t‖<ε:=by
  have A:=Real.tendsto_exp_neg_atTop_nhds_zero.eventually_lt_const E
  have B:=Real.tendsto_exp_neg_atTop_nhds_zero.eventually_lt_const (mul_pos E (Real.sinh_pos_iff.mpr T))
  obtain ⟨R,P,X,Y⟩:=((eventually_ge_atTop (0:ℝ)).and (A.and B)).exists
  refine ⟨bfFarPulse R,bfFar_int R,bfFar_mass P,fun n k=>(bfFar_modes P k n).trans_lt X,?_⟩
  intro t V k;apply (bfFar_record P (T.trans_le V) k).trans_lt;apply (div_lt_iff₀ (Real.sinh_pos_iff.mpr (T.trans_le V))).mpr
  exact Y.trans_le (mul_le_mul_of_nonneg_left (Real.sinh_le_sinh.mpr V) E.le)
#print axioms no_uniform_pulse_reconstruction
end
end AdS4CFT3.Scalar.Thermal
