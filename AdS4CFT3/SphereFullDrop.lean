import AdS4CFT3.SphereHalfResolvent
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! The actual finite-subtraction determinants converge, not just their
derivatives. A uniform 1/(k+1)² majorant controls the entire mass window
including the removable resonance ν=1/2. The resulting one-loop F drop is
strictly positive at every admissible mass. -/
namespace AdS4CFT3.Scalar.SphereFlow
open Real MeasureTheory Set Filter
open scoped Topology BigOperators
noncomputable section

private def majorK (k:ℕ):ℝ:=1/((k:ℝ)+1)^2
private def massBound:ℝ:=1+∑'k:ℕ,majorK k

private theorem majorK_sum:Summable majorK:=by
  have H:Summable (fun k:ℕ=>1/(k:ℝ)^2):=Real.summable_one_div_nat_pow.mpr (by decide)
  apply ((summable_nat_add_iff 1).mpr H).congr;intro n;simp[majorK]

private theorem denomBound {t:ℝ}(ht:t∈Icc 0 1)(k:ℕ):
    ((k:ℝ)+1)^2≤(halfLevel k)^2-t^2:=by
  unfold halfLevel
  nlinarith[mul_nonneg (sub_nonneg.mpr ht.2) (show 0≤1+t by linarith[ht.1]),Nat.cast_nonneg (α:=ℝ) k]

private theorem rem_bound {t:ℝ}(ht:t∈Icc 0 1)(k:ℕ):|remSlope (halfLevel k) t|≤majorK k:=by
  have T:t^2≤1:=by nlinarith[mul_nonneg (sub_nonneg.mpr ht.2) (show 0≤1+t by linarith[ht.1])]
  have Z:=denomBound ht k
  have K:0<((k:ℝ)+1)^2:=by positivity
  have D:0<3*((halfLevel k)^2-t^2):=by linarith
  have N:|t^2*(1/4-t^2)|≤1:=by
    rw[abs_mul,abs_of_nonneg (sq_nonneg _)]
    have U:|1/4-t^2|≤1:=abs_le.mpr ⟨by linarith,by linarith[sq_nonneg t]⟩
    exact (mul_le_mul T U (abs_nonneg _) (by norm_num)).trans_eq (one_mul 1)
  unfold remSlope majorK;rw[abs_div,abs_of_pos D]
  exact (div_le_div_of_nonneg_right N D.le).trans (one_div_le_one_div_of_le K (by linarith))

theorem finiteSlope_uniform (m:ℕ){t:ℝ}(ht:t∈Icc 0 1):|finiteSlope m t|≤massBound:=by
  have T:t^2≤1:=by nlinarith[mul_nonneg (sub_nonneg.mpr ht.2) (show 0≤1+t by linarith[ht.1])]
  have M:∀k:ℕ,0≤majorK k:=fun k=>by unfold majorK;positivity
  have J:(∑k∈Finset.range m,|remSlope (halfLevel k) t|)≤∑'k:ℕ,majorK k:=(Finset.sum_le_sum (fun k _=>rem_bound ht k)).trans (majorK_sum.sum_le_tsum (Finset.range m) (fun k _=>M k))
  unfold massBound finiteSlope
  exact (abs_add_le ..).trans (add_le_add (by rw[abs_of_nonneg (by positivity : 0≤t^2/3)];linarith) ((Finset.abs_sum_le_sum_abs ..).trans J))

private theorem finiteSlope_meas (m:ℕ):Measurable (finiteSlope m):=by unfold finiteSlope remSlope;fun_prop
private theorem finiteSlope_cont (m:ℕ):ContinuousOn (finiteSlope m) (Icc 0 1):=by
  unfold finiteSlope
  apply (show ContinuousOn (fun t:ℝ=>t^2/3) (Icc 0 1) by fun_prop).add
  apply continuousOn_finsetSum;intro k _
  have N:Continuous (fun x:ℝ=>x^2*(1/4-x^2)):=by fun_prop
  have J:Continuous (fun x:ℝ=>3*(halfLevel k^2-x^2)):=by fun_prop
  apply N.continuousOn.div J.continuousOn
  intro x hx
  have D:=denomBound hx k;have P:0<((k:ℝ)+1)^2:=by positivity
  exact (show 0<3*(halfLevel k^2-x^2) by linarith).ne' 

theorem detCutoff_fundamental {s:ℝ}(hs:0≤s)(hS:s<1)(m:ℕ):
    detCutoff m s=∫t in 0..s,finiteSlope m t:=by
  have I:IntervalIntegrable (finiteSlope m) volume 0 s:=by
    apply ContinuousOn.intervalIntegrable
    rw[uIcc_of_le hs];exact (finiteSlope_cont m).mono (Icc_subset_Icc le_rfl hS.le)
  have H:=intervalIntegral.integral_eq_sub_of_hasDerivAt (f:=detCutoff m) (f':=finiteSlope m) (a:=0) (b:=s)
    (fun x hx=>detCutoff_deriv (show x∈Ioo (-1:ℝ) 1 by rw[uIcc_of_le hs] at hx;exact ⟨by linarith[hx.1],lt_of_le_of_lt hx.2 hS⟩) m) I
  simpa only[detCutoff_zero,sub_zero] using H.symm

theorem dropDensity_meas:Measurable dropDensity:=by unfold dropDensity;apply Measurable.ite _ measurable_const (by simp only[tan_eq_sin_div_cos];fun_prop);exact measurableSet_singleton _
theorem dropDensity_integrable {a b:ℝ}(ha:0≤a)(hb:b<1)(hab:a≤b):IntervalIntegrable dropDensity volume a b:=by
  rw[intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
  apply (integrableOn_const (μ:=volume) (C:=massBound) measure_Ioc_lt_top.ne).mono' dropDensity_meas.aestronglyMeasurable
  filter_upwards[ae_restrict_mem (μ:=volume) (measurableSet_Ioc (a:=a) (b:=b))] with x hx
  have X:0≤x:=ha.trans hx.1.le;have Y:x<1:=lt_of_le_of_lt hx.2 hb
  exact le_of_tendsto ((finiteSlope_limit X Y).norm) (Eventually.of_forall (fun m=>finiteSlope_uniform m ⟨X,Y.le⟩))

/-- F_UV−F_IR, positive convention, for a single real scalar. The matched
scheme removes the cutoff edge and the two polynomial divergences of the explicit
angular trace. Equality to a particular arbitrary renormalization scheme is
not assumed. -/
def fullFDrop (s:ℝ):ℝ:=∫t in 0..s,dropDensity t

theorem full_F_drop {s:ℝ}(hs:0≤s)(hS:s<1):Tendsto (fun m=>detCutoff m s) atTop (𝓝 (fullFDrop s)):=by
  simp_rw[detCutoff_fundamental hs hS]
  apply intervalIntegral.tendsto_integral_filter_of_dominated_convergence (F:=finiteSlope) (fun _=>massBound)
  · exact Eventually.of_forall fun m=>(finiteSlope_meas m).aestronglyMeasurable
  · filter_upwards with m;filter_upwards with x hx;rw[uIoc_of_le hs] at hx
    exact finiteSlope_uniform m ⟨hx.1.le,hx.2.trans hS.le⟩
  · exact intervalIntegrable_const
  · filter_upwards with x hx;rw[uIoc_of_le hs] at hx;exact finiteSlope_limit hx.1.le (lt_of_le_of_lt hx.2 hS)

theorem full_F_drop_positive {s:ℝ}(hs:0<s)(hS:s<1):0<fullFDrop s:=by
  apply intervalIntegral.intervalIntegral_pos_of_pos_on (dropDensity_integrable le_rfl hS hs.le) _ hs
  exact fun t ht=>dropDensity_pos ht.1 (ht.2.trans hS)

theorem full_F_drop_strict {a b:ℝ}(ha:0≤a)(hab:a<b)(hb:b<1):fullFDrop a<fullFDrop b:=by
  have A:=dropDensity_integrable (a:=0) le_rfl (hab.trans hb) ha
  have B:=dropDensity_integrable ha hb hab.le
  have H:=intervalIntegral.integral_add_adjacent_intervals A B
  have P:=intervalIntegral.intervalIntegral_pos_of_pos_on B (fun t ht=>dropDensity_pos (ha.trans_lt ht.1) (ht.2.trans hb)) hab
  unfold fullFDrop;linarith

#print axioms full_F_drop
#print axioms full_F_drop_positive
#print axioms full_F_drop_strict
end
end AdS4CFT3.Scalar.SphereFlow
