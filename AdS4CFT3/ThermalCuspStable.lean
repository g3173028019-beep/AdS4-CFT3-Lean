import AdS4CFT3.ThermalCuspLimit
import AdS4CFT3.ThermalIndexOnset

/-! The stable side of the Euclidean Robin determinant has a genuine
subtracted real cusp for *every* fixed positive momentum window. Its
coefficient has the same magnitude as the independently derived
principal-branch phase on the unstable side. -/
namespace AdS4CFT3.Scalar.Thermal
open Complex Real Filter Set MeasureTheory
open scoped Topology
noncomputable section

def staticGap (s k:ℝ):ℝ:=criticalRobin s-euclidRobin s k 0
def gapInv (s k:ℝ):ℝ:=k^2/staticGap s k
def weightQuot (k:ℝ):ℝ:=plWeight k/k^2
def stableInt (s δ:ℝ)(n:ℤ)(k:ℝ):ℝ:=plWeight k*(Real.log (thermalHess s (criticalRobin s+δ) n k/thermalHess s (criticalRobin s) n k)-δ/thermalHess s (criticalRobin s) n k)
def stableMode (s b δ:ℝ)(n:ℤ):ℝ:=1/(4*Real.pi)*∫k in Ioo (0:ℝ) b,stableInt s δ n k
lemma staticGap_pos {s k:ℝ}(S:0<s)(U:s<1)(K:0<k):0<staticGap s k:=
  sub_pos.mpr (((momentum_strict S U (le_refl 0)) (show (0:ℝ)≤0 from le_refl _) K.le K).trans_eq (euclid_edge _ _))
lemma gapInv_germ {s:ℝ}(S:0<s)(U:s<1):Tendsto (gapInv s) (𝓝[>](0:ℝ)) (𝓝 ((-staticBend s)⁻¹)):=by
  have H:=parabolic_transfer S U 0;simp only[zero_mul,sub_zero] at H
  have V:𝓝[>](0:ℝ)≤𝓝[≠](0:ℝ):=nhdsWithin_mono _ (fun z Z=>(show 0<z from Z).ne')
  apply (((H.mono_left V).neg).inv₀ (neg_ne_zero.mpr (staticBend_neg S U).ne)).congr
  intro k;change (-((euclidRobin s k 0-criticalRobin s)/k^2))⁻¹=_;unfold gapInv staticGap;rw[←neg_div,neg_sub,inv_div]
lemma bound_right_band {f:ℝ→ℝ}{a:ℝ}(F:ContinuousOn f (Ioi 0))(L:Tendsto f (𝓝[>]0) (𝓝 a))(b:ℝ):
    ∃M:ℝ,0≤M ∧ ∀k∈Ioo (0:ℝ) b,|f k|≤M:=by
  have V:=L.abs.eventually_lt_const (show |a| < |a|+1 by linarith)
  obtain ⟨d,D,H⟩:=(mem_nhdsGT_iff_exists_Ioo_subset' (show (0:ℝ)<1 from zero_lt_one)).mp V
  have J:ContinuousOn f (Icc d b):=F.mono (fun k K=>(show 0<d from D).trans_le K.1)
  obtain ⟨C,E⟩:=isCompact_Icc.exists_bound_of_continuousOn J
  refine ⟨max (|a|+1) C,(show 0≤|a|+1 by positivity).trans (le_max_left _ _),?_⟩;intro k K
  by_cases P:k<d
  · exact (H ⟨K.1,P⟩).le.trans (le_max_left _ _)
  · exact (E k ⟨le_of_not_gt P,K.2.le⟩).trans (le_max_right _ _)
lemma cusp_inputs {s:ℝ}(S:0<s)(U:s<1)(b:ℝ):
    Measurable weightQuot ∧ Measurable (gapInv s) ∧ ∃M h:ℝ,0≤M ∧ 0≤h ∧
    ∀k∈Ioo (0:ℝ) b,|weightQuot k|≤M ∧ 0≤gapInv s k ∧ gapInv s k≤h:=by
  have C:Continuous (fun k=>euclidRobin s k 0):=continuous_iff_continuousAt.mpr (fun k=>euclid_xi_cont S U k (le_refl 0))
  have J:Continuous (staticGap s):=continuous_const.sub C
  have F:ContinuousOn (gapInv s) (Ioi 0):=(continuous_id.pow 2).continuousOn.div J.continuousOn (fun k K=>(staticGap_pos S U K).ne')
  have W:ContinuousOn weightQuot (Ioi 0):=plWeight_cont.continuousOn.div (continuous_id.pow 2).continuousOn (fun k K=>pow_ne_zero _ (show 0<k from K).ne')
  obtain ⟨M,M0,P⟩:=bound_right_band W plWeight_quadratic b
  obtain ⟨h,H,Q⟩:=bound_right_band F (gapInv_germ S U) b
  refine ⟨plWeight_cont.measurable.div (measurable_id.pow_const 2),(measurable_id.pow_const 2).div J.measurable,M,h,M0,H,?_⟩
  intro k K;exact ⟨P k K,div_nonneg (sq_nonneg _) (staticGap_pos S U K.1).le,(le_abs_self _).trans (Q k K)⟩
lemma static_mode_cusp {s:ℝ}(S:0<s)(U:s<1)(b δ:ℝ):stableMode s b δ 0=1/(4*Real.pi)*cuspCut weightQuot (gapInv s) b δ:=by
  unfold stableMode cuspCut;congr 1;apply setIntegral_congr_fun measurableSet_Ioo;intro k K;dsimp only
  have X:=staticGap_pos S U K.1;have KP:k≠0:=K.1.ne'
  have E:thermalHess s (criticalRobin s) 0 k=staticGap s k:=by simp only[thermalHess,Int.cast_zero,abs_zero,staticGap]
  have F:thermalHess s (criticalRobin s+δ) 0 k=staticGap s k+δ:=by simp only[thermalHess,Int.cast_zero,abs_zero,staticGap];ring
  rw[stableInt,E,F,cuspK,weightQuot,gapInv,show δ*(k^2/staticGap s k)/k^2=δ/staticGap s k by field_simp[X.ne',KP],show (staticGap s k+δ)/staticGap s k=1+δ/staticGap s k by field_simp[X.ne']]
  field_simp[KP] <;> ring
theorem stable_zero_cusp {s b:ℝ}(S:0<s)(U:s<1)(B:0<b):
    Tendsto (fun δ:ℝ=>stableMode s b δ 0/δ^(3/2:ℝ)) (𝓝[>]0) (𝓝 (-indexAmplitude s)):=by
  obtain ⟨LM,FM,M,h,M0,H0,E⟩:=cusp_inputs S U b
  have J:=cusp_band LM FM B (inv_pos.mpr (neg_pos.mpr (staticBend_neg S U))) M0 H0 E plWeight_quadratic (gapInv_germ S U)
  have X:0< -staticBend s:=neg_pos.mpr (staticBend_neg S U)
  have Q:=J.const_mul (1/(4*Real.pi))
  have C:1/(4*Real.pi)*(1/2*(-(-staticBend s)⁻¹*Real.sqrt ((-staticBend s)⁻¹)*Real.pi/3))= -indexAmplitude s:=by
    rw[Real.sqrt_inv,indexAmplitude,←sqrt_cube X.le,←Real.sq_sqrt X.le];simp only[Real.sqrt_sq (Real.sqrt_nonneg _)];field_simp[(Real.sqrt_pos.mpr X).ne',Real.pi_ne_zero] <;> ring
  rw[C] at Q;apply Q.congr;intro δ;change 1/(4*Real.pi)*(cuspCut weightQuot (gapInv s) b δ/δ^(3/2:ℝ))=_
  rw[static_mode_cusp S U];ring
#print axioms stable_zero_cusp
end
end AdS4CFT3.Scalar.Thermal
