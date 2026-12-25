import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic

/-! A finite-band, one-sided Gaussian endpoint estimate with only right
limits, a nondegenerate quadratic germ and Lebesgue measurability. No
smoothness of the spectral selector is assumed. -/
namespace AdS4CFT3.Scalar.Thermal
open Real Filter Set MeasureTheory
open scoped Topology
noncomputable section

def watsonCut (A D:ℝ→ℝ)(b t:ℝ):ℝ:=∫k in Ioo (0:ℝ) b,k^2*A k*Real.exp (-D k*k^2*t)
def watsonRay (A D:ℝ→ℝ)(b v x:ℝ):ℝ:=if x/v∈Ioo (0:ℝ) b then x^2*A (x/v)*Real.exp (-D (x/v)*x^2) else 0
def gaussianEdge (d:ℝ):ℝ:=d^(-(3/2:ℝ))*Real.sqrt Real.pi/4
lemma gaussianEdge_eq {d:ℝ}(D:0<d):
    (∫x in Ioi (0:ℝ),x^2*Real.exp (-d*x^2))=gaussianEdge d:=by
  have Q:=integral_rpow_mul_exp_neg_mul_rpow (p:=2) (q:=2) (by norm_num) (by norm_num) D
  have G:Real.Gamma ((2+1)/2)=(1/2)*Real.sqrt Real.pi:=by rw[show (2+1)/2=1/2+(1:ℝ) by norm_num,Real.Gamma_add_one (by norm_num),Real.Gamma_one_half_eq]
  simp only[Real.rpow_two] at Q;rw[Q,G,gaussianEdge];norm_num <;> ring
lemma watson_dilate (A D:ℝ→ℝ)(b:ℝ){v:ℝ}(V:0<v):
    v^3*watsonCut A D b (v^2)=∫x in Ioi (0:ℝ),watsonRay A D b v x:=by
  let F:=fun k:ℝ=>k^2*A k*Real.exp (-D k*k^2*v^2)
  let f:ℝ→ℝ:=(Ioo (0:ℝ) b).indicator F
  have P:(∫k in Ioi (0:ℝ),f k)=watsonCut A D b (v^2):=by
    unfold f;rw[setIntegral_indicator measurableSet_Ioo,inter_eq_right.mpr Ioo_subset_Ioi_self];rfl
  have E:=integral_comp_mul_left_Ioi' f 0 (inv_pos.mpr V)
  rw[mul_zero,P,smul_eq_mul] at E
  rw[←E,show v^3*(v⁻¹*∫x in Ioi (0:ℝ),f (v⁻¹*x))=v^2*(∫x in Ioi (0:ℝ),f (v⁻¹*x)) by field_simp[V.ne'] <;> ring,←integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioi;intro x _
  dsimp only;rw[←div_eq_inv_mul];unfold watsonRay f
  by_cases X:x/v∈Ioo (0:ℝ) b
  · rw[if_pos X,Set.indicator_of_mem X];unfold F
    have H:(x/v)^2*v^2=x^2:=by field_simp[V.ne']
    rw[show -D (x/v)*(x/v)^2*v^2= -D (x/v)*x^2 by rw[←H];ring]
    field_simp[V.ne'] <;> ring
  · rw[if_neg X,Set.indicator_of_notMem X,mul_zero]
lemma watsonRay_meas {A D:ℝ→ℝ}(AM:Measurable A)(DM:Measurable D)(b v:ℝ):Measurable (watsonRay A D b v):=by
  let F:=fun x:ℝ=>x/v;have FM:Measurable F:=measurable_id.div_const _
  unfold watsonRay;apply Measurable.ite (FM measurableSet_Ioo) _ measurable_const
  exact ((measurable_id.pow_const 2).mul (AM.comp FM)).mul (Real.continuous_exp.measurable.comp ((DM.comp FM).neg.mul (measurable_id.pow_const 2)))
lemma watsonRay_major {A D:ℝ→ℝ}{b c M v x:ℝ}(M0:0≤M)
    (H:∀k∈Ioo (0:ℝ) b,|A k|≤M ∧ c≤D k):
    ‖watsonRay A D b v x‖≤M*(x^2*Real.exp (-c*x^2)):=by
  by_cases K:x/v∈Ioo (0:ℝ) b
  · rw[watsonRay,if_pos K,Real.norm_eq_abs,abs_mul,abs_mul,abs_of_nonneg (sq_nonneg x),abs_of_pos (Real.exp_pos _)]
    rw[show M*(x^2*Real.exp (-c*x^2))=x^2*M*Real.exp (-c*x^2) by ring]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (H _ K).1 (sq_nonneg x)) (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg (H _ K).2) (sq_nonneg x))) (Real.exp_pos _).le (mul_nonneg (sq_nonneg _) M0)
  · rw[watsonRay,if_neg K,norm_zero];positivity
lemma watsonRay_limit {A D:ℝ→ℝ}{a d b x:ℝ}(B:0<b)(X:0<x)
    (AA:Tendsto A (𝓝[>]0) (𝓝 a))(DD:Tendsto D (𝓝[>]0) (𝓝 d)):
    Tendsto (fun v=>watsonRay A D b v x) atTop (𝓝 (x^2*a*Real.exp (-d*x^2))):=by
  have To:Tendsto (fun v:ℝ=>x/v) atTop (𝓝 0):=tendsto_id.const_div_atTop x
  have T:Tendsto (fun v:ℝ=>x/v) atTop (𝓝[>]0):=tendsto_nhdsWithin_iff.mpr ⟨To,(eventually_gt_atTop (0:ℝ)).mono fun _ V=>div_pos X V⟩
  have H:=((AA.comp T).const_mul (x^2)).mul (Real.continuous_exp.continuousAt.tendsto.comp (((DD.comp T).neg).mul_const (x^2)))
  apply H.congr';filter_upwards [T.eventually (Ioo_mem_nhdsGT B)] with v V;exact (if_pos V).symm

theorem watson_band {A D:ℝ→ℝ}{a d b c M:ℝ}(AM:Measurable A)(DM:Measurable D)(B:0<b)(C:0<c)(D0:0<d)(M0:0≤M)
    (H:∀k∈Ioo (0:ℝ) b,|A k|≤M ∧ c≤D k)(AA:Tendsto A (𝓝[>]0) (𝓝 a))(DD:Tendsto D (𝓝[>]0) (𝓝 d)):
    Tendsto (fun t:ℝ=>t^(3/2:ℝ)*watsonCut A D b t) atTop (𝓝 (a*gaussianEdge d)):=by
  have R:Tendsto (fun v:ℝ=>∫x in Ioi (0:ℝ),watsonRay A D b v x) atTop (𝓝 (∫x in Ioi (0:ℝ),x^2*a*Real.exp (-d*x^2))):=by
    apply tendsto_integral_filter_of_dominated_convergence (fun x=>M*(x^2*Real.exp (-c*x^2)))
    · exact Eventually.of_forall fun v=>(watsonRay_meas AM DM b v).aestronglyMeasurable
    · exact Eventually.of_forall fun v=>Eventually.of_forall fun x=>watsonRay_major M0 H
    · simpa only[Real.rpow_two] using (integrableOn_rpow_mul_exp_neg_mul_sq (s:=2) C (by norm_num)).const_mul M
    · exact ae_restrict_mem measurableSet_Ioi |>.mono fun x X=>watsonRay_limit B X AA DD
  have E:(∫x in Ioi (0:ℝ),x^2*a*Real.exp (-d*x^2))=a*gaussianEdge d:=by
    rw[←gaussianEdge_eq D0,←integral_const_mul];apply setIntegral_congr_fun measurableSet_Ioi;intro x _;ring
  rw[E] at R
  apply (R.comp Real.tendsto_sqrt_atTop).congr';filter_upwards [eventually_gt_atTop (0:ℝ)] with t T
  change (∫x in Ioi (0:ℝ),watsonRay A D b (Real.sqrt t) x)=_
  rw[←watson_dilate A D b (Real.sqrt_pos.mpr T),Real.sq_sqrt T.le,Real.sqrt_eq_rpow,←Real.rpow_mul_natCast T.le,show (1/2:ℝ)*(3:ℕ)=3/2 by norm_num]
#print axioms watson_band
end
end AdS4CFT3.Scalar.Thermal
