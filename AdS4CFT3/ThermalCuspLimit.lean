import AdS4CFT3.ThermalCuspKernel
import AdS4CFT3.ThermalPacketWatson

/-! Endpoint scaling of the subtracted real Gaussian logarithm for an
arbitrary bounded measurable radial amplitude and quadratic inverse gap
having right boundary limits. -/
namespace AdS4CFT3.Scalar.Thermal
open Real Filter Set MeasureTheory
open scoped Topology
noncomputable section

def cuspCut (L F:ℝ→ℝ)(b δ:ℝ):ℝ:=∫k in Ioo (0:ℝ) b,L k*cuspK (δ*F k) k
def cuspRay (L F:ℝ→ℝ)(b v x:ℝ):ℝ:=if v*x∈Ioo (0:ℝ) b then L (v*x)*cuspK (F (v*x)) x else 0
lemma cusp_dilate (L F:ℝ→ℝ)(b:ℝ){v:ℝ}(V:0<v):
    cuspCut L F b (v^2)/v^3=∫x in Ioi (0:ℝ),cuspRay L F b v x:=by
  let G:=fun k:ℝ=>L k*cuspK (v^2*F k) k;let f:ℝ→ℝ:=(Ioo (0:ℝ) b).indicator G
  have E:(∫k in Ioi (0:ℝ),f k)=cuspCut L F b (v^2):=by unfold f;rw[setIntegral_indicator measurableSet_Ioo,inter_eq_right.mpr Ioo_subset_Ioi_self];rfl
  have J:=integral_comp_mul_left_Ioi' f 0 V;rw[mul_zero,E,smul_eq_mul] at J
  rw[←J,show v*(∫x in Ioi (0:ℝ),f (v*x))/v^3=(∫x in Ioi (0:ℝ),f (v*x))*(v^2)⁻¹ by field_simp[V.ne'] <;> ring,←integral_mul_const]
  apply setIntegral_congr_fun measurableSet_Ioi;intro x X;dsimp only;unfold cuspRay f
  by_cases P:v*x∈Ioo (0:ℝ) b
  · rw[if_pos P,Set.indicator_of_mem P];unfold G cuspK;rw[mul_pow,show v^2*F (v*x)/(v^2*x^2)=F (v*x)/x^2 by field_simp[V.ne',(show 0<x from X).ne']]
    field_simp[V.ne'] <;> ring
  · rw[if_neg P,Set.indicator_of_notMem P,zero_mul]
lemma cuspRay_meas {L F:ℝ→ℝ}(LM:Measurable L)(FM:Measurable F)(b v:ℝ):Measurable (cuspRay L F b v):=by
  have K:Measurable (fun x:ℝ=>v*x):=measurable_const.mul measurable_id
  unfold cuspRay;apply Measurable.ite (K measurableSet_Ioo) _ measurable_const
  apply (LM.comp K).mul;unfold cuspK;exact (measurable_id.pow_const 2).mul ((Real.measurable_log.comp (measurable_const.add ((FM.comp K).div (measurable_id.pow_const 2)))).sub ((FM.comp K).div (measurable_id.pow_const 2)))
lemma cusp_K_param {a x:ℝ}(A:0<a)(X:0<x):ContinuousAt (fun y:ℝ=>cuspK y x) a:=by unfold cuspK;fun_prop (disch:=positivity)
lemma cuspRay_limit {L F:ℝ→ℝ}{b l a x:ℝ}(B:0<b)(A:0<a)(X:0<x)(LL:Tendsto L (𝓝[>]0) (𝓝 l))(FF:Tendsto F (𝓝[>]0) (𝓝 a)):
    Tendsto (fun v=>cuspRay L F b v x) (𝓝[>]0) (𝓝 (l*cuspK a x)):=by
  have T:Tendsto (fun v:ℝ=>v*x) (𝓝[>]0) (𝓝[>]0):=tendsto_nhdsWithin_iff.mpr ⟨by simpa only[id_eq,zero_mul] using (tendsto_id.mono_left (nhdsWithin_le_nhds (a:=(0:ℝ)) (s:=Ioi 0))).mul_const x,by filter_upwards [self_mem_nhdsWithin] with v V using mul_pos V X⟩
  apply ((LL.comp T).mul ((cusp_K_param A X).tendsto.comp (FF.comp T))).congr';filter_upwards [T.eventually (Ioo_mem_nhdsGT B)] with v V
  exact (if_pos V).symm
lemma cuspRay_bound {L F:ℝ→ℝ}{b h M v x:ℝ}(M0:0≤M)(H0:0≤h)(X:0<x)
    (H:∀k∈Ioo (0:ℝ) b,|L k|≤M ∧ 0≤F k ∧ F k≤h):
    ‖cuspRay L F b v x‖≤(M*(h+h^2))*(1+x^2)⁻¹:=by
  by_cases K:v*x∈Ioo (0:ℝ) b
  · rw[cuspRay,if_pos K,norm_mul,Real.norm_eq_abs (L _),mul_assoc]
    exact mul_le_mul (H _ K).1 (cuspK_bound (H _ K).2.1 (H _ K).2.2 X) (norm_nonneg _) M0
  · rw[cuspRay,if_neg K,norm_zero];positivity
theorem cusp_band {L F:ℝ→ℝ}{b l a h M:ℝ}(LM:Measurable L)(FM:Measurable F)(B:0<b)(A:0<a)(M0:0≤M)(H0:0≤h)
    (H:∀k∈Ioo (0:ℝ) b,|L k|≤M ∧ 0≤F k ∧ F k≤h)(LL:Tendsto L (𝓝[>]0) (𝓝 l))(FF:Tendsto F (𝓝[>]0) (𝓝 a)):
    Tendsto (fun δ:ℝ=>cuspCut L F b δ/δ^(3/2:ℝ)) (𝓝[>]0) (𝓝 (l*(-a*Real.sqrt a*Real.pi/3))):=by
  have C:Tendsto (fun v:ℝ=>∫x in Ioi (0:ℝ),cuspRay L F b v x) (𝓝[>]0) (𝓝 (∫x in Ioi (0:ℝ),l*cuspK a x)):=by
    apply tendsto_integral_filter_of_dominated_convergence (fun x=>(M*(h+h^2))*(1+x^2)⁻¹)
    · exact Eventually.of_forall fun v=>(cuspRay_meas LM FM b v).aestronglyMeasurable
    · exact Eventually.of_forall fun v=>ae_restrict_mem measurableSet_Ioi |>.mono fun x X=>cuspRay_bound M0 H0 X H
    · exact integrable_inv_one_add_sq.integrableOn.const_mul _
    · exact ae_restrict_mem measurableSet_Ioi |>.mono fun x X=>cuspRay_limit B A X LL FF
  rw[integral_const_mul,cuspK_integral A] at C
  have S:Tendsto Real.sqrt (𝓝[>](0:ℝ)) (𝓝[>]0):=tendsto_nhdsWithin_iff.mpr ⟨by simpa only[Real.sqrt_zero] using Real.continuous_sqrt.continuousAt.continuousWithinAt.tendsto (s:=Ioi (0:ℝ)) (x:=0),by filter_upwards [self_mem_nhdsWithin] with z Z using Real.sqrt_pos.mpr Z⟩
  apply (C.comp S).congr';filter_upwards [self_mem_nhdsWithin] with z Z;have Z0:0<z:=Z
  change (∫x in Ioi (0:ℝ),cuspRay L F b (Real.sqrt z) x)=_
  rw[←cusp_dilate L F b (Real.sqrt_pos.mpr Z0),Real.sq_sqrt Z0.le,Real.sqrt_eq_rpow,←Real.rpow_mul_natCast Z0.le,show (1/2:ℝ)*(3:ℕ)=3/2 by norm_num]
#print axioms cusp_band
end
end AdS4CFT3.Scalar.Thermal
