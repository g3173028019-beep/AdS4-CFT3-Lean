import AdS4CFT3.ThermalQuotientCanonicalFreeEnergy
import Mathlib.Analysis.Calculus.ImplicitFunction.ProdDomain

/-! Primitive and horizon-tail-average kernels of singular but integrable BF
weights, as actual bounded linear maps on the full closed exterior. -/
namespace AdS4CFT3.Scalar.Thermal
open Real Filter Set MeasureTheory
open scoped Topology Interval
noncomputable section

structure QKernelWeight (w:ℝ→ℝ):Prop where
  finite:IntervalIntegrable w volume 0 1
  inner:ContinuousOn w (Ioc 0 1)
lemma QKernelWeight.abs {w:ℝ→ℝ}(W:QKernelWeight w):QKernelWeight (fun u=>|w u|):=⟨by simpa only[Real.norm_eq_abs] using W.finite.norm,W.inner.abs⟩
lemma QKernelWeight.mulP {w:ℝ→ℝ}(W:QKernelWeight w)(h:QProfile):QKernelWeight (fun u=>w u*qEvaluate h u):=
  ⟨W.finite.mul_continuousOn (qEvaluate_cont h).continuousOn,W.inner.mul (qEvaluate_cont h).continuousOn⟩
lemma qKernel_restrict {w:ℝ→ℝ}(W:QKernelWeight w){l r:ℝ}(L:0≤l)(B:l≤r)(R:r≤1):IntervalIntegrable w volume l r:=by apply W.finite.mono_set;rw[uIcc_of_le B,uIcc_of_le zero_le_one];exact Icc_subset_Icc L R
def qPrimK (w:ℝ→ℝ)(u:ℝ):ℝ:=∫x in (0:ℝ)..u,w x
def qAvgK (w:ℝ→ℝ)(u:ℝ):ℝ:=if u=1 then w 1 else (∫x in u..1,w x)/(1-u)
lemma qPrimK_cont {w:ℝ→ℝ}(W:QKernelWeight w):ContinuousOn (qPrimK w) (Icc 0 1):=by unfold qPrimK;simpa only[uIcc_of_le zero_le_one] using intervalIntegral.continuousOn_primitive_interval' W.finite (left_mem_uIcc (a:=(0:ℝ)) (b:=1))
lemma qAvgK_cont {w:ℝ→ℝ}(W:QKernelWeight w):ContinuousOn (qAvgK w) (Icc 0 1):=by
  intro u U;by_cases E:u=1
  · subst u;have V:ContinuousWithinAt (qAvgK w) (Iio 1) 1:=by
      rw[ContinuousWithinAt,show qAvgK w 1=w 1 by simp[qAvgK] ];apply (qLocalTail_endpoint W.inner).congr';filter_upwards[self_mem_nhdsWithin] with x X;simp[qAvgK,(show x<1 from X).ne]
    exact (continuousWithinAt_Iio_iff_Iic.mp V).mono Icc_subset_Iic_self
  · have T:ContinuousOn (fun u=>∫x in u..1,w x) (Icc 0 1):=by
      have K:ContinuousOn (fun u=>∫x in (1:ℝ)..u,w x) (Icc 0 1):=by simpa only[uIcc_of_le zero_le_one] using intervalIntegral.continuousOn_primitive_interval' W.finite (right_mem_uIcc (a:=(0:ℝ)) (b:=1))
      exact K.neg.congr fun x _=>intervalIntegral.integral_symm 1 x
    have F:ContinuousWithinAt (fun x=>(∫z in x..1,w z)/(1-x)) (Icc 0 1) u:=(T u U).div ((continuousWithinAt_const (b:=(1:ℝ))).sub continuousWithinAt_id) (sub_ne_zero.mpr (Ne.symm E))
    apply F.congr_of_eventuallyEq _ (by simp[qAvgK,E]);filter_upwards[mem_nhdsWithin_of_mem_nhds (isOpen_ne.mem_nhds E)] with x X;simp[qAvgK,X]
lemma qEvalK_bound (h:QProfile)(x:ℝ):|qEvaluate h x|≤‖h‖:=h.norm_coe_le_norm ⟨qClamp x,qClamp_mem x⟩
lemma qIntK_bound {w:ℝ→ℝ}(W:QKernelWeight w)(h:QProfile){l r:ℝ}(L:0≤l)(B:l≤r)(R:r≤1):
    |∫x in l..r,w x*qEvaluate h x|≤(∫x in l..r,|w x|)*‖h‖:=by
  rw[←intervalIntegral.integral_mul_const]
  apply (intervalIntegral.abs_integral_le_integral_abs B).trans
  have K:IntervalIntegrable (fun x=>|w x*qEvaluate h x|) volume l r:=by simpa only[Real.norm_eq_abs] using (qKernel_restrict (W.mulP h) L B R).norm
  apply intervalIntegral.integral_mono_on B K ((qKernel_restrict W.abs L B R).mul_const _)
  intro x _;rw[abs_mul];exact mul_le_mul_of_nonneg_left (qEvalK_bound h x) (abs_nonneg _)
def qKernelValue (tail:Bool)(w:ℝ→ℝ):ℝ→ℝ:=if tail then qAvgK w else qPrimK w
lemma qKernelValue_cont (b:Bool){w:ℝ→ℝ}(W:QKernelWeight w):ContinuousOn (qKernelValue b w) (Icc 0 1):=by cases b <;> first | exact qPrimK_cont W | exact qAvgK_cont W
def qWeightProfile (b:Bool)(w:ℝ→ℝ)(W:QKernelWeight w):QProfile:=⟨fun u=>qKernelValue b w u,(qKernelValue_cont b W).restrict⟩
lemma qKernelValue_bound (b:Bool){w:ℝ→ℝ}(W:QKernelWeight w)(h:QProfile)(u:QInterval):
    |qKernelValue b (fun x=>w x*qEvaluate h x) u|≤|qKernelValue b (fun x=>|w x|) u| *‖h‖:=by
  cases b
  · exact (qIntK_bound W h (le_refl _) u.2.1 u.2.2).trans (mul_le_mul_of_nonneg_right (le_abs_self _) (norm_nonneg _))
  · change |qAvgK _ _|≤|qAvgK _ _| *_;by_cases E:(u:ℝ)=1
    · simpa[qAvgK,E,abs_mul] using mul_le_mul_of_nonneg_left (qEvalK_bound h 1) (abs_nonneg (w 1))
    · have D:0<1-(u:ℝ):=sub_pos.mpr (lt_of_le_of_ne u.2.2 E)
      rw[qAvgK,if_neg E,qAvgK,if_neg E,abs_div,abs_div,abs_of_pos D];apply (div_le_iff₀ D).mpr
      calc _≤(∫x in (u:ℝ)..1,|w x|)*‖h‖:=qIntK_bound W h u.2.1 u.2.2 (le_refl _)
           _≤abs (∫x in (u:ℝ)..1,abs (w x)) *‖h‖:=mul_le_mul_of_nonneg_right (le_abs_self _) (norm_nonneg _)
           _=_:=by field_simp[D.ne']
lemma qKernelValue_lin (b:Bool){w v:ℝ→ℝ}(W:QKernelWeight w)(V:QKernelWeight v)(c d:ℝ)(u:QInterval):
    qKernelValue b (fun x=>c*w x+d*v x) u=c*qKernelValue b w u+d*qKernelValue b v u:=by
  have I(l r:ℝ)(L:0≤l)(B:l≤r)(R:r≤1):(∫x in l..r,c*w x+d*v x)=c*(∫x in l..r,w x)+d*(∫x in l..r,v x):=by rw[intervalIntegral.integral_add ((qKernel_restrict W L B R).const_mul _) ((qKernel_restrict V L B R).const_mul _),intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul]
  cases b
  · exact I 0 u (le_refl _) u.2.1 u.2.2
  · change qAvgK _ _=c*qAvgK _ _+d*qAvgK _ _;by_cases E:(u:ℝ)=1
    · simp[qAvgK,E]
    · simp only[qAvgK,if_neg E,I u 1 u.2.1 u.2.2 (le_refl _)];ring
def qKernelLinear (b:Bool)(w:ℝ→ℝ)(W:QKernelWeight w):QProfile→ₗ[ℝ]QProfile where
  toFun h:=qWeightProfile b _ (W.mulP h)
  map_add' h k:=by
    ext u;change qKernelValue b _ u=_;have E:(fun x=>w x*qEvaluate (h+k) x)=fun x=>1*(w x*qEvaluate h x)+1*(w x*qEvaluate k x):=by funext x;change w x*(qEvaluate h x+qEvaluate k x)=_;ring
    rw[E,qKernelValue_lin b (W.mulP h) (W.mulP k)];simp only[one_mul,zero_mul,add_zero,ContinuousMap.add_apply,ContinuousMap.smul_apply,smul_eq_mul] <;> rfl
  map_smul' c h:=by
    ext u;change qKernelValue b _ u=_;have E:(fun x=>w x*qEvaluate (c • h) x)=fun x=>c*(w x*qEvaluate h x)+0*(w x*qEvaluate h x):=by funext x;change w x*(c*qEvaluate h x)=_;ring
    rw[E,qKernelValue_lin b (W.mulP h) (W.mulP h)];simp only[one_mul,zero_mul,add_zero,ContinuousMap.add_apply,ContinuousMap.smul_apply,smul_eq_mul] <;> rfl
def qKernelCLM (b:Bool)(w:ℝ→ℝ)(W:QKernelWeight w):QProfile→L[ℝ]QProfile:=
  (qKernelLinear b w W).mkContinuous ‖qWeightProfile b _ W.abs‖ fun h=>by
    apply ((qKernelLinear b w W h).norm_le (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mpr;intro u
    exact (qKernelValue_bound b W h u).trans (mul_le_mul_of_nonneg_right ((qWeightProfile b _ W.abs).norm_coe_le_norm u) (norm_nonneg _))
lemma qKernelCLM_apply (b:Bool)(w:ℝ→ℝ)(W:QKernelWeight w)(h:QProfile)(u:QInterval):
    qKernelCLM b w W h u=qKernelValue b (fun x=>w x*qEvaluate h x) u:=rfl
#print axioms qKernelCLM
end
end AdS4CFT3.Scalar.Thermal
