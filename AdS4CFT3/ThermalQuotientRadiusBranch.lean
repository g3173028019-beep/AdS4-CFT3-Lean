import AdS4CFT3.ThermalQuotientShapeKernel
import AdS4CFT3.ThermalQuotientWeightedGreen

/-! A genuine small-radius-deformation branch on the full closed radial
interval. The bound is uniform including the logarithmic BF boundary. -/
namespace AdS4CFT3.Scalar.Thermal
open Real Filter Set MeasureTheory
open scoped Topology NNReal
noncomputable section

def qShapeMajor (z:ℝ):ℝ:=|qSquareLoad z|
lemma qShapeMajor_cont:ContinuousOn qShapeMajor (Icc 0 1):=qSquareLoad_cont.abs
def qRadiusCap:ℝ:=1+qWeightCap*qGreen qShapeMajor 1
lemma qRadiusCap_pos:0<qRadiusCap:=by
  have S:=qGreen_positiveMap qShapeMajor_cont (fun z _=>abs_nonneg _) (right_mem_Icc.mpr zero_le_one)
  unfold qRadiusCap qWeightCap;positivity
def qRadiusSmall (t:ℝ):Prop:=|t|≤1/2 ∧ |t| * qRadiusCap≤1/2
def qRadiusDatum (h:QProfile)(z:ℝ):ℝ:=qSquareLoad z*qEvaluate h z
lemma qRadiusDatum_cont (h:QProfile):ContinuousOn (qRadiusDatum h) (Icc 0 1):=qSquareLoad_cont.mul (qEvaluate_cont h).continuousOn
def qRadiusOp (t:ℝ)(T:qRadiusSmall t)(h:QProfile):QProfile:=⟨fun z=>qWG (qRadiusWeight t) (qRadiusDatum h) z,(qWG_cont (qRadiusWeight_cont T.1) (qRadiusDatum_cont h)).restrict⟩
lemma qRadiusOp_norm (t:ℝ)(T:qRadiusSmall t)(h:QProfile):‖qRadiusOp t T h‖≤qRadiusCap*‖h‖:=by
  apply ((qRadiusOp t T h).norm_le (mul_nonneg qRadiusCap_pos.le (norm_nonneg _))).mpr;intro z
  have V:=qWG_bound (qRadiusDatum_cont h) qShapeMajor_cont (fun x _=>abs_nonneg _) (norm_nonneg h) (show 0≤qWeightCap by unfold qWeightCap;positivity) (fun x X=>qRadiusWeight_bound T.1 X) (fun x _=>show |qRadiusDatum h x|≤‖h‖*qShapeMajor x by unfold qRadiusDatum qShapeMajor;rw[abs_mul,mul_comm ‖h‖];exact mul_le_mul_of_nonneg_left (h.norm_coe_le_norm ⟨qClamp x,qClamp_mem _⟩) (abs_nonneg _)) z.2
  change |qWG (qRadiusWeight t) (qRadiusDatum h) z|≤_;unfold qRadiusCap;nlinarith [norm_nonneg h]
lemma qRadiusOp_sub (t:ℝ)(T:qRadiusSmall t)(h k:QProfile):qRadiusOp t T (h-k)=qRadiusOp t T h-qRadiusOp t T k:=by
  ext z;change qWG (qRadiusWeight t) (qRadiusDatum (h-k)) z=qWG (qRadiusWeight t) (qRadiusDatum h) z-qWG (qRadiusWeight t) (qRadiusDatum k) z
  have E:qRadiusDatum (h-k)=fun x=>1*qRadiusDatum h x+(-1)*qRadiusDatum k x:=by funext x;change qSquareLoad x*(qEvaluate h x-qEvaluate k x)=1*(qSquareLoad x*qEvaluate h x)+(-1)*(qSquareLoad x*qEvaluate k x);ring
  rw[E,qWG_linear (qRadiusWeight_cont T.1) (qRadiusDatum_cont h) (qRadiusDatum_cont k) 1 (-1) z.2];ring
def qRadiusStep (t:ℝ)(T:qRadiusSmall t)(h:QProfile):QProfile:=1-t • qRadiusOp t T h
lemma qRadiusContract (t:ℝ)(T:qRadiusSmall t):ContractingWith (1/2:ℝ≥0) (qRadiusStep t T):=by
  refine ⟨by norm_num,LipschitzWith.of_dist_le_mul fun h k=>?_⟩
  rw[dist_eq_norm,dist_eq_norm,qRadiusStep,qRadiusStep,sub_sub_sub_cancel_left,norm_sub_rev,←smul_sub,norm_smul,←qRadiusOp_sub,Real.norm_eq_abs]
  calc _≤|t| *(qRadiusCap*‖h-k‖):=mul_le_mul_of_nonneg_left (qRadiusOp_norm t T _) (abs_nonneg _)
       _≤(1/2:ℝ≥0)*‖h-k‖:=by push_cast;rw[←mul_assoc];exact mul_le_mul_of_nonneg_right T.2 (norm_nonneg _)
def qRadiusState (t:ℝ):QProfile:=by classical exact if T:qRadiusSmall t then (qRadiusContract t T).fixedPoint (qRadiusStep t T) else 1
lemma qRadius_fixed {t:ℝ}(T:qRadiusSmall t):qRadiusState t=1-t • qRadiusOp t T (qRadiusState t):=by
  have A:Function.IsFixedPt (qRadiusStep t T) (qRadiusState t):=by rw[qRadiusState,dif_pos T];exact (qRadiusContract t T).fixedPoint_isFixedPt
  exact A.symm
theorem qRadius_near {t:ℝ}(T:qRadiusSmall t):‖qRadiusState t-1‖≤2*|t| *qRadiusCap:=by
  let h:=qRadiusState t
  letI : Nonempty QInterval:=⟨⟨0,left_mem_Icc.mpr zero_le_one⟩⟩
  have N:‖h‖≤‖h-1‖+1:=by simpa only[sub_add_cancel,norm_one] using norm_add_le (h-1) (1:QProfile)
  have E:h-1= -(t • qRadiusOp t T h):=by
    calc h-1=(1-t • qRadiusOp t T h)-1:=congrArg (fun v:QProfile=>v-1) (qRadius_fixed T)
         _=_:=by abel
  have J:‖h-1‖≤|t| *(qRadiusCap*‖h‖):=by rw[E,norm_neg,norm_smul,Real.norm_eq_abs];exact mul_le_mul_of_nonneg_left (qRadiusOp_norm t T h) (abs_nonneg _)
  have B:=mul_le_mul_of_nonneg_left N (mul_nonneg (abs_nonneg t) qRadiusCap_pos.le)
  have C:=mul_le_mul_of_nonneg_right T.2 (norm_nonneg (h-1))
  change ‖h-1‖≤_;nlinarith
lemma qRadiusSmall_eventually:∀ᶠ t:ℝ in 𝓝 0,qRadiusSmall t:=by
  have A:∀ᶠ t:ℝ in 𝓝 0,|t|<1/2:=(continuous_abs.continuousAt (x:=(0:ℝ))).eventually_lt continuousAt_const (by norm_num)
  have B:∀ᶠ t:ℝ in 𝓝 0,|t| *qRadiusCap<1/2:=(continuous_abs.mul_const qRadiusCap |>.continuousAt (x:=(0:ℝ))).eventually_lt continuousAt_const (by norm_num)
  filter_upwards[A,B] with t A B;exact ⟨A.le,B.le⟩
theorem qRadius_norm_limit:Tendsto (fun t:ℝ=>‖qRadiusState t-1‖) (𝓝 0) (𝓝 0):=by
  apply squeeze_zero' (.of_forall fun t=>norm_nonneg _) (qRadiusSmall_eventually.mono fun t T=>qRadius_near T)
  simpa using (((continuous_const.mul continuous_abs).mul_const qRadiusCap).continuousAt (x:=(0:ℝ))).tendsto
#print axioms qRadius_fixed
#print axioms qRadius_norm_limit
end
end AdS4CFT3.Scalar.Thermal
