import AdS4CFT3.ThermalQuotientPicard

/-! Nonperturbative existence of a small regular homogeneous scalar branch
on the *fixed* quotient black hole. Banach iteration constructs the profile
on closed exterior depth, Lipschitz in the nonlinear parameter t. The
auxiliary clip is inactive on every verified solution. -/
namespace AdS4CFT3.Scalar.Thermal
open Real Complex Set Filter MeasureTheory
open scoped Topology NNReal
noncomputable section

def qSmall (t:ℝ):Prop:=|t| * qOperatorCap≤1/16
lemma qContract {t:ℝ}(T:qSmall t):ContractingWith (1/2:ℝ≥0) (qStep t):=by
  refine ⟨by norm_num,LipschitzWith.of_dist_le_mul fun h g=>?_⟩
  apply (qStep_dist t h g).trans;apply mul_le_mul_of_nonneg_right _ dist_nonneg
  norm_num;unfold qSmall at T;linarith
lemma qStep_near (t:ℝ)(h:QProfile):‖qStep t h-1‖≤4*(|t| * qOperatorCap):=by
  rw[show qStep t h-1= -(t • qOperator (qClipCubic h)) by unfold qStep;abel,norm_neg,norm_smul,Real.norm_eq_abs]
  have A:‖qOperator (qClipCubic h)‖≤qOperatorCap*4:=(qOper_norm _).trans (mul_le_mul_of_nonneg_left (qClipCubic_norm h) qOperatorCap_pos.le)
  calc
    _≤|t| * (qOperatorCap*4):=mul_le_mul_of_nonneg_left A (abs_nonneg _)
    _=_:=by ring
def qState (t:ℝ):QProfile:=by classical exact if H:qSmall t then (qContract H).fixedPoint (qStep t) else 1
lemma qState_fixed {t:ℝ}(T:qSmall t):qStep t (qState t)=qState t:=by rw[qState,dif_pos T];exact (qContract T).fixedPoint_isFixedPt
lemma qState_near {t:ℝ}(T:qSmall t):‖qState t-1‖≤4*(|t| * qOperatorCap):=(qState_fixed T) ▸ qStep_near t (qState t)
lemma qState_eval {t:ℝ}(T:qSmall t)(u:QInterval):|(qState t) u-1|≤4*(|t| * qOperatorCap):=((qState t-1).norm_coe_le_norm u).trans (qState_near T)
lemma qState_interior {t:ℝ}(T:qSmall t)(u:QInterval):(qState t) u∈Icc (3/4:ℝ) (5/4):=by have H:=abs_le.mp (qState_eval T u);unfold qSmall at T;constructor <;> linarith [H.1,H.2]
lemma qClip_inactive (h:QProfile)(H:∀u,h u∈Icc (1/2:ℝ) (3/2)):qClipCubic h=h^3:=by ext u;change qClip (h u)^3=h u^3;rw[qClip_eq (H u)]
theorem qState_nonlinear {t:ℝ}(T:qSmall t):qState t=1-t • qOperator ((qState t)^3):=by
  have V(u:QInterval):(qState t) u∈Icc (1/2:ℝ) (3/2):=by have H:=qState_interior T u;constructor <;> linarith [H.1,H.2]
  have E:=(qState_fixed T).symm;unfold qStep at E;rwa[qClip_inactive _ V] at E
theorem qState_unique {t:ℝ}(T:qSmall t){h:QProfile}(H:∀u,h u∈Icc (1/2:ℝ) (3/2))(F:h=1-t • qOperator (h^3)):h=qState t:=by
  have E:Function.IsFixedPt (qStep t) h:=by change 1-t • qOperator (qClipCubic h)=h;rw[qClip_inactive h H,←F]
  rw[qState,dif_pos T];exact (qContract T).fixedPoint_unique E
lemma qStep_param (s t:ℝ)(h:QProfile):dist (qStep s h) (qStep t h)≤4*qOperatorCap*|s-t|:=by
  rw[dist_eq_norm,qStep,qStep,sub_sub_sub_cancel_left,norm_sub_rev,←sub_smul,norm_smul,Real.norm_eq_abs]
  have A:‖qOperator (qClipCubic h)‖≤qOperatorCap*4:=(qOper_norm _).trans (mul_le_mul_of_nonneg_left (qClipCubic_norm h) qOperatorCap_pos.le)
  calc
    _≤|s-t| * (qOperatorCap*4):=mul_le_mul_of_nonneg_left A (abs_nonneg _)
    _=_:=by ring
theorem qState_lipschitz {s t:ℝ}(S:qSmall s)(T:qSmall t):dist (qState s) (qState t)≤8*qOperatorCap*|s-t|:=by
  have L:=(qContract S).fixedPoint_lipschitz_in_map (qContract T) (qStep_param s t)
  rw[qState,dif_pos S,qState,dif_pos T];apply L.trans;norm_num;ring_nf;exact le_rfl
#print axioms qState_nonlinear
#print axioms qState_unique
#print axioms qState_lipschitz
end
end AdS4CFT3.Scalar.Thermal
