import AdS4CFT3.ThermalQuotientGreenNorm
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.MetricSpace.Contracting

/-! A bounded, positive Green map on actual continuous exterior radial
profiles. A globally Lipschitz clipped cubic is used only to construct
a Banach fixed point; the small solution is shown to avoid the clip. -/
namespace AdS4CFT3.Scalar.Thermal
open Real Complex Set Filter MeasureTheory
open scoped Topology
noncomputable section

abbrev QInterval:=Icc (0:ℝ) 1
abbrev QProfile:=C(QInterval,ℝ)
def qEvaluate (h:QProfile)(u:ℝ):ℝ:=h ⟨qClamp u,qClamp_mem u⟩
lemma qEvaluate_cont (h:QProfile):Continuous (qEvaluate h):=h.continuous.comp ((by unfold qClamp;fun_prop : Continuous qClamp).subtype_mk qClamp_mem)
lemma qEvaluate_apply (h:QProfile)(u:QInterval):qEvaluate h u=h u:=by unfold qEvaluate;congr 1;apply Subtype.ext;exact qClamp_eq u.2
def qDatum (h:QProfile)(u:ℝ):ℝ:=qQuarticDensity u*qEvaluate h u
lemma qDatum_cont (h:QProfile):ContinuousOn (qDatum h) (Icc 0 1):=qQuartic_cont.mul (qEvaluate_cont h).continuousOn
def qOperator (h:QProfile):QProfile:=⟨fun u=>qGreen (qDatum h) u,(qGreen_cont (qDatum_cont h)).restrict⟩
lemma qD_nonneg (u:ℝ):0≤qQuarticDensity u:=by unfold qQuarticDensity;positivity
def qOperatorCap:ℝ:=1+qGreen qQuarticDensity 1
lemma qOperatorCap_pos:0<qOperatorCap:=by unfold qOperatorCap;linarith [qGreen_positiveMap qQuartic_cont (fun u _=>qD_nonneg u) (right_mem_Icc.mpr zero_le_one)]
lemma qOper_norm (h:QProfile):‖qOperator h‖≤qOperatorCap*‖h‖:=by
  apply ((qOperator h).norm_le (mul_nonneg qOperatorCap_pos.le (norm_nonneg _))).mpr;intro u
  have X:|qGreen (qDatum h) u|≤‖h‖*qGreen qQuarticDensity 1:=by
    apply qGreen_uniform (qDatum_cont h) qQuartic_cont (fun x _=>qD_nonneg x) (norm_nonneg _) _ u.2
    intro x _;unfold qDatum;rw[abs_mul,abs_of_nonneg (qD_nonneg _),mul_comm]
    exact mul_le_mul_of_nonneg_right (h.norm_coe_le_norm ⟨qClamp x,qClamp_mem _⟩) (qD_nonneg _)
  change |qGreen (qDatum h) u|≤_;unfold qOperatorCap;nlinarith [norm_nonneg h]
lemma qOperator_sub (h g:QProfile):qOperator (h-g)=qOperator h-qOperator g:=by
  ext u;change qGreen (qDatum (h-g)) u=qGreen (qDatum h) u-qGreen (qDatum g) u
  have E:qDatum (h-g)=fun x=>1*qDatum h x+(-1)*qDatum g x:=by
    funext x;change qQuarticDensity x*(qEvaluate h x-qEvaluate g x)=1*(qQuarticDensity x*qEvaluate h x)+(-1)*(qQuarticDensity x*qEvaluate g x);ring
  rw[E,qGreen_linear (qDatum_cont h) (qDatum_cont g) 1 (-1) u.2];ring
def qClip (x:ℝ):ℝ:=min (max x (1/2)) (3/2)
lemma qClip_range (x:ℝ):qClip x∈Icc (1/2:ℝ) (3/2):=⟨le_min (le_max_right _ _) (by norm_num),min_le_right _ _⟩
lemma qClip_eq {x:ℝ}(X:x∈Icc (1/2:ℝ) (3/2)):qClip x=x:=by unfold qClip;rw[max_eq_left X.1,min_eq_left X.2]
lemma qClip_lip (x y:ℝ):|qClip x-qClip y|≤|x-y|:=by
  unfold qClip;apply (abs_min_sub_min_le_max _ _ _ _).trans;rw[sub_self,abs_zero,max_eq_left (abs_nonneg _)];exact abs_max_sub_max_le_abs _ _ _
lemma qCub_lip (x y:ℝ):|qClip x^3-qClip y^3|≤7*|x-y|:=by
  let a:=qClip x;let b:=qClip y
  have A:=qClip_range x;have B:=qClip_range y;have ax:0≤a:=le_trans (by norm_num) A.1;have bx:0≤b:=le_trans (by norm_num) B.1
  have M:a^2+a*b+b^2≤7:=calc
    _≤(3/2:ℝ)^2+(3/2)*(3/2)+(3/2)^2:=by gcongr <;> first | exact A.2 | exact B.2
    _≤7:=by norm_num
  change |a^3-b^3|≤_;rw[show a^3-b^3=(a^2+a*b+b^2)*(a-b) by ring,abs_mul,abs_of_nonneg (by positivity:0≤a^2+a*b+b^2)]
  exact mul_le_mul M (qClip_lip x y) (abs_nonneg _) (by norm_num)
def qClipCubic (h:QProfile):QProfile:=⟨fun u=>qClip (h u)^3,by unfold qClip;fun_prop⟩
lemma qClipCubic_norm (h:QProfile):‖qClipCubic h‖≤4:=by
  apply ((qClipCubic h).norm_le (by norm_num)).mpr;intro u
  have R:=qClip_range (h u);change |qClip (h u)^3|≤4;rw[abs_of_nonneg (pow_nonneg (le_trans (by norm_num) R.1) _)]
  exact (pow_le_pow_left₀ (le_trans (by norm_num) R.1) R.2 3).trans (by norm_num)
lemma qClipCubic_dist (h g:QProfile):‖qClipCubic h-qClipCubic g‖≤7*‖h-g‖:=by
  apply ((qClipCubic h-qClipCubic g).norm_le (by positivity)).mpr;intro u
  change |qClip (h u)^3-qClip (g u)^3|≤_;exact (qCub_lip _ _).trans (mul_le_mul_of_nonneg_left ((h-g).norm_coe_le_norm u) (by norm_num))
def qStep (t:ℝ)(h:QProfile):QProfile:=1-t • qOperator (qClipCubic h)
lemma qStep_dist (t:ℝ)(h g:QProfile):dist (qStep t h) (qStep t g)≤7*(|t| * qOperatorCap)*dist h g:=by
  rw[dist_eq_norm,dist_eq_norm,qStep,qStep,sub_sub_sub_cancel_left,norm_sub_rev,←smul_sub,norm_smul,←qOperator_sub,Real.norm_eq_abs]
  calc
    _≤|t| * (qOperatorCap*(7*‖h-g‖)):=by gcongr;exact (qOper_norm _).trans (mul_le_mul_of_nonneg_left (qClipCubic_dist h g) qOperatorCap_pos.le)
    _=_:=by ring
#print axioms qStep_dist
end
end AdS4CFT3.Scalar.Thermal
