import AdS4CFT3.ThermalBFDrive
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-! Source-resolved quasinormal ringdown. The past waveform is arbitrary
L¹ in its age u≥0, need not be smooth or compact, and no future source is
present. Mode coefficients and the truncation error are constructed. -/
namespace AdS4CFT3.Scalar.Thermal
open Complex Real Filter Set MeasureTheory
open scoped Topology BigOperators
noncomputable section

def bfHistoryMass (F:ℝ→ℂ):ℝ:=∫u in Ici (0:ℝ),‖F u‖
def bfHistoryMode (n:ℕ)(k:ℝ)(F:ℝ→ℂ):ℂ:=∫u in Ici (0:ℝ),Complex.exp (bfRate n k*(u:ℂ))*F u
def bfDrivenMode (n:ℕ)(k:ℝ)(F:ℝ→ℂ)(t:ℝ):ℂ:=Complex.exp (bfRate n k*(t:ℂ))*bfHistoryMode n k F+Complex.exp (bfRate n (-k)*(t:ℂ))*bfHistoryMode n (-k) F
lemma bfRate_norm (n:ℕ)(k u:ℝ):‖Complex.exp (bfRate n k*(u:ℂ))‖=Real.exp (-(2*(n:ℝ)+1)*u):=by
  rw[Complex.norm_exp,Complex.mul_re,bfRate_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]
lemma bfRate_bound (n:ℕ)(k:ℝ){u:ℝ}(U:0≤u):‖Complex.exp (bfRate n k*(u:ℂ))‖≤1:=by
  rw[bfRate_norm];apply Real.exp_le_one_iff.mpr;apply mul_nonpos_of_nonpos_of_nonneg _ U;linarith [Nat.cast_nonneg (α:=ℝ) n]
lemma bf_history_pair_int {F:ℝ→ℂ}(H:IntegrableOn F (Ici 0))(n:ℕ)(k:ℝ):IntegrableOn (fun u:ℝ=>Complex.exp (bfRate n k*(u:ℂ))*F u) (Ici 0):=by
  have A:Continuous (fun u:ℝ=>Complex.exp (bfRate n k*(u:ℂ))):=by fun_prop
  apply H.norm.mono' (A.aestronglyMeasurable.mul H.aestronglyMeasurable)
  filter_upwards[ae_restrict_mem (μ:=volume) (measurableSet_Ici (a:=(0:ℝ)))] with u U
  rw[Pi.mul_apply,norm_mul];exact mul_le_of_le_one_left (norm_nonneg _) (bfRate_bound n k U)
lemma bf_history_mode_bound {F:ℝ→ℂ}(H:IntegrableOn F (Ici 0))(n:ℕ)(k:ℝ):‖bfHistoryMode n k F‖≤bfHistoryMass F:=by
  apply norm_integral_le_of_norm_le H.norm;filter_upwards[ae_restrict_mem (μ:=volume) (measurableSet_Ici (a:=(0:ℝ)))] with u U
  rw[norm_mul];exact mul_le_of_le_one_left (norm_nonneg _) (bfRate_bound n k U)
lemma bf_shift_exp (n:ℕ)(k t u:ℝ):Complex.exp (bfRate n k*((t+u:ℝ):ℂ))=Complex.exp (bfRate n k*(t:ℂ))*Complex.exp (bfRate n k*(u:ℂ)):=by rw[←Complex.exp_add];congr 1;push_cast;ring
lemma bf_driven_mode_integral {F:ℝ→ℂ}(H:IntegrableOn F (Ici 0))(n:ℕ)(k t:ℝ):
    IntegrableOn (fun u:ℝ=>bfRingPair n k (t+u)*F u) (Ici 0) ∧
    (∫u in Ici (0:ℝ),bfRingPair n k (t+u)*F u)=bfDrivenMode n k F t:=by
  let m:=fun q:ℝ=>fun u:ℝ=>Complex.exp (bfRate n q*(t:ℂ))*(Complex.exp (bfRate n q*(u:ℂ))*F u)
  have A(q:ℝ):IntegrableOn (m q) (Ici 0):=(bf_history_pair_int H n q).const_mul _
  have E:(fun u:ℝ=>bfRingPair n k (t+u)*F u)=fun u=>m k u+m (-k) u:=by funext u;rw[bfRingPair,bf_shift_exp,bf_shift_exp];unfold m;ring
  rw[E];refine ⟨(A k).add (A (-k)),?_⟩;rw[integral_add (A k) (A (-k))];unfold m bfDrivenMode bfHistoryMode;rw[integral_const_mul,integral_const_mul]
lemma bfImpulse_bound (k:ℝ){t u:ℝ}(T:0<t)(U:0≤u):
    ‖(bfImpulse k (t+u):ℂ)‖≤1/Real.sinh t:=by
  have A:0<Real.sinh t:=Real.sinh_pos_iff.mpr T
  have B:Real.sinh t≤Real.sinh (t+u):=Real.sinh_le_sinh.mpr (by linarith)
  rw[Complex.norm_real,Real.norm_eq_abs,bfImpulse,abs_div,abs_of_pos (A.trans_le B)]
  exact div_le_div₀ (by norm_num) (Real.abs_cos_le_one _) A B
lemma bfAfter_int {F:ℝ→ℂ}(H:IntegrableOn F (Ici 0))(k:ℝ){t:ℝ}(T:0<t):
    IntegrableOn (fun u:ℝ=>(bfImpulse k (t+u):ℂ)*F u) (Ici 0):=by
  have C:Measurable (fun u:ℝ=>(bfImpulse k (t+u):ℂ)):=by unfold bfImpulse;fun_prop
  apply (H.norm.const_mul (1/Real.sinh t)).mono' (C.aestronglyMeasurable.mul H.aestronglyMeasurable)
  filter_upwards[ae_restrict_mem (μ:=volume) (measurableSet_Ici (a:=(0:ℝ)))] with u U
  rw[Pi.mul_apply,norm_mul];exact mul_le_mul_of_nonneg_right (bfImpulse_bound k T U) (norm_nonneg _)
lemma bf_impulse_tail_bound (N:ℕ)(k:ℝ){t u:ℝ}(T:0<t)(U:0≤u):
    ‖(bfImpulse k (t+u):ℂ)-∑j∈Finset.range N,bfRingPair j k (t+u)‖≤Real.exp (-(2*t))^N/Real.sinh t:=by
  have Q:0<t+u:=by linarith
  rw[bf_impulse_partial N k Q,show (bfImpulse k (t+u):ℂ)-(1-(Real.exp (-(2*(t+u))):ℂ)^N)*(bfImpulse k (t+u):ℂ)=(Real.exp (-(2*(t+u))):ℂ)^N*(bfImpulse k (t+u):ℂ) by ring,norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
  rw[div_eq_mul_one_div];exact mul_le_mul (by gcongr;linarith) (bfImpulse_bound k T U) (norm_nonneg _) (by positivity)
theorem driven_ringdown_error {F:ℝ→ℂ}(H:IntegrableOn F (Ici 0))(N:ℕ)(k:ℝ){t:ℝ}(T:0<t):
    ‖bfAfter k F t-∑j∈Finset.range N,bfDrivenMode j k F t‖≤Real.exp (-(2*t))^N/Real.sinh t*bfHistoryMass F:=by
  let e:=Real.exp (-(2*t))^N/Real.sinh t
  let h:=fun j:ℕ=>fun u:ℝ=>bfRingPair j k (t+u)*F u
  have J:IntegrableOn (fun u=>∑j∈Finset.range N,h j u) (Ici 0):=integrable_finsetSum _ (fun j _=>(bf_driven_mode_integral H j k t).1)
  have S:(∫u in Ici (0:ℝ),∑j∈Finset.range N,h j u)=∑j∈Finset.range N,bfDrivenMode j k F t:=by
    rw[integral_finsetSum _ (fun j _=>(bf_driven_mode_integral H j k t).1)];exact Finset.sum_congr rfl fun j _=>(bf_driven_mode_integral H j k t).2
  rw[bfAfter,←S,←integral_sub (bfAfter_int H k T) J,bfHistoryMass,←integral_const_mul]
  apply norm_integral_le_of_norm_le (H.norm.const_mul e);filter_upwards[ae_restrict_mem (μ:=volume) (measurableSet_Ici (a:=(0:ℝ)))] with u U
  unfold h;rw[←Finset.sum_mul,←sub_mul,norm_mul];exact mul_le_mul_of_nonneg_right (bf_impulse_tail_bound N k T U) (norm_nonneg _)
#print axioms driven_ringdown_error
end
end AdS4CFT3.Scalar.Thermal
