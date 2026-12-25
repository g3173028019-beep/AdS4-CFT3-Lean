import AdS4CFT3.MirrorFrullani

/-! # Exact positive kernel of the nonlinear real-mass interaction
Completing the product of two Frullani differences identifies the full mirror
pair correction, not just its quadratic Taylor coefficient. -/
noncomputable section
namespace AdS4CFT3.MassGas.RealMass
open AdS4CFT3.MassGas Oscillatory QuantumGas Real MeasureTheory Filter Set
open scoped Topology

def corr (a t:ℝ) := log (1+sinh a^2*Mirror.h t)
lemma corr_even (a t:ℝ) : corr a (-t)=corr a t := by simp only [corr,Mirror.h_even]
lemma corr_a_neg (a t:ℝ) : corr (-a) t=corr a t := by simp [corr]
lemma corr_diag (a:ℝ) : corr a 0=2*log (cosh a) := by
  simp only [corr,Mirror.h,zero_div,cosh_zero,one_pow,inv_one,mul_one]
  rw [show 1+sinh a^2=cosh a^2 by linarith only [cosh_sq_sub_sinh_sq a],log_pow];norm_num
lemma corr_nonneg (a t:ℝ) : 0≤corr a t := log_nonneg (le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) (Mirror.h_bounds _).1.le))
lemma shifted_feat (a x t:ℝ) :
    feat a (t-x)=fr (low a*exp (-x)) (high a*exp (-x)) t := by
  simp only [feat,fr,exp_sub,exp_neg];congr 2 <;> ring
lemma h_exp (t:ℝ) : Mirror.h t=4*exp (-t)/(1+exp (-t))^2 := by
  have he:exp (-t)=(exp (t/2))⁻¹^2 := by rw [exp_neg,show t=t/2+t/2 by ring,exp_add];ring
  unfold Mirror.h;rw [cosh_eq,exp_neg,he];have :=exp_pos (t/2);field_simp;ring
lemma h_xy (x y:ℝ) : Mirror.h (x-y)=4*exp (-x)*exp (-y)/(exp (-x)+exp (-y))^2 := by
  rw [h_exp,neg_sub,show y-x= -x-(-y) by ring,exp_sub]
  have hx:=exp_pos (-x);have hy:=exp_pos (-y);field_simp;ring

lemma fr_prod {P Q X Y:ℝ} (t:ℝ) :
    fr (P*X) (Q*X) t*fr (P*Y) (Q*Y) t=
      fr (P*(X+Y)) (P*X+Q*Y) t-fr (Q*X+P*Y) (Q*(X+Y)) t := by
  unfold fr;rw [sub_mul,mul_sub,mul_sub];simp_rw [←exp_add]
  congr 2 <;> congr 1 <;> ring

lemma gram_parts {a:ℝ} (ha:0≤a) (x y:ℝ) :
    Integrable (fun t=>feat a (t-x)*feat a (t-y)) ∧
    (∫t,feat a (t-x)*feat a (t-y))=corr a (x-y) := by
  let P:=low a;let Q:=high a;let X:=exp (-x);let Y:=exp (-y)
  have hP:0<P:=exp_pos _;have hQ:0<Q:=exp_pos _;have hX:0<X:=exp_pos _;have hY:0<Y:=exp_pos _
  have hpq:P≤Q:=ordered ha
  let A:=P*(X+Y);let B:=P*X+Q*Y;let C:=Q*X+P*Y;let D:=Q*(X+Y)
  have hA:0<A:=by dsimp [A];positivity
  have hB:0<B:=by dsimp [B];positivity
  have hC:0<C:=by dsimp [C];positivity
  have hD:0<D:=by dsimp [D];positivity
  have hab:A≤B:=by dsimp [A,B];nlinarith only [mul_nonneg (sub_nonneg.mpr hpq) hY.le]
  have hcd:C≤D:=by dsimp [C,D];nlinarith only [mul_nonneg (sub_nonneg.mpr hpq) hY.le]
  have H : (fun t:ℝ=>feat a (t-x)*feat a (t-y))=(fun t=>fr A B t-fr C D t) := by
    funext t;rw [shifted_feat,shifted_feat,fr_prod]
  rw [H];refine ⟨(fr_int hA hab).sub (fr_int hC hcd),?_⟩
  rw [integral_sub (fr_int hA hab) (fr_int hC hcd),fr_integral hA hab,fr_integral hC hcd,←log_div (div_pos hB hA).ne' (div_pos hD hC).ne']
  unfold corr;apply congrArg log
  have hPQ:P*Q=1 := by dsimp [P,Q,low,high];rw [←exp_add,neg_add_cancel,exp_zero]
  have hs:sinh a=(Q-P)/2 := by rw [sinh_eq];rfl
  rw [hs,h_xy];change B/A/(D/C)=1+((Q-P)/2)^2*(4*X*Y/(X+Y)^2)
  have he:Q=1/P := (eq_div_iff hP.ne').mpr (by simpa [mul_comm] using hPQ)
  unfold A B C D;rw [he];field_simp;ring

lemma corr_int {a:ℝ} (ha:0≤a) : Integrable (corr a) := by
  have he:Integrable (fun t:ℝ=>exp (-|t|)) := by simpa using exp_abs_integrable_posRate (show (0:ℝ)<1 by norm_num)
  apply (he.const_mul (4*sinh a^2)).mono' (show Continuous (corr a) by unfold corr Mirror.h;fun_prop (disch:=intros;positivity)).aestronglyMeasurable
  apply Eventually.of_forall;intro t;rw [Real.norm_of_nonneg (corr_nonneg _ _)]
  have hlog: corr a t≤sinh a^2*Mirror.h t := by
    unfold corr;linarith only [log_le_sub_one_of_pos (show 0<1+sinh a^2*Mirror.h t by have :=(Mirror.h_bounds t).1;positivity)]
  apply hlog.trans
  rw [Spectral.pair_profile];unfold Spectral.wgt Spectral.z
  have h1: 1≤(1+exp (-|t|))^2:=one_le_pow₀ (le_add_of_nonneg_right (exp_pos _).le)
  have hh:=div_le_self (show (0:ℝ)≤4 by norm_num) h1
  nlinarith only [mul_le_mul_of_nonneg_left hh (mul_nonneg (sq_nonneg (sinh a)) (exp_pos (-|t|)).le)]

lemma corr_mass {a:ℝ} (ha:0≤a) : (∫x,corr a x)=4*a^2 := by
  let F(p:ℝ×ℝ):=feat a (p.1-p.2)*feat a p.1
  have hI:Integrable F ((volume:Measure ℝ).prod volume) := by
    have H:=(measurePreserving_prod_sub (volume:Measure ℝ) volume).integrable_comp_of_integrable ((feat_int ha).mul_prod (feat_int ha).comp_neg)
    convert H using 1;funext p;dsimp [F];rw [neg_sub,mul_comm]
  have hh (x:ℝ) : corr a x=∫s,feat a (s-x)*feat a s := by simpa using (gram_parts ha x 0).2.symm
  simp_rw [hh]
  have hS:Integrable (Function.uncurry (fun x s:ℝ=>feat a (s-x)*feat a s)) ((volume:Measure ℝ).prod volume) := hI.swap
  rw [integral_integral_swap hS];simp only [integral_mul_const,integral_sub_left_eq_self,feat_mass ha,integral_const_mul];ring

end AdS4CFT3.MassGas.RealMass
