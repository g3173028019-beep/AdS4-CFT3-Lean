import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Tactic

/-! The real logarithm after subtraction of its analytic linear term:
bounds and an exact absolutely convergent radial half-line integral for
the low-momentum one-loop determinant near threshold. -/
namespace AdS4CFT3.Scalar.Thermal
open Real Filter Set MeasureTheory
open scoped Topology
noncomputable section

def cuspK (a x:ℝ):ℝ:=x^2*(Real.log (1+a/x^2)-a/x^2)
lemma cuspK_bounds {a x:ℝ}(A:0≤a)(X:0<x):
    cuspK a x≤0 ∧ |cuspK a x|≤a ∧ |cuspK a x| *x^2≤a^2:=by
  let y:=a/x^2;have Y:0≤y:=div_nonneg A (sq_nonneg x);have P:0<1+y:=by linarith
  have H:=Real.log_le_sub_one_of_pos P
  have J:=Real.one_sub_inv_le_log_of_pos P
  have Z:y-Real.log (1+y)≤y^2/(1+y):=by
    apply (le_div_iff₀ P).mpr;have W:=mul_le_mul_of_nonneg_right J P.le;field_simp[P.ne'] at W;linarith
  have F:0≤Real.log (1+y):=Real.log_nonneg (by linarith)
  have N:cuspK a x≤0:=mul_nonpos_of_nonneg_of_nonpos (sq_nonneg x) (by change Real.log (1+y)-y≤0;linarith)
  have E:|cuspK a x|=x^2*(y-Real.log (1+y)):=by rw[abs_of_nonpos N,cuspK];change -(x^2*(Real.log (1+y)-y))=_;ring
  have Q:x^2*y=a:=by unfold y;field_simp[X.ne']
  refine ⟨N,?_,?_⟩
  · rw[E,←Q];exact mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg x)
  · have R:y^2/(1+y)≤y^2:=by apply div_le_self (sq_nonneg _) (by linarith)
    rw[E];calc x^2*(y-Real.log (1+y))*x^2≤x^2*y^2*x^2:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Z.trans R) (sq_nonneg x)) (sq_nonneg x)
               _=(x^2*y)^2:=by ring
               _=_:=by rw[Q]
lemma cuspK_bound {a h x:ℝ}(A:0≤a)(H:a≤h)(X:0<x):
    ‖cuspK a x‖≤(h+h^2)*(1+x^2)⁻¹:=by
  have C:=cuspK_bounds A X;rw[Real.norm_eq_abs,←div_eq_mul_inv]
  apply (le_div_iff₀ (by positivity)).mpr
  have Y:a^2≤h^2:=(sq_le_sq₀ A (A.trans H)).mpr H
  linarith [C.2.1.trans H,C.2.2.trans Y]
def cuspPrimitive (x:ℝ):ℝ:=(x*cuspK 1 x-2*Real.arctan x)/3
lemma cuspPrimitive_d {x:ℝ}(X:0<x):HasDerivAt cuspPrimitive (cuspK 1 x) x:=by
  let l:=fun z:ℝ=>Real.log (1+1/z^2);let F:=fun z:ℝ=>(z^3*l z-z-2*Real.arctan z)/3
  have P:(1:ℝ)+1/x^2>0:=by positivity
  have L:HasDerivAt l (-2/(x*(x^2+1))) x:=by
    have D:=((((hasDerivAt_const x (1:ℝ)).fun_div ((hasDerivAt_id' x).fun_pow 2) (pow_ne_zero _ X.ne')).const_add 1).log P.ne')
    apply D.congr_deriv;field_simp[X.ne',P.ne',show x^2+1≠0 by positivity] <;> ring
  have J:HasDerivAt F (cuspK 1 x) x:=by
    apply ((((((hasDerivAt_id' x).fun_pow 3).fun_mul L).sub (hasDerivAt_id' x)).sub ((Real.hasDerivAt_arctan x).const_mul 2)).div_const 3).congr_deriv
    unfold cuspK l;field_simp[X.ne',show 1+x^2≠0 by positivity,show x^2+1≠0 by positivity] <;> ring
  apply J.congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds X] with z Z
  unfold cuspPrimitive F cuspK l;field_simp[(show 0<z from Z).ne'] <;> ring
lemma cuspPrimitive_zero:cuspPrimitive 0=0:=by simp [cuspPrimitive]
lemma cuspPrimitive_right:ContinuousWithinAt cuspPrimitive (Ici 0) 0:=by
  have P:Tendsto (fun x:ℝ=>x*cuspK 1 x) (𝓝[≥]0) (𝓝 0):=by
    apply squeeze_zero_norm' _ (show Tendsto (fun x:ℝ=>x) (𝓝[≥]0) (𝓝 0) from tendsto_id.mono_left nhdsWithin_le_nhds)
    filter_upwards [self_mem_nhdsWithin] with x X;have X0:0≤x:=X
    rcases X0.eq_or_lt with Y|Y
    · rw[←Y,zero_mul,norm_zero]
    · rw[Real.norm_eq_abs,abs_mul,abs_of_pos Y];simpa only[mul_one] using mul_le_mul_of_nonneg_left (cuspK_bounds (a:=1) zero_le_one Y).2.1 Y.le
  have A:Tendsto Real.arctan (𝓝[≥]0) (𝓝 0):=by simpa using Real.continuous_arctan.continuousAt.continuousWithinAt.tendsto (s:=Ici (0:ℝ)) (x:=0)
  change Tendsto _ _ _;rw[cuspPrimitive_zero];unfold cuspPrimitive;simpa only[zero_mul,mul_zero,sub_zero,zero_div] using (P.sub (A.const_mul 2)).div_const 3
lemma cuspPrimitive_infty:Tendsto cuspPrimitive atTop (𝓝 (-Real.pi/3)):=by
  have H:Tendsto (fun x:ℝ=>x*cuspK 1 x) atTop (𝓝 0):=by
    apply squeeze_zero_norm' _ (tendsto_id.const_div_atTop (1:ℝ))
    filter_upwards [eventually_gt_atTop (0:ℝ)] with x X;rw[Real.norm_eq_abs,abs_mul,abs_of_pos X];apply (le_div_iff₀ X).mpr
    have J:=(cuspK_bounds (a:=1) zero_le_one X).2.2;rw[one_pow] at J;nlinarith only[J]
  have Z:=H.sub ((tendsto_nhds_of_tendsto_nhdsWithin Real.tendsto_arctan_atTop).const_mul 2)
  convert Z.div_const 3 using 2 <;> first |rfl|ring
lemma cuspK_one:(∫x in Ioi (0:ℝ),cuspK 1 x)= -Real.pi/3:=by
  have J:=integral_Ioi_of_hasDerivAt_of_nonpos cuspPrimitive_right (fun x (X:x∈Ioi (0:ℝ))=>cuspPrimitive_d X) (fun x X=>(cuspK_bounds (a:=1) zero_le_one X).1) cuspPrimitive_infty
  simpa only[cuspPrimitive_zero,sub_zero] using J
lemma cuspK_integral {a:ℝ}(A:0<a):(∫x in Ioi (0:ℝ),cuspK a x)= -a*Real.sqrt a*Real.pi/3:=by
  let h:=Real.sqrt a;have H:0<h:=Real.sqrt_pos.mpr A;have E:h^2=a:=Real.sq_sqrt A.le
  have J:=integral_comp_mul_left_Ioi' (cuspK a) 0 H;rw[mul_zero,smul_eq_mul] at J;rw[←J]
  have F:(∫x in Ioi (0:ℝ),cuspK a (h*x))=a*∫x in Ioi (0:ℝ),cuspK 1 x:=by
    rw[←integral_const_mul];apply setIntegral_congr_fun measurableSet_Ioi;intro x X
    have X0:0<x:=X;dsimp only[cuspK];rw[←E,mul_pow,show h^2/(h^2*x^2)=1/x^2 by field_simp[H.ne',X0.ne']]
    ring
  rw[F,cuspK_one];unfold h;ring
#print axioms cuspK_integral
end
end AdS4CFT3.Scalar.Thermal
