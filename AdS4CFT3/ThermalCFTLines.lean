import AdS4CFT3.ThermalBeta
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Prod

/-! Independent boundary analysis: the true Fourier transform of the two
positive, exponentially decaying null-coordinate factors on R×H². -/
namespace AdS4CFT3.Scalar.Thermal
open Complex Real MeasureTheory Filter Set
open scoped Topology ComplexConjugate
noncomputable section

def twocosh (x:ℝ):ℝ:=2*Real.cosh (x/2)
lemma twocosh_pos (x:ℝ):0<twocosh x:=mul_pos (by norm_num) (Real.cosh_pos _)
def oscillate (k x:ℝ):ℂ:=Complex.exp (I*(k:ℂ)*(x:ℂ))
def lineKernel (m k x:ℝ):ℂ:=oscillate k x*posPower (-(m:ℂ)) (twocosh x)
def lineArg (m k:ℝ):ℂ:=(m:ℂ)/2+I*(k:ℂ)

lemma log_cosh_factor (x:ℝ):Real.log (1+Real.exp x)=x/2+Real.log (twocosh x):=by
  have E:1+Real.exp x=Real.exp (x/2)*twocosh x:=by
    unfold twocosh;rw[Real.cosh_eq];have A:Real.exp (x/2)*Real.exp (x/2)=Real.exp x:=by rw[←Real.exp_add];congr 1;ring
    have B:Real.exp (x/2)*Real.exp (-(x/2))=1:=by rw[←Real.exp_add];simp
    linear_combination -A-B
  rw[E,Real.log_mul (Real.exp_pos _).ne' (twocosh_pos _).ne',Real.log_exp]

lemma line_pullback (m k x:ℝ):lineKernel m k x=Real.exp x • betaRay (lineArg m k) (lineArg m (-k)) (Real.exp x):=by
  unfold lineKernel oscillate betaRay posPower lineArg;rw[Complex.real_smul,Complex.ofReal_exp];simp only[←Complex.exp_add,Real.log_exp,log_cosh_factor];push_cast;congr 1;ring

lemma line_meas (m k:ℝ):Measurable (lineKernel m k):=by unfold lineKernel oscillate posPower twocosh;fun_prop
lemma line_integrable {m:ℝ}(hm:0<m)(k:ℝ):Integrable (lineKernel m k):=by
  have A:0<(lineArg m k).re:=by simp[lineArg];linarith
  have B:0<(lineArg m (-k)).re:=by simp[lineArg];linarith
  rw[show lineKernel m k=fun x=>Real.exp x • betaRay (lineArg m k) (lineArg m (-k)) (Real.exp x) from funext (line_pullback m k)]
  exact (integrable_comp_exp _).mpr (betaRay_integrable A B)

/-- Fourier transform of [2 cosh(x/2)]^(−m) by y=eˣ, in Γ functions. -/
theorem line_fourier {m:ℝ}(hm:0<m)(k:ℝ):
    (∫x:ℝ,lineKernel m k x)=(Complex.normSq (Complex.Gamma (lineArg m k)):ℂ)/Complex.Gamma (m:ℂ):=by
  have A:0<(lineArg m k).re:=by simp[lineArg];linarith
  have B:0<(lineArg m (-k)).re:=by simp[lineArg];linarith
  have E:lineArg m k+lineArg m (-k)=(m:ℂ):=by unfold lineArg;push_cast;ring
  have Q:lineArg m (-k)=conj (lineArg m k):=by apply Complex.ext <;> simp[lineArg,Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,Complex.div_re,Complex.div_im] <;> ring
  simp only[line_pullback,integral_comp_exp,betaRay_value];rw[Complex.betaIntegral_eq_Gamma_mul_div _ _ A B,E,Q,Complex.Gamma_conj,Complex.mul_conj]

private lemma scale_translate {E:Type*}[NormedAddCommGroup E][NormedSpace ℝ E](f:ℝ→E)(v:ℝ):
    (∫t:ℝ,f (2*t+v))=(2:ℝ)⁻¹ • ∫t:ℝ,f t:=by
  have E':=Measure.integral_comp_mul_left (fun t:ℝ=>f (t+v)) 2
  simpa only[integral_add_right_eq_self,abs_of_pos (by norm_num:(0:ℝ)<2⁻¹)] using E'

/-- Full absolutely convergent linear change (t,v)↦(v+t,v−t), including
its Jacobian 1/2. It is proved by a translation, Fubini and dilation,
not by setting an informal divergent delta-function volume to one. -/
theorem lightcone_integral {f g:ℝ→ℂ}(mf:Measurable f)(mg:Measurable g)(hf:Integrable f)(hg:Integrable g):
    (∫ t:ℝ,∫v:ℝ,f (v+t)*g (v-t))=(1/2:ℂ)*(∫x:ℝ,f x)*(∫x:ℝ,g x):=by
  let P:ℝ×ℝ→ℂ:=fun z=>f (2*z.1+z.2)*g z.2
  have M:Measurable P:=by unfold P;fun_prop
  have Q(v:ℝ):(∫t:ℝ,‖P (t,v)‖)=((2:ℝ)⁻¹*(∫t:ℝ,‖f t‖))*‖g v‖:=by
    simp only[P,norm_mul,integral_mul_const];rw[scale_translate (fun t:ℝ=>‖f t‖) v];rfl
  have H:Integrable P (volume.prod volume):=by
    apply (integrable_prod_iff' M.aestronglyMeasurable).mpr;constructor
    · exact Eventually.of_forall fun v=>(((hf.comp_add_right v).comp_mul_left' (by norm_num:(2:ℝ)≠0)).mul_const (g v))
    · change Integrable (fun v:ℝ=>∫t:ℝ,‖P (t,v)‖);simp only[Q];exact hg.norm.const_mul _
  have J(t:ℝ): (∫v:ℝ,f (v+t)*g (v-t))=∫q:ℝ,P (t,q):=by
    have T:=(integral_add_right_eq_self (fun q:ℝ=>P (t,q)) (-t) (μ:=volume))
    convert T using 1;congr 1;funext v;unfold P;ring_nf
  calc _=∫t:ℝ,∫q:ℝ,P (t,q):=by simp only[J]
       _=∫q:ℝ,∫t:ℝ,P (t,q):=integral_integral_swap H
       _=_:=by simp only[P,integral_mul_const,scale_translate,Complex.real_smul,integral_const_mul];push_cast;ring

#print axioms line_fourier
#print axioms lightcone_integral
end
end AdS4CFT3.Scalar.Thermal
