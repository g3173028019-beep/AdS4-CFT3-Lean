import AdS4CFT3.TwistedMonopoleHessian
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.EulerSineProd
/-! Actual periodic KK eigenfunctions, and the symmetric ±n relative
determinant with the zero-mode normalization fixed to −iu. Thus there
is no unspecified holonomy-dependent normalization or choice of square
root. This is the symmetric Ramond prescription of Benini–Zaffaroni. -/
noncomputable section
namespace AdS4CFT3.TwistedCircleProduct
open Complex Filter MeasureTheory
open scoped Topology BigOperators
def eigen (β:ℝ) (u:ℂ) (k:ℤ):ℂ:=I*(u-2*(Real.pi:ℂ)*k)/(β:ℂ)
def operator (β:ℝ) (u:ℂ) (f:ℝ→ℂ) (a:ℝ):ℂ:= -deriv f a+I*u/(β:ℂ)*f a
theorem fourier_eigen (β:ℝ) [Fact (0<β)] (u:ℂ) (k:ℤ) (a:ℝ):
    operator β u (fun t:ℝ=>AddCircle.fourier k (t:AddCircle β)) a=eigen β u k*AddCircle.fourier k (a:AddCircle β):=by
  rw [operator,(AddCircle.hasDerivAt_fourier β k a).deriv,eigen];ring
theorem fourier_complete (β:ℝ) [Fact (0<β)]:
    (Submodule.span ℂ (Set.range (@AddCircle.fourierLp β _ 2 _))).topologicalClosure=⊤:=
  AddCircle.span_fourierLp_closure_eq_top (by simp)
def regular (u:ℂ):Prop:=∀k:ℤ,u≠2*(Real.pi:ℂ)*k
theorem eigen_ne {β:ℝ} (hb:0<β) {u:ℂ} (h:regular u) (k:ℤ):eigen β u k≠0:=
  div_ne_zero (mul_ne_zero I_ne_zero (sub_ne_zero.mpr (h k))) (Complex.ofReal_ne_zero.mpr hb.ne')
theorem ref_ne {β:ℝ} (hb:0<β) {k:ℤ} (h:k≠0):eigen β 0 k≠0:=by
  unfold eigen
  exact div_ne_zero (mul_ne_zero I_ne_zero (sub_ne_zero.mpr (Ne.symm (mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) (by exact_mod_cast h))))) (Complex.ofReal_ne_zero.mpr hb.ne')
def pair (β:ℝ) (u:ℂ) (n:ℕ):ℂ:=
  let j:ℤ:=(n:ℤ)+1
  eigen β u j*eigen β u (-j)/(eigen β 0 j*eigen β 0 (-j))
def cut (β:ℝ) (u:ℂ) (N:ℕ):ℂ:=(-(β:ℂ))*eigen β u 0*∏n∈Finset.range N,pair β u n
def arg (u:ℂ):ℂ:=u/(2*(Real.pi:ℂ))
def denom (u:ℂ):ℂ:= -2*I*sin (u/2)
theorem pair_euler {β:ℝ} (hb:0<β) (u:ℂ) (n:ℕ):
    pair β u n=1-(arg u)^2/((n:ℂ)+1)^2:=by
  have nz:(n:ℂ)+1≠0:=by exact_mod_cast (by positivity : (n:ℝ)+1≠0)
  unfold pair eigen arg;push_cast
  field_simp [I_ne_zero,Complex.ofReal_ne_zero.mpr hb.ne',Complex.ofReal_ne_zero.mpr Real.pi_ne_zero,nz] <;>ring
theorem cut_euler {β:ℝ} (hb:0<β) (u:ℂ) (N:ℕ):cut β u N=
    (-2*I)*((Real.pi:ℂ)*arg u*∏n∈Finset.range N,(1-(arg u)^2/((n:ℂ)+1)^2)):=by
  have pref:(-(β:ℂ))*eigen β u 0=(-2*I)*((Real.pi:ℂ)*arg u):=by
    unfold eigen arg;push_cast;field_simp [Complex.ofReal_ne_zero.mpr hb.ne',Complex.ofReal_ne_zero.mpr Real.pi_ne_zero] <;>ring
  unfold cut;rw [pref];simp_rw [pair_euler hb];ring
theorem convergence {β:ℝ} (hb:0<β) (u:ℂ):Tendsto (cut β u) atTop (𝓝 (denom u)):=by
  have h:=(Complex.tendsto_euler_sin_prod (arg u)).const_mul (-2*I)
  have e:(Real.pi:ℂ)*arg u=u/2:=by unfold arg;field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero] <;>ring
  rw [e] at h
  apply h.congr;intro N;rw [cut_euler hb,e]
theorem denominator_ne {u:ℂ} (h:regular u):denom u≠0:=by
  apply mul_ne_zero (mul_ne_zero (by norm_num) I_ne_zero)
  intro z;obtain ⟨k,hk⟩:=Complex.sin_eq_zero_iff.mp z
  exact h k (by linear_combination 2*hk)
def half (u:ℂ):ℂ:=exp (I*u/2)
def fugacity (u:ℂ):ℂ:=exp (I*u)
theorem half_squared (u:ℂ):(half u)^2=fugacity u:=by
  rw [half,pow_two,←exp_add,fugacity];congr 1;ring
theorem half_ne (u:ℂ):half u≠0:=exp_ne_zero _
theorem holonomy (u:ℂ):denom u=(1-fugacity u)/half u:=by
  have de:denom u=(half u)⁻¹-half u:=by
    unfold denom sin half;rw [←exp_neg]
    have a:-(u/2)*I= -(I*u/2):=by ring
    have b:u/2*I=I*u/2:=by ring
    rw [a,b];ring_nf;simp [I_sq];ring
  rw [de,←half_squared];field_simp [half_ne] <;>ring
theorem anti_periodic (u:ℂ):denom (u+2*(Real.pi:ℂ))= -denom u:=by
  rw [denom,show (u+2*(Real.pi:ℂ))/2=u/2+Real.pi by ring,Complex.sin_add_pi,denom];ring
end AdS4CFT3.TwistedCircleProduct
#print axioms AdS4CFT3.TwistedCircleProduct.convergence
#print axioms AdS4CFT3.TwistedCircleProduct.holonomy
