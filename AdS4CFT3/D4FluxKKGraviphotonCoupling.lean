import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic

/-! # Horizontal lift, charged KK coupling and its seagull term

A Hopf mode of integer weight q is e^{iqθ}ψ(x). A horizontal tangent
satisfies θ'=-A(x') for the metric circle connection. Differentiation gives
the covariant derivative as a consequence, including its gauge covariance.
We then vary the actual squared norm of that covariant derivative in a real
background gauge potential. The linear current and the contact term have
locked q and q² normalizations. On a ℤₖ quotient the canonically 2π-periodic
fiber coordinate is kθ, so the boundary topological charge is q/k, not q.
No statement about unprotected scalar cubic interactions is inferred. -/
noncomputable section
namespace AdS4CFT3.D4FluxKKGraviphotonCoupling
open Complex
open scoped ComplexConjugate
def phase (q:ℤ) (θ:ℝ):ℂ:=Complex.exp (I*(q:ℂ)*(θ:ℂ))
def covariant (q:ℤ) (A:ℝ) (ψ v:ℂ):ℂ:=v-I*(q:ℂ)*(A:ℂ)*ψ
theorem group (q:ℤ) (α β:ℝ):phase q (α+β)=phase q α*phase q β:=by
  unfold phase;push_cast;rw [mul_add,Complex.exp_add]
theorem norm_phase (q:ℤ) (α:ℝ):‖phase q α‖=1:=by
  simp [phase,Complex.norm_exp,Complex.mul_re,Complex.mul_im]
theorem tangent (q:ℤ) {θ:ℝ→ℝ} {a t:ℝ} (H:HasDerivAt θ a t):
    HasDerivAt (fun u=>phase q (θ u)) (phase q (θ t)*(I*(q:ℂ)*(a:ℂ))) t:=by
  simpa [phase] using (H.ofReal_comp.const_mul (I*(q:ℂ))).cexp
theorem horizontal {θ:ℝ→ℝ} {ψ:ℝ→ℂ} {A t:ℝ} {v:ℂ} (q:ℤ)
    (lift:HasDerivAt θ (-A) t) (sectionDeriv:HasDerivAt ψ v t):
    HasDerivAt (fun u=>phase q (θ u)*ψ u) (phase q (θ t)*covariant q A (ψ t) v) t := by
  convert (tangent q lift).mul sectionDeriv using 1
  unfold covariant;push_cast;ring
/-- Change of local section. A receives +dα; the local charged field receives e^{iqα}. -/
theorem change_chart (q:ℤ) (A α α':ℝ) (ψ v:ℂ):
    covariant q (A+α') (phase q α*ψ) (phase q α*(v+I*(q:ℂ)*(α':ℂ)*ψ))=phase q α*covariant q A ψ v := by
  unfold covariant;push_cast;ring
def kinetic (q:ℤ) (A:ℝ) (ψ v:ℂ):ℝ:=Complex.normSq (covariant q A ψ v)
def current (q:ℤ) (ψ v:ℂ):ℝ:=2*(q:ℝ)*(conj ψ*v).im
def contact (q:ℤ) (ψ:ℂ):ℝ:=2*(q:ℝ)^2*Complex.normSq ψ
theorem invariant (q:ℤ) (A α α':ℝ) (ψ v:ℂ):
    kinetic q (A+α') (phase q α*ψ) (phase q α*(v+I*(q:ℂ)*(α':ℂ)*ψ))=kinetic q A ψ v:=by
  rw [kinetic,change_chart,Complex.normSq_mul,←Complex.sq_norm,norm_phase,one_pow,one_mul];rfl
theorem quadratic (q:ℤ) (A:ℝ) (ψ v:ℂ):
    kinetic q A ψ v=Complex.normSq v-A*current q ψ v+A^2*contact q ψ/2 := by
  simp [kinetic,covariant,current,contact,Complex.normSq_apply,Complex.mul_re,Complex.mul_im];ring
theorem source (q:ℤ) (A:ℝ) (ψ v:ℂ):
    HasDerivAt (fun a=>kinetic q a ψ v) (-current q ψ v+A*contact q ψ) A := by
  simp_rw [quadratic]
  convert (((hasDerivAt_const A (Complex.normSq v)).sub ((hasDerivAt_id A).mul_const (current q ψ v))).add
    ((((hasDerivAt_id A).pow 2).mul_const (contact q ψ)).div_const 2)) using 1 <;>first | (funext t <;> dsimp <;> ring) | (simp <;> ring)
theorem response (q:ℤ) (A:ℝ) (ψ v:ℂ):
    HasDerivAt (fun a=>deriv (fun x=>kinetic q x ψ v) a) (contact q ψ) A := by
  simp_rw [(source q _ ψ v).deriv];simpa using ((hasDerivAt_id A).mul_const (contact q ψ)).const_add (-current q ψ v)
theorem winding (k:ℕ) (m:ℤ) (θ:ℝ):phase ((k:ℤ)*m) θ=phase m (k*θ) := by unfold phase;push_cast;congr 1;ring
theorem unit_potential (k:ℕ) (m:ℤ) (A:ℝ) (ψ v:ℂ):
    covariant ((k:ℤ)*m) A ψ v=covariant m (k*A) ψ v := by unfold covariant;push_cast;ring
theorem linear_charge (k:ℕ) (m:ℤ) (ψ v:ℂ):current ((k:ℤ)*m) ψ v=(k:ℝ)*current m ψ v:=by unfold current;push_cast;ring
theorem quadratic_charge (k:ℕ) (m:ℤ) (ψ:ℂ):contact ((k:ℤ)*m) ψ=(k:ℝ)^2*contact m ψ:=by unfold contact;push_cast;ring
end AdS4CFT3.D4FluxKKGraviphotonCoupling
#print axioms AdS4CFT3.D4FluxKKGraviphotonCoupling.horizontal
#print axioms AdS4CFT3.D4FluxKKGraviphotonCoupling.response
