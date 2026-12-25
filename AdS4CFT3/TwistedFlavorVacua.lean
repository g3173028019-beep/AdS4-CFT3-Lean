import AdS4CFT3.TwistedPhysicalOrbitCount
import Mathlib.Analysis.Calculus.ImplicitContDiff
/-! # Actual Bethe vacua at three independent unequal flavor fugacities
Write y=(i e^p₀,i e^p₁,i e^p₂,i e^(-p₀-p₁-p₂)), so the superpotential
product is exactly one. The numerator uses y₃,y₄, the denominator uses
inverse y₁,y₂ as in arXiv:2612.24878 Eq. (9). Every nonzero-weight
equal-fugacity orbit has a unique complex-analytic germ of actual roots.
No uniform-in-rank neighborhood or global continuation is asserted. -/
noncomputable section
namespace AdS4CFT3.Twisted.AlgebraicBethe.Flavor
open Complex Finset Filter
open scoped Topology ContDiff
abbrev Mass:=Fin 3→ℂ
def fourth (p:Mass):ℂ:= -(p 0+p 1+p 2)
def fug (p:Mass):Fin 4→ℂ:=![I*Complex.exp (p 0),I*Complex.exp (p 1),I*Complex.exp (p 2),I*Complex.exp (fourth p)]
theorem fug_product (p:Mass):∏i,fug p i=1:=by
  simp only [Fin.prod_univ_four,fug,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three]
  change (I*Complex.exp (p 0))*(I*Complex.exp (p 1))*(I*Complex.exp (p 2))*(I*Complex.exp (fourth p))=1
  rw [show ∀a b c d:ℂ,(I*a)*(I*b)*(I*c)*(I*d)=I^4*(a*b*c*d) by intros;ring,←Complex.exp_add,←Complex.exp_add,←Complex.exp_add]
  simp [fourth,show I^4=1 by rw [show 4=2*2 by decide,pow_mul,Complex.I_sq];norm_num]
def kernel (p:Mass)(v:ℂ):ℂ:=(1-I*Complex.exp (p 2)*v)*(1-I*Complex.exp (fourth p)*v)/
    ((1+I*Complex.exp (-(p 0))*v)*(1+I*Complex.exp (-(p 1))*v))
theorem kernel_zero (v:ℂ):kernel 0 v=FiniteBethe.hyper v:=by simp [kernel,FiniteBethe.hyper,fourth,pow_two]
def rows {N:ℕ}(k:ℕ)(p:Mass)(z:Point N)(u:Cartan N):ℂ:=z u^k*(match u with
  | .inl i=>∏j,kernel p (z (high j)/z (low i))
  | .inr j=>∏i,kernel p (z (high j)/z (low i)))
theorem rows_zero {N:ℕ}(k:ℕ):rows (N:=N) k 0=multiplicative k:=by funext z u;cases u <;>simp [rows,multiplicative,kernel_zero]
def system {N:ℕ}(k:ℕ)(q:Mass×Point N):Point N:=rows k q.1 q.2
theorem analytic_system {N k:ℕ}{z:Point N}(nz:∀u,z u≠0)(sc:noScatteringZero z):ContDiffAt ℂ ω (system k) (0,z):=by
  have piece (i j:Fin N):ContDiffAt ℂ ω (fun q:Mass×Point N=>kernel q.1 (q.2 (high j)/q.2 (low i))) (0,z):=by
    let r:=fun q:Mass×Point N=>q.2 (high j)/q.2 (low i)
    have c:ContDiffAt ℂ ω r (0,z):=by dsimp [r];fun_prop (disch:=exact nz _)
    have cn (a:Fin 3):ContDiffAt ℂ ω (fun q:Mass×Point N=>q.1 a) (0,z):=by fun_prop
    have c₄:ContDiffAt ℂ ω (fun q:Mass×Point N=>fourth q.1) (0,z):=by unfold fourth;fun_prop
    unfold kernel;change ContDiffAt ℂ ω (fun q:Mass×Point N=>(1-I*Complex.exp (q.1 2)*r q)*(1-I*Complex.exp (fourth q.1)*r q)/((1+I*Complex.exp (-(q.1 0))*r q)*(1+I*Complex.exp (-(q.1 1))*r q))) (0,z)
    apply ContDiffAt.div
    · fun_prop
    · fun_prop
    · simpa only [r,Pi.zero_apply,neg_zero,Complex.exp_zero,mul_one] using mul_ne_zero (sc i j).2 (sc i j).2
  apply contDiffAt_pi.mpr;intro u
  cases u with
  | inl i=>exact ContDiffAt.mul (by fun_prop) (contDiffAt_prod (fun j _=>piece i j))
  | inr j=>exact ContDiffAt.mul (by fun_prop) (contDiffAt_prod (fun i _=>piece i j))
def Germ {N:ℕ}(k:ℕ)(z:Point N)(b:Mass→Point N):Prop:=
  b 0=z ∧ AnalyticAt ℂ b 0 ∧ (∀ᶠ p in 𝓝 (0:Mass),∀u,rows k p (b p) u=1) ∧
    ∀ᶠ q:Mass×Point N in 𝓝 (0,z),(∀u,rows k q.1 q.2 u=1)↔b q.1=q.2
theorem analytic_vacuum {N k:ℕ}(hk:0<k){z:Point N}(s:z∈solutionSet N k)(w:handleAt k z≠0):∃b:Mass→Point N,Germ k z b:=by
  obtain ⟨R,sc⟩:=solution_domain hk s
  have H:=analytic_system (k:=k) R.1 sc
  let r:=ContinuousLinearMap.inr ℂ Mass (Point N)
  let d:=fderiv ℂ (system k) (0,z)
  have dF:HasFDerivAt (system k) d (0,z):=(H.differentiableAt (by decide)).hasFDerivAt
  have dr:HasFDerivAt (fun y=>system k (r y)) (d.comp r) z:=dF.comp z r.hasFDerivAt
  have e:(fun y=>system k (r y))=multiplicative k:=by change rows k 0=multiplicative k;exact rows_zero k
  rw [e] at dr
  have inv:(d.comp r).IsInvertible:=by rw [←dr.fderiv];exact nonsingular_bethe_fderiv R.1 sc (weight_nonsingular w)
  have b0:=H.implicitFunction_apply_self (by decide) inv
  have bH:=H.contDiffAt_implicitFunction (by decide) inv
  have F:=H.eventually_apply_implicitFunction (by decide) inv
  have U:=(H.hasStrictFDerivAt_fderiv (by decide)).eventually_apply_eq_iff_implicitFunctionOfProdDomain inv
  have base:system k (0,z)=fun _=>1:=by change rows k 0 z=_;rw [rows_zero];exact funext s
  refine ⟨_,b0,bH.analyticAt,?_,?_⟩
  · filter_upwards [F] with p h u;rw [base] at h;exact congrFun h u
  · filter_upwards [U] with q h;rw [base] at h
    exact Iff.trans ⟨fun h=>funext h,fun h=>congrFun h⟩ h
#print axioms analytic_vacuum
end AdS4CFT3.Twisted.AlgebraicBethe.Flavor
