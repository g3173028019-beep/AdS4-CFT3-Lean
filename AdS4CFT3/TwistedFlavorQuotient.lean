import AdS4CFT3.TwistedFlavorResponse
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
/-! # Exact Weyl-invariant coordinates on the flavor-vacuum germ
s=(m₁+m₂)/2, a=(m₁−m₂)/2 and b=m₃+s. The genuine finite Bethe
holonomies are complex analytic in (s, cosh a−1, cosh b−1), not just
stationary under the two splitting directions at the symmetric point.
This includes their nonlinear mixed terms and identifies the natural
coordinates for their separately even quadratic responses. -/
noncomputable section
namespace AdS4CFT3.Twisted.AlgebraicBethe.Flavor
open Complex Finset Filter
open scoped Topology ContDiff
def raw (s a b:ℂ):Mass:=![s+a,s-a,-s+b]
def invariant (s a b:ℂ):Mass:=![s,Complex.cosh a-1,Complex.cosh b-1]
def reducedKernel (p:Mass)(u:ℂ):ℂ:=let z:=Complex.exp (-(p 0))*u
  ((1-I*z)^2-2*I*z*p 2)/((1+I*z)^2+2*I*z*p 1)
private theorem pair_n (x a:ℂ):(1-I*(Complex.exp a*x))*(1-I*(Complex.exp (-a)*x))=(1-I*x)^2-2*I*x*(Complex.cosh a-1):=by
  have e:Complex.exp a*Complex.exp (-a)=1:=by rw [←Complex.exp_add];simp
  unfold Complex.cosh;linear_combination (I*x)^2*e
private theorem pair_p (x a:ℂ):(1+I*(Complex.exp (-a)*x))*(1+I*(Complex.exp a*x))=(1+I*x)^2+2*I*x*(Complex.cosh a-1):=by
  have e:Complex.exp a*Complex.exp (-a)=1:=by rw [←Complex.exp_add];simp
  unfold Complex.cosh;linear_combination (I*x)^2*e
theorem kernel_invariants (s a b z:ℂ):kernel (raw s a b) z=reducedKernel (invariant s a b) z:=by
  have h4:fourth (raw s a b)= -s+(-b):=by simp [fourth,raw];ring
  unfold kernel reducedKernel;rw [h4]
  change ((1-I*Complex.exp (-s+b)*z)*(1-I*Complex.exp (-s+-b)*z))/((1+I*Complex.exp (-(s+a))*z)*(1+I*Complex.exp (-(s-a))*z))=_
  rw [show -(s+a)= -s+-a by ring,show -(s-a)= -s+a by ring]
  simp only [Complex.exp_add]
  change _=((1-I*(Complex.exp (-s)*z))^2-2*I*(Complex.exp (-s)*z)*(Complex.cosh b-1))/((1+I*(Complex.exp (-s)*z))^2+2*I*(Complex.exp (-s)*z)*(Complex.cosh a-1))
  rw [←pair_n,←pair_p];ring
def reducedRows {N:ℕ}(k:ℕ)(p:Mass)(z:Point N)(u:Cartan N):ℂ:=z u^k*(match u with
  | .inl i=>∏j,reducedKernel p (z (high j)/z (low i))
  | .inr j=>∏i,reducedKernel p (z (high j)/z (low i)))
theorem rows_invariants {N:ℕ}(k:ℕ)(s a b:ℂ)(z:Point N):rows k (raw s a b) z=reducedRows k (invariant s a b) z:=by
  funext u;cases u <;>simp only [rows,reducedRows,kernel_invariants]
theorem reduced_zero {N:ℕ}(k:ℕ):reducedRows (N:=N) k 0=multiplicative k:=by
  have h(v:ℂ):reducedKernel 0 v=FiniteBethe.hyper v:=by simp [reducedKernel,FiniteBethe.hyper]
  funext z u;cases u <;>simp only [reducedRows,multiplicative,h]
def reducedSystem {N:ℕ}(k:ℕ)(q:Mass×Point N):Point N:=reducedRows k q.1 q.2
theorem reduced_smooth {N k:ℕ}{z:Point N}(nz:∀u,z u≠0)(sc:noScatteringZero z):ContDiffAt ℂ ω (reducedSystem k) (0,z):=by
  have piece(i j:Fin N):ContDiffAt ℂ ω (fun q:Mass×Point N=>reducedKernel q.1 (q.2 (high j)/q.2 (low i))) (0,z):=by
    let v:=fun q:Mass×Point N=>Complex.exp (-(q.1 0))*(q.2 (high j)/q.2 (low i))
    have c:ContDiffAt ℂ ω v (0,z):=by dsimp [v];fun_prop (disch:=exact nz _)
    change ContDiffAt ℂ ω (fun q:Mass×Point N=>((1-I*v q)^2-2*I*v q*q.1 2)/((1+I*v q)^2+2*I*v q*q.1 1)) (0,z)
    apply ContDiffAt.div
    · fun_prop
    · fun_prop
    · simpa [v] using pow_ne_zero 2 (sc i j).2
  apply contDiffAt_pi.mpr;intro u;cases u with
  | inl i=>exact ContDiffAt.mul (by fun_prop) (contDiffAt_prod (fun j _=>piece i j))
  | inr j=>exact ContDiffAt.mul (by fun_prop) (contDiffAt_prod (fun i _=>piece i j))
def ReducedGerm {N:ℕ}(k:ℕ)(z:Point N)(b:Mass→Point N):Prop:=b 0=z ∧ AnalyticAt ℂ b 0 ∧ ∀ᶠ p in 𝓝 (0:Mass),∀u,reducedRows k p (b p) u=1
theorem reduced_germ {N k:ℕ}(hk:0<k){z:Point N}(s:z∈solutionSet N k)(w:handleAt k z≠0):∃b:Mass→Point N,ReducedGerm k z b:=by
  obtain ⟨R,sc⟩:=solution_domain hk s
  have H:=reduced_smooth (k:=k) R.1 sc
  let r:=ContinuousLinearMap.inr ℂ Mass (Point N)
  let d:=fderiv ℂ (reducedSystem k) (0,z)
  have dF:HasFDerivAt (reducedSystem k) d (0,z):=(H.differentiableAt (by decide)).hasFDerivAt
  have dr:HasFDerivAt (fun y=>reducedSystem k (r y)) (d.comp r) z:=dF.comp z r.hasFDerivAt
  have e:(fun y=>reducedSystem k (r y))=multiplicative k:=reduced_zero k
  rw [e] at dr
  have inv:(d.comp r).IsInvertible:=by rw [←dr.fderiv];exact nonsingular_bethe_fderiv R.1 sc (weight_nonsingular w)
  have base:reducedSystem k (0,z)=fun _=>1:=by change reducedRows k 0 z=_;rw [reduced_zero];exact funext s
  refine ⟨_,H.implicitFunction_apply_self (by decide) inv,(H.contDiffAt_implicitFunction (by decide) inv).analyticAt,?_⟩
  filter_upwards [H.eventually_apply_implicitFunction (by decide) inv] with p h u;rw [base] at h;exact congrFun h u
def rchart (p:Mass):Mass:=raw (p 0) (p 1) (p 2)
def ichart (p:Mass):Mass:=invariant (p 0) (p 1) (p 2)
theorem rchart_zero:rchart 0=0:=by funext i;fin_cases i <;>simp [rchart,raw]
theorem ichart_zero:ichart 0=0:=by funext i;fin_cases i <;>simp [ichart,invariant]
theorem rchart_cont:Continuous rchart:=by apply continuous_pi;intro i;fin_cases i <;>simp [rchart,raw] <;>fun_prop
theorem ichart_cont:Continuous ichart:=by apply continuous_pi;intro i;fin_cases i <;>simp [ichart,invariant] <;>fun_prop
theorem exact_factor_germ {N k:ℕ}{z:Point N}{b c:Mass→Point N}(B:Germ k z b)(C:ReducedGerm k z c):
    (fun p=>b (rchart p))=ᶠ[𝓝 0] (fun p=>c (ichart p)):=by
  have i:Tendsto ichart (𝓝 0) (𝓝 0):=by simpa only [ichart_zero] using ichart_cont.tendsto (0:Mass)
  have r:Tendsto rchart (𝓝 0) (𝓝 0):=by simpa only [rchart_zero] using rchart_cont.tendsto (0:Mass)
  have c0:Tendsto c (𝓝 0) (𝓝 z):=by simpa only [C.1] using C.2.1.continuousAt.tendsto
  have pair:=r.prodMk_nhds (c0.comp i)
  filter_upwards [pair.eventually B.2.2.2,i.eventually C.2.2] with p unq sol
  apply unq.mp;intro u;exact (congrFun (rows_invariants k (p 0) (p 1) (p 2) (c (ichart p))) u).trans (sol u)
#print axioms kernel_invariants
#print axioms exact_factor_germ
end AdS4CFT3.Twisted.AlgebraicBethe.Flavor
