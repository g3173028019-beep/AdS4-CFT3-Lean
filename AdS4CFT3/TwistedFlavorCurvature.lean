import AdS4CFT3.TwistedFlavorQuotient
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.FDeriv.Analytic
/-! # The quadratic flavor-splitting susceptibility of a genuine Bethe orbit
The first nontrivial SU(2) splitting response is obtained from the actual
finite four-chiral equations, not a formal large-rank ansatz. -/
noncomputable section
namespace AdS4CFT3.Twisted.AlgebraicBethe.Flavor
open Complex Finset Filter
open scoped Topology ContDiff
def axis (num:Bool):Mass:=if num then ![0,0,1] else ![0,1,0]
def splitScore (num:Bool)(v:ℂ):ℂ:= -2*I*v/(if num then (1-I*v)^2 else (1+I*v)^2)
def splitForce {N:ℕ}(num:Bool)(z:Point N)(u:Cartan N):ℂ:=match u with
  | .inl i=>∑j,splitScore num (z (high j)/z (low i))
  | .inr j=>∑i,splitScore num (z (high j)/z (low i))
theorem invariant_axis (num:Bool)(t:ℂ):ichart (line (axis num) t)=line (axis num) (Complex.cosh t-1):=by
  funext i;cases num <;>fin_cases i <;>simp [ichart,invariant,line,axis,Pi.smul_apply,smul_eq_mul]
private theorem reduced_pair_jet (num:Bool){v:ℂ}(m:1-I*v≠0)(p:1+I*v≠0):
    HasDerivAt (fun t=>reducedKernel (line (axis num) t) v) (FiniteBethe.hyper v*splitScore num v) 0:=by
  have lin:HasDerivAt (fun t:ℂ=>2*I*v*t) (2*I*v) 0:=by simpa using (hasDerivAt_id' (0:ℂ)).const_mul (2*I*v)
  cases num with
  | false=>
    have e:(fun t=>reducedKernel (line (axis false) t) v)=fun t=>(1-I*v)^2/((1+I*v)^2+2*I*v*t):=by funext t;simp [reducedKernel,line,axis,Pi.smul_apply,smul_eq_mul]
    rw [e];simp only [splitScore,Bool.false_eq_true,ite_false]
    apply ((hasDerivAt_const (0:ℂ) ((1-I*v)^2)).div (lin.const_add ((1+I*v)^2)) (by simp [p])).congr_deriv
    simp only [zero_mul,mul_zero,add_zero,zero_sub,FiniteBethe.hyper];field_simp [p] <;>ring
  | true=>
    have e:(fun t=>reducedKernel (line (axis true) t) v)=fun t=>((1-I*v)^2-2*I*v*t)/(1+I*v)^2:=by funext t;simp [reducedKernel,line,axis,Pi.smul_apply,smul_eq_mul]
    rw [e];simp only [splitScore,ite_true]
    apply ((lin.const_sub ((1-I*v)^2)).div_const ((1+I*v)^2)).congr_deriv
    unfold FiniteBethe.hyper;field_simp [m,p]
private theorem space_partial {N k:ℕ}{z:Point N}(v:Point N)(nz:∀u,z u≠0)(sc:noScatteringZero z):
    fderiv ℂ (reducedSystem k) (0,z) (0,v)=fderiv ℂ (multiplicative k) z v:=by
  let r:=ContinuousLinearMap.inr ℂ Mass (Point N)
  have H:=(reduced_smooth (k:=k) nz sc).differentiableAt (by decide)
  have C:HasFDerivAt (fun y=>reducedSystem k (r y)) ((fderiv ℂ (reducedSystem k) (0,z)).comp r) z:=H.hasFDerivAt.comp z r.hasFDerivAt
  have e:(fun y=>reducedSystem k (r y))=multiplicative k:=reduced_zero k
  rw [e] at C;exact congrArg (fun f:Point N→L[ℂ]Point N=>f v) C.fderiv.symm
theorem axis_partial {N k:ℕ}{z:Point N}(num:Bool)(nz:∀u,z u≠0)(sc:noScatteringZero z)(u:Cartan N):
    fderiv ℂ (reducedSystem k) (0,z) (axis num,0) u=multiplicative k z u*splitForce num z u:=by
  let f:=fun (i j:Fin N)(t:ℂ)=>reducedKernel (line (axis num) t) (z (high j)/z (low i))
  have f0(i j:Fin N):f i j 0=FiniteBethe.hyper (z (high j)/z (low i)):=by simp [f,line,reducedKernel,FiniteBethe.hyper]
  have D(i j:Fin N):HasDerivAt (f i j) (f i j 0*splitScore num (z (high j)/z (low i))) 0:=by rw [f0];exact reduced_pair_jet num (sc i j).1 (sc i j).2
  have path:HasDerivAt (fun t:ℂ=>(line (axis num) t,z)) (axis num,0) 0:=(line_deriv _).prodMk (hasDerivAt_const ..)
  have H:=(reduced_smooth (k:=k) nz sc).differentiableAt (by decide)
  have C:HasDerivAt (fun t=>reducedSystem k (line (axis num) t,z)) (fderiv ℂ (reducedSystem k) (0,z) (axis num,0)) 0:=H.hasFDerivAt.comp_hasDerivAt_of_eq 0 path (by simp [line])
  apply (hasDerivAt_pi.mp C u).unique
  cases u with
  | inl i=>
    apply ((finite_score univ (fun j=>f i j) (fun j=>splitScore num (z (high j)/z (low i))) (fun j _=>D i j)).const_mul (z (low i)^k)).congr_deriv
    simp only [f0,multiplicative,splitForce,low];ring
  | inr j=>
    apply ((finite_score univ (fun i=>f i j) (fun i=>splitScore num (z (high j)/z (low i))) (fun i _=>D i j)).const_mul (z (high j)^k)).congr_deriv
    simp only [f0,multiplicative,splitForce,high];ring
theorem invariant_susceptibility {N k:ℕ}{z:Point N}{c:Mass→Point N}(hk:0<k)(s:z∈solutionSet N k)(C:ReducedGerm k z c)(num:Bool):
    (ordinaryAt k z).mulVec (fun u=>fderiv ℂ c 0 (axis num) u/z u)=fun u=> -splitForce num z u:=by
  obtain ⟨R,sc⟩:=solution_domain hk s
  let h:=axis num;let v:=fderiv ℂ c 0 h
  have cd:HasDerivAt (fun t:ℂ=>c (line h t)) v 0:=C.2.1.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 (line_deriv h) (by simp [line])
  have path:HasDerivAt (fun t:ℂ=>(line h t,c (line h t))) (h,v) 0:=(line_deriv h).prodMk cd
  have H:=(reduced_smooth (k:=k) R.1 sc).differentiableAt (by decide)
  have result:=H.hasFDerivAt.comp_hasDerivAt_of_eq (0:ℂ) path (by simp [line,C.1])
  have const:(fun t:ℂ=>reducedSystem k (line h t,c (line h t)))=ᶠ[𝓝 0] fun _=>(fun _:Cartan N=>(1:ℂ)):=by
    have ct:Tendsto (line h) (𝓝 0) (𝓝 0):=by simpa [line] using (line_deriv h).continuousAt.tendsto
    filter_upwards [ct.eventually C.2.2] with t e;exact funext e
  have zer:fderiv ℂ (reducedSystem k) (0,z) (h,v)=0:=result.unique ((hasDerivAt_const ..).congr_of_eventuallyEq const)
  rw [show (h,v)=(h,0)+(0,v) by simp,map_add,space_partial v R.1 sc] at zer
  have uv:(fun u=>z u*(v u/z u))=v:=by funext u;field_simp [R.1]
  have j:=genuine_fderiv k z (fun u=>v u/z u) R.1 sc
  rw [uv] at j;funext u;rw [←j];have eq:=congrFun zer u
  simp only [Pi.add_apply,h,axis_partial num R.1 sc u,s u,one_mul,Pi.zero_apply] at eq
  change fderiv ℂ (multiplicative k) z v u=_;linear_combination eq
private theorem cosh_jet (f:ℂ→ℂ)(hf:AnalyticAt ℂ f 0):
    iteratedDeriv 2 (fun t=>f (Complex.cosh t-1)) 0=deriv f 0:=by
  let x:=fun t:ℂ=>Complex.cosh t-1
  have xd(t:ℂ):HasDerivAt x (Complex.sinh t) t:=(Complex.hasDerivAt_cosh t).sub_const 1
  have x0:x 0=0:=by simp [x]
  have ct:Tendsto x (𝓝 0) (𝓝 0):=by simpa only [x0] using (xd 0).continuousAt.tendsto
  have e:deriv (fun t=>f (x t))=ᶠ[𝓝 0] (fun t=>deriv f (x t)*Complex.sinh t):=by
    filter_upwards [ct.eventually hf.eventually_analyticAt] with t h
    exact (h.differentiableAt.hasDerivAt.comp t (xd t)).deriv
  have df:HasDerivAt (fun t=>deriv f (x t)) (deriv (deriv f) 0*Complex.sinh 0) 0:=hf.deriv.differentiableAt.hasDerivAt.comp_of_eq 0 (xd 0) x0.symm
  change iteratedDeriv (1+1) (fun t=>f (x t)) 0=_
  rw [iteratedDeriv_succ,iteratedDeriv_one,e.deriv_eq];have d:= (df.mul (Complex.hasDerivAt_sinh 0)).deriv
  change deriv (fun t=>deriv f (x t)*Complex.sinh t) 0=_ at d;simpa [x0] using d
/-- Scalar even-composition jet used for physical observables as well as holonomies. -/
theorem cosh_composition_second (f:ℂ→ℂ)(hf:AnalyticAt ℂ f 0):
    iteratedDeriv 2 (fun t=>f (Complex.cosh t-1)) 0=deriv f 0:=cosh_jet f hf
theorem true_splitting_curvature {N k:ℕ}{z:Point N}{b:Mass→Point N}(hk:0<k)(s:z∈solutionSet N k)(w:handleAt k z≠0)(B:Germ k z b)(num:Bool):
    (ordinaryAt k z).mulVec (fun u=>iteratedDeriv 2 (fun t=>b (rchart (line (axis num) t)) u) 0/z u)=fun u=> -splitForce num z u:=by
  obtain ⟨c,C⟩:=reduced_germ hk s w
  have ct:Tendsto (line (axis num)) (𝓝 0) (𝓝 0):=by simpa [line] using (line_deriv (axis num)).continuousAt.tendsto
  have fac:=ct.eventually (exact_factor_germ B C)
  have eq(u:Cartan N):iteratedDeriv 2 (fun t=>b (rchart (line (axis num) t)) u) 0=fderiv ℂ c 0 (axis num) u:=by
    let f:=fun t:ℂ=>c (line (axis num) t) u
    have fA:AnalyticAt ℂ f 0:=by
      have l:AnalyticAt ℂ (line (axis num)) 0:=by unfold line;fun_prop
      have cA:AnalyticAt ℂ (fun t=>c (line (axis num) t)) 0:=by apply AnalyticAt.comp;simpa [line] using C.2.1;exact l
      exact (analyticAt_pi_iff.mp cA) u
    have ev:(fun t=>b (rchart (line (axis num) t)) u)=ᶠ[𝓝 0] fun t=>f (Complex.cosh t-1):=by
      filter_upwards [fac] with t H;change b (rchart (line _ t))=c (ichart (line _ t)) at H
      rw [invariant_axis] at H;exact congrFun H u
    have fd:HasDerivAt (fun t=>c (line (axis num) t)) (fderiv ℂ c 0 (axis num)) 0:=C.2.1.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 (line_deriv _) (by simp [line])
    exact (ev.iteratedDeriv_eq 2).trans ((cosh_jet f fA).trans (hasDerivAt_pi.mp fd u).deriv)
  simp_rw [eq];exact invariant_susceptibility hk s C num
#print axioms invariant_susceptibility
#print axioms true_splitting_curvature
end AdS4CFT3.Twisted.AlgebraicBethe.Flavor

