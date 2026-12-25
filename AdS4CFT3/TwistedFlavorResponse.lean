import AdS4CFT3.TwistedFlavorVacua
/-! # Rank-one flavor response of all finite admissible equal-mass Bethe roots
Differentiation of the four distinct chiral factors at fixed holonomies
shows that only h₁+h₂ enters. Differentiating the actual implicit vacuum
germ gives the response of all holonomies through the ordinary Bethe
Jacobian, with no extra continuum saddle or small-complex-phase premise. -/
noncomputable section
namespace AdS4CFT3.Twisted.AlgebraicBethe.Flavor
open Complex Finset Filter
open scoped Topology ContDiff
def bary (h:Mass):ℂ:=h 0+h 1
def line (h:Mass)(t:ℂ):Mass:=t • h
theorem fourth_line (h:Mass)(t:ℂ):fourth (line h t)=t*fourth h:=by simp [fourth,line,Pi.smul_apply,smul_eq_mul];ring
theorem line_deriv (h:Mass):HasDerivAt (line h) h 0:=by apply hasDerivAt_pi.mpr;intro i;change HasDerivAt (fun t:ℂ=>t*h i) (h i) 0;simpa using (hasDerivAt_id' (0:ℂ)).mul_const (h i)
private def minus (v h t:ℂ):ℂ:=1-I*Complex.exp (t*h)*v
private def plus (v h t:ℂ):ℂ:=1+I*Complex.exp (t*(-h))*v
private theorem md (v h:ℂ):HasDerivAt (minus v h) (-I*h*v) 0:=by
  unfold minus
  have d:HasDerivAt (fun t:ℂ=>Complex.exp (t*h)) h 0:=by simpa using ((hasDerivAt_id' (0:ℂ)).mul_const h).cexp
  apply (((d.const_mul I).mul_const v).const_sub 1).congr_deriv;ring
private theorem pd (v h:ℂ):HasDerivAt (plus v h) (-I*h*v) 0:=by
  unfold plus
  have d:HasDerivAt (fun t:ℂ=>Complex.exp (t*(-h))) (-h) 0:=by simpa using ((hasDerivAt_id' (0:ℂ)).mul_const (-h)).cexp
  apply (((d.const_mul I).mul_const v).const_add 1).congr_deriv;ring
theorem kernel_response (h:Mass){v:ℂ}(m:1-I*v≠0)(p:1+I*v≠0):
    HasDerivAt (fun t=>kernel (line h t) v) (FiniteBethe.hyper v*(-bary h/2*scatter v)) 0:=by
  have form:(fun t=>kernel (line h t) v)=fun t=>minus v (h 2) t*minus v (fourth h) t/(plus v (h 0) t*plus v (h 1) t):=by
    funext t;unfold kernel minus plus;rw [fourth_line];simp [line,Pi.smul_apply,smul_eq_mul]
  have d:=((md v (h 2)).mul (md v (fourth h))).div ((pd v (h 0)).mul (pd v (h 1))) (by simp [plus,p])
  rw [form];apply d.congr_deriv
  simp only [Pi.mul_apply,minus,plus,zero_mul,Complex.exp_zero,mul_one,FiniteBethe.hyper,bary,scatter,fourth]
  field_simp [m,p];ring
theorem finite_score {A:Type*}(U:Finset A)(f:A→ℂ→ℂ)(v:A→ℂ)(d:∀a∈U,HasDerivAt (f a) (f a 0*v a) 0):
    HasDerivAt (fun t=>∏a∈U,f a t) ((∏a∈U,f a 0)*(∑a∈U,v a)) 0:=by
  classical
  induction U using Finset.induction_on with
  | empty=>simp [hasDerivAt_const]
  | @insert a s h ih=>
    have H:=d a (mem_insert_self ..)
    have R:=ih (fun j hj=>d j (mem_insert_of_mem hj))
    simp only [prod_insert h,sum_insert h];apply (H.mul R).congr_deriv;ring
def sumG {N:ℕ}(z:Point N)(u:Cartan N):ℂ:=match u with
  | .inl i=>∑j,G z i j
  | .inr j=>∑i,G z i j
theorem row_partial {N k:ℕ}{z:Point N}(h:Mass)(sc:noScatteringZero z)(u:Cartan N):
    HasDerivAt (fun t=>rows k (line h t) z u) (multiplicative k z u*(-bary h/2*sumG z u)) 0:=by
  let f:=fun (i j:Fin N)(t:ℂ)=>kernel (line h t) (z (high j)/z (low i))
  have f0(i j:Fin N): f i j 0=FiniteBethe.hyper (z (high j)/z (low i)):=by simp [f,line,kernel_zero]
  have D(i j:Fin N):HasDerivAt (f i j) (f i j 0*(-bary h/2*G z i j)) 0:=by rw [f0];exact kernel_response h (sc i j).1 (sc i j).2
  cases u with
  | inl i=>
    apply ((finite_score univ (fun j=>f i j) (fun j=> -bary h/2*G z i j) (fun j _=>D i j)).const_mul (z (low i)^k)).congr_deriv
    simp only [f0,←Finset.mul_sum,sumG,multiplicative,low];ring
  | inr j=>
    apply ((finite_score univ (fun i=>f i j) (fun i=> -bary h/2*G z i j) (fun i _=>D i j)).const_mul (z (high j)^k)).congr_deriv
    simp only [f0,←Finset.mul_sum,sumG,multiplicative,high];ring
theorem partial_mass {N k:ℕ}{z:Point N}(h:Mass)(nz:∀u,z u≠0)(sc:noScatteringZero z)(u:Cartan N):
    fderiv ℂ (system k) (0,z) (h,0) u=multiplicative k z u*(-bary h/2*sumG z u):=by
  have D:HasDerivAt (fun t:ℂ=>(line h t,z)) (h,0) 0:=(line_deriv h).prodMk (hasDerivAt_const ..)
  have H:=(analytic_system (k:=k) nz sc).differentiableAt (by decide)
  have C:HasDerivAt (fun t=>system k (line h t,z)) (fderiv ℂ (system k) (0,z) (h,0)) 0:=
    H.hasFDerivAt.comp_hasDerivAt_of_eq 0 D (by simp [line])
  exact (hasDerivAt_pi.mp C u).unique (row_partial h sc u)
theorem partial_hol {N k:ℕ}{z:Point N}(v:Point N)(nz:∀u,z u≠0)(sc:noScatteringZero z):
    fderiv ℂ (system k) (0,z) (0,v)=fderiv ℂ (multiplicative k) z v:=by
  let r:=ContinuousLinearMap.inr ℂ Mass (Point N)
  have H:=(analytic_system (k:=k) nz sc).differentiableAt (by decide)
  have C:HasFDerivAt (fun y=>system k (r y)) ((fderiv ℂ (system k) (0,z)).comp r) z:=H.hasFDerivAt.comp z r.hasFDerivAt
  have e:(fun y=>system k (r y))=multiplicative k:=rows_zero k
  rw [e] at C;exact congrArg (fun f:Point N→L[ℂ]Point N=>f v) C.fderiv.symm
theorem genuine_flavor_response {N k:ℕ}{z:Point N}{b:Mass→Point N}(hk:0<k)(s:z∈solutionSet N k)(B:Germ k z b)(h:Mass):
    (ordinaryAt k z).mulVec (fun u=>fderiv ℂ b 0 h u/z u)=fun u=>bary h/2*sumG z u:=by
  obtain ⟨nz,sc⟩:=solution_domain hk s
  let v:=fderiv ℂ b 0 h
  have cd:HasDerivAt (fun t:ℂ=>b (line h t)) v 0:=B.2.1.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 (line_deriv h) (by simp [line])
  have path:HasDerivAt (fun t:ℂ=>(line h t,b (line h t))) (h,v) 0:=(line_deriv h).prodMk cd
  have H:=(analytic_system (k:=k) nz.1 sc).differentiableAt (by decide)
  have result:=H.hasFDerivAt.comp_hasDerivAt_of_eq (0:ℂ) path (by simp [line,B.1])
  have const:(fun t:ℂ=>system k (line h t,b (line h t)))=ᶠ[𝓝 0] fun _=>(fun _:Cartan N=>(1:ℂ)):=by
    have ct:Tendsto (line h) (𝓝 0) (𝓝 0):=by simpa [line] using (line_deriv h).continuousAt.tendsto
    filter_upwards [ct.eventually B.2.2.1] with t e;exact funext e
  have zer:fderiv ℂ (system k) (0,z) (h,v)=0:=result.unique ((hasDerivAt_const ..).congr_of_eventuallyEq const)
  rw [show (h,v)=(h,0)+(0,v) by simp,map_add,partial_hol v nz.1 sc] at zer
  have uv:(fun u=>z u*(v u/z u))=v:=by funext u;field_simp [nz.1]
  have j:=genuine_fderiv k z (fun u=>v u/z u) nz.1 sc
  rw [uv] at j;funext u;rw [←j];have eq:=congrFun zer u
  simp only [Pi.add_apply,partial_mass h nz.1 sc u,s u,one_mul,Pi.zero_apply] at eq
  change fderiv ℂ (multiplicative k) z v u=_;linear_combination eq
theorem splitting_stationary {N k:ℕ}{z:Point N}{b:Mass→Point N}(hk:0<k)(s:z∈solutionSet N k)(w:handleAt k z≠0)(B:Germ k z b){h:Mass}(split:bary h=0):
    fderiv ℂ b 0 h=0:=by
  have H:=genuine_flavor_response hk s B h
  simp only [split,zero_div,zero_mul] at H
  have inj:Function.Injective (ordinaryAt k z).mulVec:=Matrix.mulVec_injective_iff_isUnit.mpr ((ordinaryAt k z).isUnit_iff_isUnit_det.mpr (isUnit_iff_ne_zero.mpr (weight_nonsingular w)))
  have zer:(fun u=>fderiv ℂ b 0 h u/z u)=0:=inj (H.trans (Matrix.mulVec_zero _).symm)
  funext u;have q:=congrFun zer u;exact (div_eq_zero_iff.mp q).resolve_right ((solution_domain hk s).1.1 u)
#print axioms genuine_flavor_response
#print axioms splitting_stationary
end AdS4CFT3.Twisted.AlgebraicBethe.Flavor
