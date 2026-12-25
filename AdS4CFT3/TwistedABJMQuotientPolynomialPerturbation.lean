import AdS4CFT3.TwistedABJMActiveQuotientOrbits
/-! # Polynomial-coordinate deformation of actual active Bethe zeros
The universal monic remainder coefficients are literal multivariate
polynomials of the 2N symmetric coefficients. At any nonsingular
quotient zero the standard IFT gives a persistent root after a
common pure-leading deformation t·c_u^D. The deformation is
auxiliary and not identified with a physical mass change. It
allows a finite-dimensional interpolation count of the entire
active quotient spectrum without needing all singular algebraic
zeros to be isolated. -/
noncomputable section
open scoped Classical Polynomial Topology ContDiff
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Finset Filter
variable {N:ℕ}

def quotientRowPolynomial(k:ℕ)(τ:ℂ)(Y:Flavors)(u:CoeffIndex N):MvPolynomial (CoeffIndex N) ℂ:=
  match u with
  | .inl i=>(quotientLowerR k (fun a=>MvPolynomial.C (Y a)) (fun a=>MvPolynomial.C ((Y a)⁻¹))
      (MvPolynomial.X:CoeffIndex N→MvPolynomial (CoeffIndex N) ℂ)).coeff i.val
  | .inr j=>(quotientUpperR k (MvPolynomial.C τ) (fun a=>MvPolynomial.C (Y a)) (fun a=>MvPolynomial.C ((Y a)⁻¹))
      (MvPolynomial.X:CoeffIndex N→MvPolynomial (CoeffIndex N) ℂ)).coeff j.val

theorem quotientRowPolynomial_eval(k:ℕ)(τ:ℂ)(Y:Flavors)(c:CoeffPoint N)(u:CoeffIndex N):
    MvPolynomial.eval c (quotientRowPolynomial k τ Y u)=quotientRows k τ Y c u:=by
  rcases u with i|j
  · exact (quotientLowerR_coefficient_polynomial k Y c i.val).symm
  · exact (quotientUpperR_coefficient_polynomial k τ Y c j.val).symm

def quotientDegreeBox(N k:ℕ)(τ:ℂ)(Y:Flavors):ℕ:=
  (∑u:CoeffIndex N,(quotientRowPolynomial k τ Y u).totalDegree)+1

theorem quotientRowPolynomial_degree_lt(k:ℕ)(τ:ℂ)(Y:Flavors)(u:CoeffIndex N):
    (quotientRowPolynomial k τ Y u).totalDegree<quotientDegreeBox N k τ Y:=by
  unfold quotientDegreeBox
  have H: (quotientRowPolynomial k τ Y u).totalDegree≤∑v:CoeffIndex N,(quotientRowPolynomial k τ Y v).totalDegree:=
    Finset.single_le_sum (f:=fun v:CoeffIndex N=>(quotientRowPolynomial k τ Y v).totalDegree) (fun _ _=>Nat.zero_le _) (mem_univ u)
  omega

def perturbedQuotientRows(k D:ℕ)(τ:ℂ)(Y:Flavors)(p:ℂ×CoeffPoint N):CoeffPoint N:=
  fun u=>quotientRows k τ Y p.2 u+p.1*(p.2 u)^D

theorem perturbed_quotient_contDiff(k D:ℕ)(τ:ℂ)(Y:Flavors):
    ContDiff ℂ 2 (perturbedQuotientRows (N:=N) k D τ Y):=by
  apply contDiff_pi.mpr
  intro u
  have A:ContDiff ℂ 2 (fun p:ℂ×CoeffPoint N=>quotientRows k τ Y p.2 u):=
    (contDiff_apply ℂ (fun _ : CoeffIndex N=>ℂ) u).comp ((quotient_rows_contDiff k τ Y).comp contDiff_snd)
  have B:ContDiff ℂ 2 (fun p:ℂ×CoeffPoint N=>p.1*(p.2 u)^D):=by fun_prop
  exact A.add B

theorem active_quotient_pureleading_perturbation {k D:ℕ}{τ:ℂ}{Y:Flavors}
    (c:CoeffPoint N)(Z:quotientRows k τ Y c=0)(Q:(quotientJacobian k τ Y c).det≠0):
    ∃v:ℂ→CoeffPoint N,
      Tendsto v (𝓝 0) (𝓝 c)∧
      (∀ᶠt:ℂ in 𝓝 0,∀u,quotientRows k τ Y (v t) u+t*(v t u)^D=0):=by
  let f:=perturbedQuotientRows (N:=N) k D τ Y
  let p:ℂ×CoeffPoint N:=(0,c)
  have smooth:ContDiffAt ℂ 2 f p:=(perturbed_quotient_contDiff k D τ Y).contDiffAt
  have E:(fun v:CoeffPoint N=>f (0,v))=quotientRows k τ Y:=by
    funext v u
    simp [f,perturbedQuotientRows]
  have d:HasFDerivAt (fun v:CoeffPoint N=>f (0,v))
    ((fderiv ℂ f p).comp (ContinuousLinearMap.inr ℂ ℂ (CoeffPoint N))) c:=
    (smooth.differentiableAt (by norm_num)).hasFDerivAt.comp c (hasFDerivAt_prodMk_right (𝕜:=ℂ) (0:ℂ) c)
  have vert:(fderiv ℂ f p).comp (ContinuousLinearMap.inr ℂ ℂ (CoeffPoint N))=
      fderiv ℂ (quotientRows k τ Y) c:=by rw [←E];exact d.fderiv.symm
  have inv:((fderiv ℂ f p).comp (ContinuousLinearMap.inr ℂ ℂ (CoeffPoint N))).IsInvertible:=by
    rw [vert]
    exact quotient_derivative_invertible k τ Y c Q
  let G:=smooth.implicitFunction (by norm_num) inv
  have E0:G 0=c:=smooth.implicitFunction_apply_self (by norm_num) inv
  have T:Tendsto G (𝓝 0) (𝓝 c):=by
    have C:ContinuousAt G (0:ℂ):=(smooth.contDiffAt_implicitFunction (by norm_num) inv).continuousAt
    simpa only [E0] using C.tendsto
  have Z0:f p=0:=by
    change f (0,c)=0
    rw [congrFun E c,Z]
  refine ⟨G,T,?_⟩
  filter_upwards [smooth.eventually_apply_implicitFunction (by norm_num) inv] with t h
  have A:f (t,G t)=0:=h.trans Z0
  intro u
  exact congrFun A u

#print axioms active_quotient_pureleading_perturbation
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
