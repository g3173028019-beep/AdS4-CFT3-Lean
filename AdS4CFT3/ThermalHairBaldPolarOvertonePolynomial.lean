import AdS4CFT3.ThermalModePolynomial

/-!
# Exact even Gegenbauer polynomials on the compact gravitational massless saddle

A sourced conformal metric fixes the Neumann, not the Dirichlet, drive.
In x=1/r the elementary optical prefactor leaves the ultraspherical
equation. Write F(x)=p(x²); its Gauss parameter at x=0 is exactly 1/2.
For z with (z+2n)(z+2n+1)+λ=0 a solution terminating at degree n in x²
is therefore smooth and even. Both physical endpoints are nonzero:
normalization at infinity is one and nonresonance at the future horizon
follows from positivity of the compact eigenvalue, including λ<1/4.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux.Bald.Overtone
open Polynomial Complex AdS4CFT3.Scalar.Thermal
open scoped BigOperators

def rightParameter (n : ℕ) (z : ℂ) :=z+1/2+n
def kernel (n : ℕ) (z : ℂ) :=modePoly n (rightParameter n z) (1/2)
def radial (n : ℕ) (z : ℂ) (x : ℂ) :=(kernel n z).eval (x^2)
def radialD (n : ℕ) (z : ℂ) (x : ℂ) :=2*x*(kernel n z).derivative.eval (x^2)
def radialDD (n : ℕ) (z : ℂ) (x : ℂ) :=2*(kernel n z).derivative.eval (x^2)+4*x^2*(kernel n z).derivative.derivative.eval (x^2)

theorem regular_zero (n : ℕ) (z : ℂ) : radial n z 0=1 ∧ radialD n z 0=0 := by
  simp [radial,radialD,kernel,modePoly_at_zero]

theorem complex_jets (n : ℕ) (z x : ℂ) :
    HasDerivAt (radial n z) (radialD n z x) x ∧ HasDerivAt (radialD n z) (radialDD n z x) x := by
  let P:=kernel n z;have X:HasDerivAt (fun x : ℂ=>x^2) (2*x) x:=by
    apply ((hasDerivAt_id' x).fun_pow 2).congr_deriv;ring
  have v:=(P.hasDerivAt _).comp x X;have g:=(P.derivative.hasDerivAt _).comp x X
  constructor
  · apply v.congr_deriv;dsimp [radialD,P];ring
  · apply (((hasDerivAt_id' x).const_mul 2).fun_mul g).congr_deriv
    dsimp [radialDD,P];ring

theorem no_resonance (n : ℕ) {z : ℂ} {lam : ℝ} (lp : 0<lam)
    (root : (z+2*n)*(z+2*n+1)+(lam:ℂ)=0) (j : ℕ) : z+1+j≠0 := by
  intro h
  have eq:z= -1-j:=by linear_combination h
  rw [eq] at root
  have r:(-1-(j:ℝ)+2*(n:ℝ))*(-1-(j:ℝ)+2*(n:ℝ)+1)+lam=0:=by exact_mod_cast root
  by_cases e:2*n≤j
  · have t:2*(n:ℝ)≤(j:ℝ):=by exact_mod_cast e
    nlinarith [mul_nonneg_of_nonpos_of_nonpos (by linarith : -1-(j:ℝ)+2*n≤0) (by linarith : -1-(j:ℝ)+2*n+1≤0)]
  · have t:(j:ℕ)+1≤2*n:=by omega
    have v:(j:ℝ)+1≤2*(n:ℝ):=by exact_mod_cast t
    nlinarith [mul_nonneg (by linarith : 0≤ -1-(j:ℝ)+2*n) (by linarith : 0≤ -1-(j:ℝ)+2*n+1)]

theorem regular_one (n : ℕ) {z : ℂ} {lam : ℝ} (lp : 0<lam)
    (root : (z+2*n)*(z+2*n+1)+(lam:ℂ)=0) : radial n z 1≠0 := by
  have half (j : ℕ) : (1/2:ℂ)+j≠0:=by
    have p:=Complex.ofReal_ne_zero.mpr (show (1/2:ℝ)+j≠0 by positivity)
    push_cast at p
    exact p
  have K:=modePoly_at_one_ne n (rightParameter n z) (1/2) half (fun j=>by
    rw [show -(n:ℂ)+rightParameter n z+1-1/2=z+1 by dsimp [rightParameter];ring]
    exact no_resonance n lp root j)
  simpa only [radial,kernel,one_pow] using K

theorem Gegenbauer (n : ℕ) {z lam : ℂ}
    (root : (z+2*n)*(z+2*n+1)+lam=0) (x : ℂ) :
    (1-x^2)*radialDD n z x-2*(z+1)*x*radialD n z x-(lam+z*(z+1))*radial n z x=0 := by
  have half (j : ℕ) : (1/2:ℂ)+j≠0:=by
    have p:=Complex.ofReal_ne_zero.mpr (show (1/2:ℝ)+j≠0 by positivity)
    push_cast at p
    exact p
  have O:=congrArg (fun p : ℂ[X]=>p.eval (x^2)) (modePoly_solves n (rightParameter n z) (1/2) half)
  change (polyGauss (-(n:ℂ)) (rightParameter n z) (1/2) (modePoly n (rightParameter n z) (1/2))).eval (x^2)=(0:ℂ[X]).eval (x^2) at O
  simp only [polyGauss,eval_add,eval_sub,eval_mul,eval_X,eval_C,eval_zero] at O
  simp only [radial,radialDD,radialD,kernel,rightParameter] at O ⊢
  linear_combination (norm:=ring_nf) 4*O-((modePoly n (z+1/2+n) (1/2)).eval (x^2))*root

/-- At the regular singular horizon this cancellation makes (J−H)/f
finite in the original metric, not only in the scalar master. -/
theorem horizon_identity (n : ℕ) {z lam : ℂ} (root : (z+2*n)*(z+2*n+1)+lam=0) :
    2*(z+1)*radialD n z 1+(lam+z*(z+1))*radial n z 1=0 := by
  have e:=Gegenbauer n root 1
  simp only [one_pow,sub_self,zero_mul,zero_sub,mul_one] at e
  linear_combination -e

#print axioms regular_one
#print axioms Gegenbauer
end AdS4CFT3.Scalar.Thermal.Polar.Flux.Bald.Overtone
