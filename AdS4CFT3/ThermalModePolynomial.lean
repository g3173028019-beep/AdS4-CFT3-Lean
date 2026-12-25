import AdS4CFT3.ThermalFrobenius
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Algebra.Polynomial.Derivative

/-! Complex terminating Gauss modes and their nonvanishing second-endpoint
values, needed to produce honest source-free Eddington–Finkelstein waves.
The recurrence here is complex (the horizon momentum shifts its parameters by iξ).
-/
namespace AdS4CFT3.Scalar.Thermal
open Complex Polynomial
open scoped BigOperators
noncomputable section

def modeCoefficient (a b c:ℂ):ℕ→ℂ
  | 0=>1
  | n+1 => ((a+n)*(b+n)/(((n:ℂ)+1)*(c+n)))*modeCoefficient a b c n

def modePoly (n:ℕ)(b c:ℂ):ℂ[X] := ∑ j∈Finset.range (n+1),monomial j (modeCoefficient (-(n:ℂ)) b c j)
lemma modePoly_coeff (n j:ℕ)(b c:ℂ):(modePoly n b c).coeff j=if j≤n then modeCoefficient (-(n:ℂ)) b c j else 0:=by
  classical
  unfold modePoly;simp only[finsetSum_coeff,coeff_monomial];simp [Finsupp.single_apply,Finset.mem_range]

theorem modePoly_at_zero (n:ℕ)(b c:ℂ):(modePoly n b c).eval 0=1:=by rw[←coeff_zero_eq_eval_zero,modePoly_coeff];simp[modeCoefficient]

def polyGauss (a b c:ℂ)(p:ℂ[X]):ℂ[X]:= X*p.derivative.derivative-X*(X*p.derivative.derivative)+C c*p.derivative-C (a+b+1)*(X*p.derivative)-C (a*b)*p

lemma polyGauss_coeff (a b c:ℂ)(p:ℂ[X])(n:ℕ):
    (polyGauss a b c p).coeff n=((n:ℂ)+1)*(c+n)*p.coeff (n+1)-(a+n)*(b+n)*p.coeff n :=by
  rcases n with _|_|n
  · simp only[polyGauss,coeff_add,coeff_sub,coeff_X_mul_zero,coeff_C_mul,coeff_derivative,Nat.cast_zero,zero_add];ring
  · simp only[polyGauss,coeff_add,coeff_sub,coeff_X_mul,coeff_X_mul_zero,coeff_C_mul,coeff_derivative,Nat.cast_zero,Nat.cast_succ];ring
  · simp only[polyGauss,coeff_add,coeff_sub,coeff_X_mul,coeff_C_mul,coeff_derivative,Nat.cast_succ];ring

lemma modePoly_solves (n:ℕ)(b c:ℂ)(hc:∀j:ℕ,c+(j:ℂ)≠0):polyGauss (-(n:ℂ)) b c (modePoly n b c)=0:=by
  ext j;rw[polyGauss_coeff,Polynomial.coeff_zero,modePoly_coeff,modePoly_coeff]
  rcases lt_trichotomy j n with hj|hj|hj
  · rw[if_pos (by omega),if_pos (by omega),modeCoefficient];field_simp [hc j,j.cast_add_one_ne_zero] <;> ring
  · subst j;simp
  · rw[if_neg (by omega),if_neg (by omega)];ring

/-- Reflection changes the Gauss parameter from c to a+b+1−c. -/
lemma reflected_gauss (a b c:ℂ)(p:ℂ[X]):polyGauss a b (a+b+1-c) (p.comp (1-X))=(polyGauss a b c p).comp (1-X):=by
  simp only[polyGauss,derivative_comp_one_sub_X,derivative_neg,neg_neg,add_comp,sub_comp,mul_comp,X_comp,C_comp,one_comp,map_add,map_sub,map_one];ring

/-- No regular polynomial solution can vanish at the horizon unless its
indicial recurrence there has a resonance. This replaces an assumed
hypergeometric connection identity or a separately assumed horizon datum. -/
theorem modePoly_at_one_ne (n:ℕ)(b c:ℂ)(hc:∀j:ℕ,c+(j:ℂ)≠0)
    (hr:∀j:ℕ,(-(n:ℂ)+b+1-c)+(j:ℂ)≠0):(modePoly n b c).eval 1≠0:=by
  intro h
  let p:=modePoly n b c
  let Q:=p.comp (1-X)
  let C':ℂ:= -(n:ℂ)+b+1-c
  have E:polyGauss (-(n:ℂ)) b C' Q=0:=by rw[show polyGauss (-(n:ℂ)) b C' Q=(polyGauss (-(n:ℂ)) b c p).comp (1-X) from reflected_gauss ..,modePoly_solves n b c hc];simp
  have R(j:ℕ):((j:ℂ)+1)*(C'+j)*Q.coeff (j+1)=(-(n:ℂ)+j)*(b+j)*Q.coeff j:=by
    apply sub_eq_zero.mp;rw[←polyGauss_coeff,E,Polynomial.coeff_zero]
  have Z:Q=0:=by
    ext j;simp only[Polynomial.coeff_zero];induction j with
    | zero => rw[coeff_zero_eq_eval_zero];simpa [Q,eval_comp,p] using h
    | succ j ih => have T:=R j;rw[ih,mul_zero] at T;exact (mul_eq_zero.mp T).resolve_left (mul_ne_zero j.cast_add_one_ne_zero (hr j))
  have A:=congrArg (fun v:ℂ[X]=>v.eval 1) Z
  simpa [Q,eval_comp,p,modePoly_at_zero] using A

/-- Complex polynomial, differentiated in the real radial coordinate. -/
def radialPoly (p:ℂ[X])(u:ℝ):ℂ:=p.eval (u:ℂ)
lemma radialPoly_deriv (p:ℂ[X])(u:ℝ):HasDerivAt (radialPoly p) (radialPoly p.derivative u) u:=(p.hasDerivAt (u:ℂ)).comp_ofReal
lemma radialPoly_D (p:ℂ[X]):deriv (radialPoly p)=radialPoly p.derivative:=funext fun u=>(radialPoly_deriv p u).deriv

theorem poly_ode (a b c:ℂ)(p:ℂ[X])(u:ℝ):forwardGauss a b c (radialPoly p) u=(polyGauss a b c p).eval (u:ℂ):=by
  unfold forwardGauss;rw[radialPoly_D,radialPoly_D];simp only[radialPoly,polyGauss,eval_add,eval_sub,eval_mul,eval_X,eval_C];ring

#print axioms modePoly_at_one_ne
end
end AdS4CFT3.Scalar.Thermal
