import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Tactic
/-!
# Half-integral two-variable Mellin moments of sphere localization

For the shift (x+1/2)_i (y-1/2)_j in half-Mellin variables,
the interaction of the three beta pairs is one beta integral with
second parameter 1. This is not the product of two independent
one-variable Barnes moments: the denominator depends on i+j.
-/
namespace AdS4CFT3.MellinContactSphereHalfMoments
open Real
def poch {K:Type*} [Ring K] (x:K):ℕ→K
  | 0=>1
  | n+1=>poch x n*(x+n)
def basis (i j:ℕ):ℚ:=2*poch (1/2:ℚ) (i+1)*poch (1/2:ℚ) j/(i+j+3/2:ℚ)
noncomputable def betaValue (i j:ℕ):ℝ:=
  2*sqrt π*Gamma (3/2+i)*Gamma (1/2+j)*Gamma (1/2)*
    (Gamma (i+j+3/2)*Gamma 1/Gamma (i+j+3/2+1))

theorem halfGamma (n:ℕ):Gamma (1/2+n)=((poch (1/2:ℚ) n:ℚ):ℝ)*sqrt π:=by
  induction n with
  | zero=>simpa [poch] using Gamma_one_half_eq
  | succ n ih=>
    rw [Nat.cast_succ,show (1/2:ℝ)+(n+1)=1/2+n+1 by ring,
      Gamma_add_one (by positivity),ih,poch]
    push_cast
    ring

theorem collapse (i j:ℕ):betaValue i j=(basis i j:ℝ)*π^2:=by
  have h : (0:ℝ) < (i:ℝ)+j+3/2 := by positivity
  have g:Gamma ((i:ℝ)+j+3/2)≠0:=(Gamma_pos_of_pos h).ne'
  unfold betaValue basis
  rw [Gamma_add_one h.ne',Gamma_one,Gamma_one_half_eq,
    show (3/2:ℝ)+i=1/2+(i+1:ℕ) by push_cast;ring,
    halfGamma (i+1),halfGamma j]
  have C:Gamma ((i:ℝ)+j+3/2)*1/(((i:ℝ)+j+3/2)*Gamma ((i:ℝ)+j+3/2))=
      1/((i:ℝ)+j+3/2):=by field_simp
  rw [C]
  push_cast
  have R:(sqrt π)^4=π^2:=by rw [show 4=2*2 by norm_num,pow_mul,Real.sq_sqrt pi_pos.le]
  calc _=(2*((poch (1/2:ℚ) (i+1):ℚ):ℝ)*((poch (1/2:ℚ) j:ℚ):ℝ)/((i:ℝ)+j+3/2))*(sqrt π)^4:=by ring
       _=_:=by rw [R]

/-- The mixed denominator makes joint source shifts detectable already
at bidegree (1,1). A naive product quadrature changes contact data. -/
theorem not_separable : basis 0 0*basis 1 1≠basis 0 1*basis 1 0:=by decide +kernel
#print axioms collapse
end AdS4CFT3.MellinContactSphereHalfMoments
