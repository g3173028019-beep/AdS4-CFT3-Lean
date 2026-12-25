import AdS4CFT3.D4FluxActualPureHopfPolynomialExpansion
import AdS4CFT3.D4FluxActualHolomorphicHaarGram
import AdS4CFT3.D4FluxActualSpinDeckDiracCovariance

/-! # Exact genuine null derivative Haar norm on holomorphic harmonics

The true positive-plane holomorphic monomial of total degree N
is represented by a null exponent e with zero negative half.
A derivative in an occupied null direction removes one unit of
the positive exponent. The actual complex-radius Haar recurrence
then gives the precise factor e_i(N+3) in the squared norm of the
null derivative, including zero for unoccupied directions.
No flat Gaussian normalization is used.
-/
noncomputable section
namespace AdS4CFT3.D4FluxActualHolomorphicNullDerivativeNorm
open D4FluxActualPureHopfPolynomialExpansion (pure_transform_monomial)
open D4FluxActualHolomorphicHaarGram (actual_pair angular_diagonal)
open D4FluxActualComplexRadiusMomentRecurrence (radialMoment radial_recurrence)
open D4FluxActualScalarNullBidegreeCount (split degree_split)
open D4FluxActualNullCoframeTransform (positive plane evenAxis oddAxis axis_cases polynomialTransform)
open D4FluxActualComplexPlaneRadialEuler (Ex even_injective even_odd_ne)
open D4FluxActualIndependentComplexPhaseWeights (mode)
open D4FluxActualSpinDeckDiracCovariance (substitution_agrees)
open D4FluxRaritaHopfPolynomialCoordinates (substitute)
open D4FluxActualHaarAmbientGradientEnergy (pairing_smul_left pairing_smul_right)
open D4FluxRealSpherePolynomialDensity (evalPoly)
open D4FluxRealSphereRotationalGreen (pair)
open D4FluxRaritaActualPolynomialOps (P)
open D4FluxRaritaWeylCliffordAlgebra (Axis)
open MvPolynomial
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 150000

theorem split_add_even (d:Axis→₀ℕ) (a:Fin 4):
    split (d+Finsupp.single (evenAxis a) 1)=
      ((split d).1+Finsupp.single a 1,(split d).2):=by
  apply Prod.ext
  · ext b
    by_cases E:b=a
    · subst b
      simp [split,Finsupp.add_apply]
    · have W:evenAxis b≠evenAxis a:=fun H=>E (even_injective H)
      simp [split,Finsupp.add_apply,Finsupp.single_apply,E,W]
  · ext b
    simp [split,Finsupp.add_apply,Finsupp.single_apply,Ne.symm (even_odd_ne a b)]

theorem negative_exponent_zero (e:Axis→₀ℕ) (H:(split e).2=0)
    (i:Axis) (hi:positive i=false):e i=0:=by
  have E:=axis_cases i
  simp [hi] at E
  have Z:=congrArg (fun x:Ex=>x (plane i)) H
  simpa [split,E] using Z

theorem actual_monomial_norm (e:Axis→₀ℕ) (H:(split e).2=0):
    pair (evalPoly (substitute (monomial e (1:ℂ)))) (evalPoly (substitute (monomial e (1:ℂ))))=
      radialMoment (split e).1:=by
  rw [substitution_agrees,pure_transform_monomial e 1 H,one_smul,actual_pair,angular_diagonal]

/-- Exact scalar derivative norm in physical round Haar measure. -/
theorem actual_null_derivative_norm (e:Axis→₀ℕ) (H:(split e).2=0) (i:Axis):
    pair (evalPoly (substitute (pderiv i (monomial e (1:ℂ)))))
      (evalPoly (substitute (pderiv i (monomial e (1:ℂ)))))=
      (e i:ℂ)*((e.degree:ℂ)+3)*radialMoment (split e).1:=by
  by_cases Z:e i=0
  · rw [pderiv_monomial,Z,Nat.cast_zero,mul_zero,monomial_zero,map_zero,map_zero]
    unfold pair
    simp
  have J:positive i=true:=by
    by_contra notJ
    exact Z (negative_exponent_zero e H i (Bool.eq_false_iff.mpr notJ))
  let a:=plane i
  have I:evenAxis a=i:=by
    have E:=axis_cases i
    simpa [a,J] using E
  let d:Axis→₀ℕ:=e-Finsupp.single i 1
  have E:d+Finsupp.single i 1=e:=Finsupp.sub_add_single_one_cancel Z
  have S:=split_add_even d a
  rw [I,E] at S
  have H2:(split d).2=0:=by
    have T:=congrArg Prod.snd S
    exact T.symm.trans H
  have H1:(split e).1=(split d).1+Finsupp.single a 1:=congrArg Prod.fst S
  have DD: (split d).1.degree+1=e.degree:=by
    have T:=congrArg Finsupp.degree E
    rw [map_add,Finsupp.degree_single,degree_split d,H2] at T
    simpa using T
  have Ei:e i=(split d).1 a+1:=by
    have T:=congrArg (fun x:Axis→₀ℕ=>x i) E
    rw [Finsupp.add_apply,Finsupp.single_eq_same] at T
    have U:(split d).1 a=d i:=by simp [split,I]
    rw [U,T]
  rw [pderiv_monomial,one_mul,substitution_agrees,pure_transform_monomial d _ H2,map_smul,
    pairing_smul_left,pairing_smul_right,actual_pair,angular_diagonal]
  have C:star (e i:ℂ)=(e i:ℂ):=by simp
  rw [C]
  have R:=radial_recurrence (split d).1 a
  rw [←H1] at R
  -- Write the recurrence without division before multiplying by the
  -- extra exponent factor from the derivative norm.
  have N:((split d).1.degree:ℂ)+4≠0:=by exact_mod_cast (by omega:(split d).1.degree+4≠0)
  have RR:((e.degree:ℂ)+3)*radialMoment (split e).1=(e i:ℂ)*radialMoment (split d).1:=by
    rw [←DD]
    push_cast
    rw [R,Ei]
    push_cast
    field_simp [N] <;>ring
  calc
    _=(e i:ℂ)*((e i:ℂ)*radialMoment (split d).1):=by ring
    _=_:=by rw [←RR];ring

end D4FluxActualHolomorphicNullDerivativeNorm
#print axioms AdS4CFT3.D4FluxActualHolomorphicNullDerivativeNorm.actual_null_derivative_norm
