import AdS4CFT3.M2DunklFiniteCollectiveHamiltonian
/-! # Removing the translating center in the finite-N radial oscillator
The genuine interacting quadratic is p₂−p₁²/N. Its commutator with
the physical radial Hamiltonian has a traceless Euler term plus a
rank- and parameter-dependent scalar. The center plane is removed
before assigning the relative lowest weight. -/
noncomputable section
open scoped Classical
namespace AdS4CFT3.M2DunklFinite
open Finset MvPolynomial
variable {N:ℕ}
def uniformDerivative (P:Wave N):Wave N:=∑i:Fin N,pderiv i P
def centerCoefficient (N:ℕ):Wave N:=C (N:ℂ)⁻¹
def interactingRadius (N:ℕ):Wave N:=powerSum N 2-centerCoefficient N*(powerSum N 1)^2
def interactingEuler (F:Wave N):Wave N:=euler F-centerCoefficient N*powerSum N 1*uniformDerivative F

theorem radius_normalized [NeZero N]:(N:Wave N)*centerCoefficient N=1:=by
  have hn:(N:ℂ)≠0:=by exact_mod_cast NeZero.ne N
  rw [centerCoefficient,←C_eq_natCast,←map_mul,mul_inv_cancel₀ hn,map_one]

theorem radial_sub (c:ℂ)(P Q:Wave N):radialLaplacian c (P-Q)=radialLaplacian c P-radialLaplacian c Q:=by
  simp only [radialLaplacian,map_sub,Finset.sum_sub_distrib]

theorem radial_constant_mul (c a:ℂ)(P:Wave N):radialLaplacian c (C a*P)=C a*radialLaplacian c P:=by
  have one(i:Fin N)(F:Wave N):D c i (C a*F)=C a*D c i F:=by
    rw [←scalar_as_constant,map_smul,scalar_as_constant]
  simp only [radialLaplacian,one,←Finset.mul_sum]

theorem linear_trace_slope (i:Fin N):pderiv i (powerSum N 1)=1:=by
  simpa using power_gradient 0 i

theorem linear_trace_harmonic (c:ℂ):radialLaplacian c (powerSum N 1)=0:=by
  have k(i:Fin N):D c i (1:Wave N)=0:=by
    change D c i (C (1:ℂ))=0
    rw [acts_on_invariants _ _ _ (fun g=>MvPolynomial.rename_C g 1),pderiv_C]
  simp only [radialLaplacian,acts_on_invariants _ _ _ (powers_are_invariant _),linear_trace_slope,
    k,Finset.sum_const_zero]

theorem central_square_spectrum (c:ℂ):radialLaplacian c ((powerSum N 1)^2)=2*(N:Wave N):=by
  rw [pow_two,physical_radial_product _ _ _ (powers_are_invariant _) (powers_are_invariant _)]
  simp only [linear_trace_harmonic,linear_trace_slope,mul_zero,zero_mul,zero_add,one_mul,
    Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one]

theorem central_square_contact (c:ℂ)(F:Wave N)(inv:F.IsSymmetric):
    radialLaplacian c ((powerSum N 1)^2*F)-(powerSum N 1)^2*radialLaplacian c F=
      2*(N:Wave N)*F+4*powerSum N 1*uniformDerivative F:=by
  have sq:((powerSum N 1)^2).IsSymmetric:=fun g=>by rw [map_pow,powers_are_invariant _ g]
  rw [physical_radial_product _ _ _ sq inv,central_square_spectrum]
  simp only [pderiv_pow,linear_trace_slope,one_mul,mul_one,Nat.reduceSub,pow_one,mul_assoc,
    ←Finset.mul_sum,uniformDerivative];ring

/-- Removing the center yields the genuine scalar
2(N−1)(1−cN), not the unprojected 2N(1−c(N−1)). -/
theorem full_relative_oscillator [NeZero N](c:ℂ)(F:Wave N)(inv:F.IsSymmetric):
    radialLaplacian c (interactingRadius N*F)-interactingRadius N*radialLaplacian c F=
      4*interactingEuler F+2*((N:Wave N)-1)*(1-C c*(N:Wave N))*F:=by
  unfold interactingRadius interactingEuler
  have sq:=central_square_contact c F inv
  have full:=oscillator_contact c F inv
  rw [sub_mul,radial_sub,mul_assoc (centerCoefficient N),centerCoefficient,radial_constant_mul]
  change radialLaplacian c (powerSum N 2*F)-centerCoefficient N*radialLaplacian c ((powerSum N 1)^2*F)-
    (powerSum N 2-centerCoefficient N*(powerSum N 1)^2)*radialLaplacian c F=_
  linear_combination (norm := (unfold centerCoefficient;ring)) full-centerCoefficient N*sq-2*F*(radius_normalized (N:=N))

/-- On translation-invariant observables the differential term is
the ordinary Euler degree; no lowest-weight state in the functional
integral has been presumed. -/
theorem centered_radial_weight [NeZero N](c:ℂ)(F:Wave N)(inv:F.IsSymmetric)(rel:uniformDerivative F=0):
    radialLaplacian c (interactingRadius N*F)-interactingRadius N*radialLaplacian c F=
      4*euler F+2*((N:Wave N)-1)*(1-C c*(N:Wave N))*F:=by
  rw [full_relative_oscillator c F inv,interactingEuler,rel,mul_zero,sub_zero]

#print axioms full_relative_oscillator
#print axioms centered_radial_weight
end AdS4CFT3.M2DunklFinite

