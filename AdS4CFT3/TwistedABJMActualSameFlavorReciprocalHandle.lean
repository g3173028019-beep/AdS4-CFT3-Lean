import AdS4CFT3.TwistedABJMActualSameFlavorReciprocalRows
import AdS4CFT3.TwistedABJMActualAllGenusCenterAction
/-! Exact signed universal g=3 original weight under the same-flavor
reciprocal node swap. The raw chiral and Cartan powers cancel exactly,
not after taking norms; the vector-Weyl factors and determinant are
identical up to the two node labels. At a fixed topological source
this is a sign-preserving symmetry, even on non-anti-fixed mixed roots. -/
noncomputable section
open scoped Classical Matrix
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Finset
variable {N k:ℕ}{Y:Flavors}{τ c:ℂ}

theorem actual_reciprocal_chiralNumerator(ny:∀a,Y a≠0)(B:balanced Y)(c:ℂ)(z:CoeffPoint N):
    chiralNumerator Y (lowerTuple (actualSameFlavorReciprocalPoint Y c z))
      (upperTuple (actualSameFlavorReciprocalPoint Y c z))=
      ((actualSameFlavorPairProduct Y*c^2)^2)^(N*N)*chiralNumerator Y (lowerTuple z) (upperTuple z):=by
  unfold chiralNumerator
  simp_rw [actual_same_flavor_reciprocal_point_lower,actual_same_flavor_reciprocal_point_upper,
    actual_same_flavor_reciprocal_chiral Y ny B c]
  simp only [prod_mul_distrib,prod_const,card_univ,Fintype.card_fin,←pow_mul]
  rw [show (∏i:Fin N,∏j:Fin N,fourChirals Y (lowerTuple z j) (upperTuple z i))=
    ∏i:Fin N,∏j:Fin N,fourChirals Y (lowerTuple z i) (upperTuple z j) from prod_comm]
  rw [Nat.mul_assoc]

theorem actual_reciprocal_cartanWeight (Y:Flavors)(c:ℂ)(z:CoeffPoint N):
    cartanWeight (lowerTuple (actualSameFlavorReciprocalPoint Y c z))
      (upperTuple (actualSameFlavorReciprocalPoint Y c z))=
      (actualSameFlavorPairProduct Y*c^2)^(N*N)*cartanWeight (lowerTuple z) (upperTuple z):=by
  unfold cartanWeight
  simp_rw [actual_same_flavor_reciprocal_point_lower,actual_same_flavor_reciprocal_point_upper]
  simp only [Fintype.card_fin]
  simp_rw [show ∀i:Fin N,c*upperTuple z i*(actualSameFlavorPairProduct Y*c*lowerTuple z i)=
    (actualSameFlavorPairProduct Y*c^2)*(lowerTuple z i*upperTuple z i) by intro i;ring,
    mul_pow,prod_mul_distrib,prod_const,card_univ,Fintype.card_fin,←pow_mul]
  rw [Nat.mul_assoc]

theorem actual_reciprocal_fullDenominator(ny:∀a,Y a≠0)(nc:c≠0)(z:CoeffPoint N):
    fullDenominator (lowerTuple (actualSameFlavorReciprocalPoint Y c z))
      (upperTuple (actualSameFlavorReciprocalPoint Y c z))=
      (actualSameFlavorPairProduct Y*c^2)^(N*N)*fullDenominator (lowerTuple z) (upperTuple z):=by
  have K:actualSameFlavorPairProduct Y≠0:=mul_ne_zero (ny 0) (ny 1)
  unfold fullDenominator
  rw [actual_reciprocal_cartanWeight]
  change (actualSameFlavorPairProduct Y*c^2)^(N*N)*cartanWeight (lowerTuple z) (upperTuple z)*
    (vectorWeyl (fun i=>c*upperTuple z i)*vectorWeyl (fun j=>actualSameFlavorPairProduct Y*c*lowerTuple z j))=_
  rw [actual_vectorWeyl_center_scale nc,actual_vectorWeyl_center_scale (mul_ne_zero K nc)]
  ring

theorem actual_same_flavor_reciprocal_handle(ny:∀a,Y a≠0)(B:balanced Y)(nc:c≠0)(nt:τ≠0)(C:c^k=τ)
    (z:CoeffPoint N)(R:configurationRegular Y (lowerTuple z) (upperTuple z))(S:solutions k τ Y (lowerTuple z) (upperTuple z)):
    handleElement k (actualSameFlavorReciprocalTau k Y τ) Y (lowerTuple (actualSameFlavorReciprocalPoint Y c z))
      (upperTuple (actualSameFlavorReciprocalPoint Y c z))=handleElement k τ Y (lowerTuple z) (upperTuple z):=by
  let K:=actualSameFlavorPairProduct Y*c^2
  have K0:K≠0:=mul_ne_zero (mul_ne_zero (ny 0) (ny 1)) (pow_ne_zero _ nc)
  unfold handleElement
  rw [actual_same_flavor_reciprocal_Jacobian_det ny B nc nt C z R S,actual_reciprocal_chiralNumerator ny B c z,
    actual_reciprocal_fullDenominator ny nc z]
  change (-1:ℂ)^(Fintype.card (Fin N)^2)*(originalJacobian k τ Y (lowerTuple z) (upperTuple z)).det^2*
    ((K^2)^(N*N)*chiralNumerator Y (lowerTuple z) (upperTuple z))/
      (K^(N*N)*fullDenominator (lowerTuple z) (upperTuple z))^2=_
  have G:∀(a b d p:ℂ),p≠0→a*(p^2*b)/(p*d)^2=a*b/d^2:=by
    intro a b d p hp
    rw [show a*(p^2*b)=p^2*(a*b) by ring,mul_pow,mul_div_mul_left _ _ (pow_ne_zero 2 hp)]
  rw [show (K^2)^(N*N)=(K^(N*N))^2 by rw [←pow_mul,←pow_mul,Nat.mul_comm 2]]
  exact G _ _ _ _ (pow_ne_zero _ K0)

theorem actual_same_flavor_reciprocal_active(ny:∀a,Y a≠0)(B:balanced Y)(nc:c≠0)(nt:τ≠0)(C:c^k=τ)
    {z:CoeffPoint N}(V:ActiveOriginalVacuum k τ Y z):
    ActiveOriginalVacuum k (actualSameFlavorReciprocalTau k Y τ) Y (actualSameFlavorReciprocalPoint Y c z):=by
  refine ⟨actual_same_flavor_reciprocal_regular_vacuum ny B nc nt C V.1,?_⟩
  rw [actual_same_flavor_reciprocal_handle ny B nc nt C z V.1.2.2.1 V.1.2.2.2]
  exact V.2

theorem actual_same_flavor_reciprocal_tau_fixed_iff(ny:∀a,Y a≠0)(nt:τ≠0):
    actualSameFlavorReciprocalTau k Y τ=τ↔(actualSameFlavorPairProduct Y)^k*τ^2=1:=by
  have H:actualSameFlavorPairProduct Y≠0:=mul_ne_zero (ny 0) (ny 1)
  unfold actualSameFlavorReciprocalTau
  constructor
  · intro E
    have F:=congrArg (fun a:ℂ=>a*(actualSameFlavorPairProduct Y^k*τ)) E
    rw [inv_mul_cancel₀ (mul_ne_zero (pow_ne_zero k H) nt)] at F
    linear_combination -F
  · intro E
    apply mul_right_cancel₀ (mul_ne_zero (pow_ne_zero k H) nt)
    rw [inv_mul_cancel₀ (mul_ne_zero (pow_ne_zero k H) nt)]
    linear_combination -E

#print axioms actual_same_flavor_reciprocal_handle
#print axioms actual_same_flavor_reciprocal_active
#print axioms actual_same_flavor_reciprocal_tau_fixed_iff
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
