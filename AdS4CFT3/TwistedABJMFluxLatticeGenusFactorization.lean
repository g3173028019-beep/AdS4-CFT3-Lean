import AdS4CFT3.TwistedABJMFullAllGenusQuotientSum
/-! # Exact independent flux generators and the genuine all-genus handle

The integral twist obeys n₀+n₁+n₂+n₃=2(1−g).
Choose the reference twist supported on flavor zero,
and the three primitive magnetic differences
e_a−e₀, a=1,2,3. For one active vacuum the genuine
Ramond weight has the exact semisimple TQFT form

Z_{g,n}(v) = K(v)^(g−1) χ₁(v)^n₁ χ₂(v)^n₂ χ₃(v)^n₃,
K = G M₀/(M₁M₂M₃), χ_a = M₀/M_a.

Here G and all M_a are the true microscopic gauge and
Ramond lift products, not an abstract assigned handle.
K is the actual genus-two reference weight and each χ
the actual genus-one primitive magnetic insertion.
Since these defining weights satisfy the twist balance,
their gauge-lift and Weyl independence follows from the
existing original physical orbital weight theorem. -/
noncomputable section
open scoped Classical
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Finset

def referenceGenusTwoTwist:Fin 4→ℤ:=![-2,0,0,0]
def primitiveMagneticTwist(i:Fin 3):Fin 4→ℤ:=
  ![-1,if i=0 then 1 else 0,if i=1 then 1 else 0,if i=2 then 1 else 0]

theorem reference_genus_two_twist_balanced:
    ∑a:Fin 4,referenceGenusTwoTwist a=2*(1-(2:ℤ)):=by
  simp [referenceGenusTwoTwist,Fin.sum_univ_four]

theorem primitive_magnetic_twist_balanced(i:Fin 3):
    ∑a:Fin 4,primitiveMagneticTwist i a=2*(1-(1:ℤ)):=by
  fin_cases i <;> norm_num [primitiveMagneticTwist,Fin.sum_univ_four]

def scalarPhysicalHandle(G:ℂ)(M:Flavors):ℂ:=G*M 0*(M 1)⁻¹*(M 2)⁻¹*(M 3)⁻¹

def scalarMagneticCharacter(M:Flavors)(i:Fin 3):ℂ:=M 0/M i.succ

theorem scalar_reference_genus_two_weight(G:ℂ)(M:Flavors):
    G^((2:ℤ)-1)*∏a:Fin 4,(M a)^(1-(2:ℤ)-referenceGenusTwoTwist a)=scalarPhysicalHandle G M:=by
  norm_num [Fin.prod_univ_four,referenceGenusTwoTwist,scalarPhysicalHandle]
  ring

theorem scalar_primitive_magnetic_weight(G:ℂ)(M:Flavors)(i:Fin 3):
    G^((1:ℤ)-1)*∏a:Fin 4,(M a)^(1-(1:ℤ)-primitiveMagneticTwist i a)=scalarMagneticCharacter M i:=by
  fin_cases i <;> norm_num [Fin.prod_univ_four,primitiveMagneticTwist,scalarMagneticCharacter,div_eq_mul_inv] <;> ring

theorem actual_scalar_flux_genus_factorization(G:ℂ)(M:Flavors)(n:Fin 4→ℤ)(g:ℕ)
    (B:∑a:Fin 4,n a=2*(1-(g:ℤ)))(nm:∀a,M a≠0):
    G^((g:ℤ)-1)*∏a:Fin 4,(M a)^(1-(g:ℤ)-n a)=
      (scalarPhysicalHandle G M)^((g:ℤ)-1)*(scalarMagneticCharacter M 0)^(n 1)*
      (scalarMagneticCharacter M 1)^(n 2)*(scalarMagneticCharacter M 2)^(n 3):=by
  let t:ℤ:=(g:ℤ)-1
  have E:1-(g:ℤ)=-t:=by unfold t;omega
  rw [E,Fin.prod_univ_four]
  rw [Fin.sum_univ_four] at B
  have N:-t-n 0=t+n 1+n 2+n 3:=by unfold t;omega
  have H(a:Fin 4):(M a)^(-t-n a)=(M a)^(-t)*(M a)^(-n a):=by
    rw [←zpow_add₀ (nm a)]
    congr 1
  change G^t*_= _
  unfold scalarPhysicalHandle scalarMagneticCharacter
  change _=(G*M 0*(M 1)⁻¹*(M 2)⁻¹*(M 3)⁻¹)^t*(M 0/M 1)^(n 1)*(M 0/M 2)^(n 2)*(M 0/M 3)^(n 3)
  simp only [mul_zpow,inv_zpow,div_zpow,H 1,H 2,H 3,N,zpow_add₀ (nm 0),zpow_neg,div_eq_mul_inv]
  ring

def quotientReferenceHandle {N k:ℕ}{τ:ℂ}{Y:Flavors}
    (ny:∀a,Y a≠0)(B:balanced Y)(H:Flavors)(c:ActiveQuotientPoint N k τ Y):ℂ:=
  quotientOrbitalWeight 2 referenceGenusTwoTwist ny B H c

def quotientMagneticCharacter {N k:ℕ}{τ:ℂ}{Y:Flavors}
    (ny:∀a,Y a≠0)(B:balanced Y)(H:Flavors)(i:Fin 3)(c:ActiveQuotientPoint N k τ Y):ℂ:=
  quotientOrbitalWeight 1 (primitiveMagneticTwist i) ny B H c

theorem quotient_reference_handle_nonzero {N k:ℕ}{τ:ℂ}{Y H:Flavors}
    (ny:∀a,Y a≠0)(B:balanced Y)(L:PhysicalHalfLift Y H)(c:ActiveQuotientPoint N k τ Y):
    quotientReferenceHandle ny B H c≠0:=
  actual_active_integer_flux_weight_nonzero 2 referenceGenusTwoTwist L (activeQuotientRepresentative ny B c).property

theorem quotient_magnetic_character_nonzero {N k:ℕ}{τ:ℂ}{Y H:Flavors}
    (ny:∀a,Y a≠0)(B:balanced Y)(L:PhysicalHalfLift Y H)(i:Fin 3)(c:ActiveQuotientPoint N k τ Y):
    quotientMagneticCharacter ny B H i c≠0:=
  actual_active_integer_flux_weight_nonzero 1 (primitiveMagneticTwist i) L (activeQuotientRepresentative ny B c).property

theorem actual_quotient_flux_genus_factorization {N k:ℕ}{τ:ℂ}{Y H:Flavors}
    (ny:∀a,Y a≠0)(B:balanced Y)(L:PhysicalHalfLift Y H)(g:ℕ)(n:Fin 4→ℤ)
    (Bn:∑a:Fin 4,n a=2*(1-(g:ℤ)))(c:ActiveQuotientPoint N k τ Y):
    quotientOrbitalWeight g n ny B H c=
      (quotientReferenceHandle ny B H c)^((g:ℤ)-1)*
        (quotientMagneticCharacter ny B H 0 c)^(n 1)*
        (quotientMagneticCharacter ny B H 1 c)^(n 2)*
        (quotientMagneticCharacter ny B H 2 c)^(n 3):=by
  let z:CoeffPoint N:=(activeQuotientRepresentative ny B c).val
  let G:=physicalGaugeFactor k τ Y z
  let M:=liftedMatterProducts H (chosenLowerGaugeLift z) (chosenUpperGaugeLift z)
  have R:configurationRegular Y (lowerTuple z) (upperTuple z):=(activeQuotientRepresentative ny B c).property.1.2.2.1
  have nm:∀a,M a≠0:=liftedMatterProducts_nonzero L (chosenLowerGaugeLift_square z)
    (chosenUpperGaugeLift_square z) R.1 R.2.1 (fun i j=>regular_homogeneous_edge (R.1 i) (R.2.2 i j))
  change G^((g:ℤ)-1)*∏a:Fin 4,(M a)^(1-(g:ℤ)-n a)=_
  have K:quotientReferenceHandle ny B H c=scalarPhysicalHandle G M:=scalar_reference_genus_two_weight G M
  have Eig (i:Fin 3):quotientMagneticCharacter ny B H i c=scalarMagneticCharacter M i:=scalar_primitive_magnetic_weight G M i
  rw [K,Eig 0,Eig 1,Eig 2]
  exact actual_scalar_flux_genus_factorization G M n g Bn nm

#print axioms actual_scalar_flux_genus_factorization
#print axioms actual_quotient_flux_genus_factorization
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
