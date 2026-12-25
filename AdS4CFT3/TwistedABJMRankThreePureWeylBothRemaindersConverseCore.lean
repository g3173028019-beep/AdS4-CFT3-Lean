import AdS4CFT3.TwistedABJMRankThreePureWeylBothRemainders
import AdS4CFT3.TwistedABJMQuotientRootRealization
/-! # Converse algebraic primitives for the full normalized rank-three test

Scaling a polynomial variable by a nonzero complex number
is an automorphism, so complete characteristic divisibility
can be transferred in either direction, including every
root multiplicity. Conversely, both actual original
characteristic divisibilities imply zero symmetric quotient
rows without any injectivity assumption. Every monic
symmetric cubic over ℂ realizes its elementary symmetric
coordinates as genuine three complex roots, with the
specified multiplicities. These are the precise primitives
needed to reconstruct actual quotient roots from the two
normalized remainder systems. -/
noncomputable section
open scoped Classical
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Finset Polynomial

theorem polynomial_nonzero_scale_comp_dvd_iff {a:ℂ}(na:a≠0)(p q:ℂ[X]):
    p.comp (C a*X)∣q.comp (C a*X)↔p∣q:=by
  constructor
  · rintro ⟨w,E⟩
    have H:=congrArg (fun P:ℂ[X]=>P.comp (C a⁻¹*X)) E
    have A:(C a*X).comp (C a⁻¹*X)=X:=by
      rw [mul_comp,C_comp,X_comp,←mul_assoc,←C_mul,mul_inv_cancel₀ na,C_1,one_mul]
    change (q.comp (C a*X)).comp (C a⁻¹*X)=
      (p.comp (C a*X)*w).comp (C a⁻¹*X) at H
    rw [mul_comp,comp_assoc,comp_assoc,A,comp_X,comp_X] at H
    exact ⟨_,H⟩
  · rintro ⟨w,E⟩
    exact ⟨w.comp (C a*X),by rw [E,mul_comp]⟩

theorem scaled_full_divisibility_converse
    {a m:ℂ}(na:a≠0)(nm:m≠0)(p q pr qr:ℂ[X])
    (P:p.comp (C a*X)=C (a^3)*pr)
    (Q:C m*q.comp (C a*X)=C (a^6)*qr)
    (D:pr∣qr):p∣q:=by
  apply (polynomial_nonzero_scale_comp_dvd_iff na p q).mp
  rw [P]
  have E:pr∣C (a^6)*qr:=dvd_mul_of_dvd_right D _
  rw [←Q] at E
  have I:IsUnit (C m:ℂ[X]):=isUnit_C.mpr (isUnit_iff_ne_zero.mpr nm)
  obtain ⟨w,W⟩:=I.dvd_mul_left.mp E
  refine ⟨C ((a^3)⁻¹)*w,?_⟩
  rw [W]
  have A:(C (a^3):ℂ[X])*C ((a^3)⁻¹)=1:=by rw [←C_mul,mul_inv_cancel₀ (pow_ne_zero _ na),C_1]
  calc
    _=pr*w:=rfl
    _=(C (a^3)*C ((a^3)⁻¹))*pr*w:=by rw [A,one_mul]
    _=_:=by ring

theorem actual_full_original_divisibility_implies_quotient_zero
    {N k:ℕ}{τ:ℂ}{Y:Flavors}(ny:∀a,Y a≠0)(B:balanced Y)(z:CoeffPoint N)
    (L:characteristic (lowerTuple z)∣lowerRowPolynomial k Y (upperTuple z))
    (U:characteristic (upperTuple z)∣upperRowPolynomial k τ Y (lowerTuple z)):
    quotientRows k τ Y (coefficientMap z)=0:=by
  rw [genuine_lower_characteristic_row k ny B,Fintype.card_fin] at L
  rw [genuine_upper_characteristic_row k τ ny,Fintype.card_fin] at U
  have I:IsUnit (C ((Y 0*Y 1)^N):ℂ[X]):=isUnit_C.mpr
    (isUnit_iff_ne_zero.mpr (pow_ne_zero _ (mul_ne_zero (ny 0) (ny 1))))
  have U':characteristic (upperTuple z)∣symmetricUpper k N τ Y (characteristic (lowerTuple z)):=
    I.dvd_mul_left.mp U
  have A:=(modByMonic_eq_zero_iff_dvd (characteristic_monic (lowerTuple z))).mpr L
  have C':=(modByMonic_eq_zero_iff_dvd (characteristic_monic (upperTuple z))).mpr U'
  funext u
  rcases u with i|j
  · change (quotientLowerR k Y (fun a=>(Y a)⁻¹) (coefficientMap z)).coeff i=0
    rw [quotientLower_coefficientMap,A,coeff_zero]
  · change (quotientUpperR k τ Y (fun a=>(Y a)⁻¹) (coefficientMap z)).coeff j=0
    rw [quotientUpper_coefficientMap,C',coeff_zero]

theorem rank_three_symmetric_cubic_realization(s1 s2 s3:ℂ):
    ∃r:Fin 3→ℂ,ratioSymmOne r=s1∧ratioSymmTwo r=s2∧ratioSymmThree r=s3:=by
  let p:=rankThreeSymmetricCubic s1 s2 s3
  have dm:p.natDegree=3:=by unfold p rankThreeSymmetricCubic;compute_degree!
  have mp:p.Monic:=by
    apply monic_of_natDegree_le_of_coeff_eq_one 3 dm.le
    simp [p,rankThreeSymmetricCubic,coeff_C_mul,coeff_X_pow]
  obtain ⟨r,H,_,_⟩:=monic_polynomial_root_realization p mp dm
  rw [rank_three_characteristic_symmetric_cubic] at H
  have E1:=congrArg (fun P:ℂ[X]=>P.coeff 2) H
  have E2:=congrArg (fun P:ℂ[X]=>P.coeff 1) H
  have E3:=congrArg (fun P:ℂ[X]=>P.coeff 0) H
  simp [p,rankThreeSymmetricCubic,coeff_C_mul,coeff_X_pow] at E1 E2 E3
  exact ⟨r,E1,E2,E3⟩

#print axioms actual_full_original_divisibility_implies_quotient_zero
#print axioms rank_three_symmetric_cubic_realization
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
