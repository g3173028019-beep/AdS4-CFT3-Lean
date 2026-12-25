import AdS4CFT3.TwistedABJMRankOneExplicitQuotientPolynomials
/-! # Explicit abelian quotient determinant identity modulo the two physical rows

The signs of the two root variables x=-c_L and y=-c_U
cancel in the 2×2 coefficient Jacobian determinant.
Euler homogeneity of the two genuine degree-two matter
polynomials A,D gives, for L=x^k A−D and U=τ y^k A−D,

xy det ∂(L,U)/∂(x,y)
 = k² D² + L[(k²)(U+D)+2y U_y−k y D_y]
          + U[k²D+k y D_y−2y L_y].

This is a polynomial identity, not merely an on-shell
rational derivative argument. Combined with saturation
by xyAD it produces an explicit strict unit-ideal
certificate without using Nullstellensatz existence. -/
noncomputable section
open scoped Classical Matrix
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Finset Polynomial Matrix

def rankOneDX(p:RankOneQuotientPolynomial):RankOneQuotientPolynomial:=
  -MvPolynomial.pderiv (Sum.inl 0) p
def rankOneDY(p:RankOneQuotientPolynomial):RankOneQuotientPolynomial:=
  -MvPolynomial.pderiv (Sum.inr 0) p
def rankOneEuler(p:RankOneQuotientPolynomial):RankOneQuotientPolynomial:=
  rankOneRootX*rankOneDX p+rankOneRootY*rankOneDY p

theorem rank_one_DX_C(c:ℂ):rankOneDX (MvPolynomial.C c)=0:=by simp [rankOneDX,MvPolynomial.pderiv_C]
theorem rank_one_DY_C(c:ℂ):rankOneDY (MvPolynomial.C c)=0:=by simp [rankOneDY,MvPolynomial.pderiv_C]
theorem rank_one_DX_x:rankOneDX rankOneRootX=1:=by simp [rankOneDX,rankOneRootX]
theorem rank_one_DX_y:rankOneDX rankOneRootY=0:=by simp [rankOneDX,rankOneRootY,MvPolynomial.pderiv_X]
theorem rank_one_DY_x:rankOneDY rankOneRootX=0:=by simp [rankOneDY,rankOneRootX,MvPolynomial.pderiv_X]
theorem rank_one_DY_y:rankOneDY rankOneRootY=1:=by simp [rankOneDY,rankOneRootY]

theorem rank_one_DX_sub(p q:RankOneQuotientPolynomial):
    rankOneDX (p-q)=rankOneDX p-rankOneDX q:=by simp [rankOneDX];ring
theorem rank_one_DY_sub(p q:RankOneQuotientPolynomial):
    rankOneDY (p-q)=rankOneDY p-rankOneDY q:=by simp [rankOneDY];ring
theorem rank_one_DX_mul(p q:RankOneQuotientPolynomial):
    rankOneDX (p*q)=rankOneDX p*q+p*rankOneDX q:=by
  simp only [rankOneDX,MvPolynomial.pderiv_mul];ring
theorem rank_one_DY_mul(p q:RankOneQuotientPolynomial):
    rankOneDY (p*q)=rankOneDY p*q+p*rankOneDY q:=by
  simp only [rankOneDY,MvPolynomial.pderiv_mul];ring

theorem rank_one_DX_xpow(k:ℕ):
    rankOneDX (rankOneRootX^k)=(k:RankOneQuotientPolynomial)*rankOneRootX^(k-1):=by
  have E: MvPolynomial.pderiv (Sum.inl (0:Fin 1)) rankOneRootX = -1:=by simp [rankOneRootX]
  unfold rankOneDX
  rw [MvPolynomial.pderiv_pow,E]
  ring
theorem rank_one_DY_ypow(k:ℕ):
    rankOneDY (rankOneRootY^k)=(k:RankOneQuotientPolynomial)*rankOneRootY^(k-1):=by
  have E: MvPolynomial.pderiv (Sum.inr (0:Fin 1)) rankOneRootY = -1:=by simp [rankOneRootY]
  unfold rankOneDY
  rw [MvPolynomial.pderiv_pow,E]
  ring
theorem rank_one_DX_ypow(k:ℕ):rankOneDX (rankOneRootY^k)=0:=by
  simp [rankOneDX,rankOneRootY,MvPolynomial.pderiv_pow,MvPolynomial.pderiv_X]
theorem rank_one_DY_xpow(k:ℕ):rankOneDY (rankOneRootX^k)=0:=by
  simp [rankOneDY,rankOneRootX,MvPolynomial.pderiv_pow,MvPolynomial.pderiv_X]

theorem rank_one_x_DX_xpow(k:ℕ):
    rankOneRootX*rankOneDX (rankOneRootX^k)=(k:RankOneQuotientPolynomial)*rankOneRootX^k:=by
  rw [rank_one_DX_xpow]
  cases k with
  | zero=>simp
  | succ k=>rw [Nat.succ_sub_one,pow_succ];ring

theorem rank_one_y_DY_ypow(k:ℕ):
    rankOneRootY*rankOneDY (rankOneRootY^k)=(k:RankOneQuotientPolynomial)*rankOneRootY^k:=by
  rw [rank_one_DY_ypow]
  cases k with
  | zero=>simp
  | succ k=>rw [Nat.succ_sub_one,pow_succ];ring

theorem rank_one_euler_sub(p q:RankOneQuotientPolynomial):
    rankOneEuler (p-q)=rankOneEuler p-rankOneEuler q:=by
  unfold rankOneEuler
  rw [rank_one_DX_sub,rank_one_DY_sub]
  ring
theorem rank_one_euler_mul(p q:RankOneQuotientPolynomial):
    rankOneEuler (p*q)=rankOneEuler p*q+p*rankOneEuler q:=by
  unfold rankOneEuler
  rw [rank_one_DX_mul,rank_one_DY_mul]
  ring
theorem rank_one_euler_C(c:ℂ):rankOneEuler (MvPolynomial.C c)=0:=by
  simp [rankOneEuler,rank_one_DX_C,rank_one_DY_C]
theorem rank_one_euler_xpow(k:ℕ):
    rankOneEuler (rankOneRootX^k)=(k:RankOneQuotientPolynomial)*rankOneRootX^k:=by
  simp [rankOneEuler,rank_one_x_DX_xpow,rank_one_DY_xpow]
theorem rank_one_euler_ypow(k:ℕ):
    rankOneEuler (rankOneRootY^k)=(k:RankOneQuotientPolynomial)*rankOneRootY^k:=by
  simp [rankOneEuler,rank_one_y_DY_ypow,rank_one_DX_ypow]

theorem rank_one_euler_matter_form(c:ℂ):
    rankOneEuler (MvPolynomial.C c*rankOneRootX-rankOneRootY)=MvPolynomial.C c*rankOneRootX-rankOneRootY:=by
  unfold rankOneEuler
  simp only [rank_one_DX_sub,rank_one_DX_mul,rank_one_DY_sub,rank_one_DY_mul,
    rank_one_DX_C,rank_one_DY_C,rank_one_DX_x,rank_one_DY_x,rank_one_DX_y,rank_one_DY_y]
  ring

theorem rank_one_euler_A(Y:Flavors):
    rankOneEuler (rankOneMatterA Y)=2*rankOneMatterA Y:=by
  unfold rankOneMatterA
  rw [rank_one_euler_mul,rank_one_euler_matter_form,rank_one_euler_matter_form]
  ring
theorem rank_one_euler_D(Y:Flavors):
    rankOneEuler (rankOneMatterD Y)=2*rankOneMatterD Y:=by
  unfold rankOneMatterD
  rw [rank_one_euler_mul,rank_one_euler_matter_form,rank_one_euler_matter_form]
  ring

theorem rank_one_euler_lower(k:ℕ)(Y:Flavors):
    rankOneEuler (rankOneNormalizedLower k Y)=
      (k:RankOneQuotientPolynomial)*rankOneRootX^k*rankOneMatterA Y+2*rankOneNormalizedLower k Y:=by
  unfold rankOneNormalizedLower
  rw [rank_one_euler_sub,rank_one_euler_mul,rank_one_euler_xpow,rank_one_euler_A,rank_one_euler_D]
  ring
theorem rank_one_euler_upper(k:ℕ)(τ:ℂ)(Y:Flavors):
    rankOneEuler (rankOneNormalizedUpper k τ Y)=
      (k:RankOneQuotientPolynomial)*MvPolynomial.C τ*rankOneRootY^k*rankOneMatterA Y+2*rankOneNormalizedUpper k τ Y:=by
  unfold rankOneNormalizedUpper
  rw [rank_one_euler_sub,rank_one_euler_mul,rank_one_euler_mul,rank_one_euler_C,rank_one_euler_ypow,rank_one_euler_A,rank_one_euler_D]
  ring

theorem rank_one_y_DY_lower(k:ℕ)(Y:Flavors):
    rankOneRootY*rankOneDY (rankOneNormalizedLower k Y)=
      rankOneRootX^k*(rankOneRootY*rankOneDY (rankOneMatterA Y))-rankOneRootY*rankOneDY (rankOneMatterD Y):=by
  unfold rankOneNormalizedLower
  rw [rank_one_DY_sub,rank_one_DY_mul,rank_one_DY_xpow]
  ring

theorem rank_one_y_DY_upper(k:ℕ)(τ:ℂ)(Y:Flavors):
    rankOneRootY*rankOneDY (rankOneNormalizedUpper k τ Y)=
      (k:RankOneQuotientPolynomial)*MvPolynomial.C τ*rankOneRootY^k*rankOneMatterA Y+
      MvPolynomial.C τ*rankOneRootY^k*(rankOneRootY*rankOneDY (rankOneMatterA Y))-rankOneRootY*rankOneDY (rankOneMatterD Y):=by
  unfold rankOneNormalizedUpper
  rw [rank_one_DY_sub,rank_one_DY_mul,rank_one_DY_mul,rank_one_DY_C]
  calc
    _=MvPolynomial.C τ*(rankOneRootY*rankOneDY (rankOneRootY^k))*rankOneMatterA Y+
      MvPolynomial.C τ*rankOneRootY^k*(rankOneRootY*rankOneDY (rankOneMatterA Y))-rankOneRootY*rankOneDY (rankOneMatterD Y):=by ring
    _=_:=by rw [rank_one_y_DY_ypow];ring

def rankOneNormalizedJacobian(k:ℕ)(τ:ℂ)(Y:Flavors):RankOneQuotientPolynomial:=
  rankOneDX (rankOneNormalizedLower k Y)*rankOneDY (rankOneNormalizedUpper k τ Y)-
    rankOneDY (rankOneNormalizedLower k Y)*rankOneDX (rankOneNormalizedUpper k τ Y)

def rankOneLowerJacobianRemainder(k:ℕ)(τ:ℂ)(Y:Flavors):RankOneQuotientPolynomial:=
  (k:RankOneQuotientPolynomial)^2*(rankOneNormalizedUpper k τ Y+rankOneMatterD Y)+
    2*rankOneRootY*rankOneDY (rankOneNormalizedUpper k τ Y)-
    (k:RankOneQuotientPolynomial)*rankOneRootY*rankOneDY (rankOneMatterD Y)

def rankOneUpperJacobianRemainder(k:ℕ)(Y:Flavors):RankOneQuotientPolynomial:=
  (k:RankOneQuotientPolynomial)^2*rankOneMatterD Y+
    (k:RankOneQuotientPolynomial)*rankOneRootY*rankOneDY (rankOneMatterD Y)-
    2*rankOneRootY*rankOneDY (rankOneNormalizedLower k Y)

theorem rank_one_normalized_jacobian_ideal_identity(k:ℕ)(τ:ℂ)(Y:Flavors):
    rankOneRootX*rankOneRootY*rankOneNormalizedJacobian k τ Y=
      (k:RankOneQuotientPolynomial)^2*(rankOneMatterD Y)^2+
      rankOneNormalizedLower k Y*rankOneLowerJacobianRemainder k τ Y+
      rankOneNormalizedUpper k τ Y*rankOneUpperJacobianRemainder k Y:=by
  calc
    _=rankOneEuler (rankOneNormalizedLower k Y)*(rankOneRootY*rankOneDY (rankOneNormalizedUpper k τ Y))-
      (rankOneRootY*rankOneDY (rankOneNormalizedLower k Y))*rankOneEuler (rankOneNormalizedUpper k τ Y):=by
      unfold rankOneEuler rankOneNormalizedJacobian
      ring
    _=_:=by
      rw [rank_one_euler_lower,rank_one_euler_upper,rank_one_y_DY_lower,rank_one_y_DY_upper]
      unfold rankOneLowerJacobianRemainder rankOneUpperJacobianRemainder
      simp_rw [mul_assoc 2 rankOneRootY,mul_assoc (k:RankOneQuotientPolynomial) rankOneRootY,rank_one_y_DY_upper,rank_one_y_DY_lower]
      unfold rankOneNormalizedLower rankOneNormalizedUpper
      ring

theorem rank_one_quotient_determinant_polynomial(k:ℕ)(τ:ℂ){Y:Flavors}(ny:∀a,Y a≠0)(B:balanced Y):
    quotientDeterminantPolynomial 1 k τ Y=MvPolynomial.C (Y 2*Y 3)*rankOneNormalizedJacobian k τ Y:=by
  let e:Fin 2≃CoeffIndex 1:=(@finSumFinEquiv 1 1).symm
  have e0:e 0=Sum.inl 0:=by decide
  have e1:e 1=Sum.inr 0:=by decide
  unfold quotientDeterminantPolynomial
  rw [←Matrix.det_submatrix_equiv_self e (quotientFormalJacobianPolynomial k τ Y),Matrix.det_fin_two]
  simp only [Matrix.submatrix_apply,e0,e1,quotientFormalJacobianPolynomial,Matrix.of_apply,
    rank_one_lower_quotient_polynomial,rank_one_upper_quotient_polynomial k τ ny B,MvPolynomial.pderiv_C_mul]
  unfold rankOneNormalizedJacobian rankOneDX rankOneDY
  ring

#print axioms rank_one_normalized_jacobian_ideal_identity
#print axioms rank_one_quotient_determinant_polynomial
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
