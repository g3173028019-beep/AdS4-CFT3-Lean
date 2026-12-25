import AdS4CFT3.TwistedABJMPhysicalQuotientResultantPolynomials
/-! # Exact rank-one quotient row and divisor polynomials

For a monic degree-one coefficient point c, take the
physical root variables x=-c_L and y=-c_U. The genuine
lower row polynomial is L=x^k A-D, with
A=(x/Y₂-y)(x/Y₃-y), D=(Y₀x-y)(Y₁x-y).
The upper quotient row is exactly Y₂Y₃ times
U=τ y^k A-D, by chemical balance. The four cross
resultant factors multiply to A D; the two characteristic
constant terms multiply to xy. The distinctness product
is identically one, since a single-label spectrum
cannot Weyl-coalesce.

These literal polynomials are useful for explicit
abelian ideal witnesses, not just existence by complex
Nullstellensatz. -/
noncomputable section
open scoped Classical
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Finset Polynomial
abbrev RankOneQuotientPolynomial:=MvPolynomial (CoeffIndex 1) ℂ

def rankOneRootX:RankOneQuotientPolynomial:=-MvPolynomial.X (Sum.inl 0)
def rankOneRootY:RankOneQuotientPolynomial:=-MvPolynomial.X (Sum.inr 0)
def rankOneMatterA(Y:Flavors):RankOneQuotientPolynomial:=
  (MvPolynomial.C (Y 2)⁻¹*rankOneRootX-rankOneRootY)*
    (MvPolynomial.C (Y 3)⁻¹*rankOneRootX-rankOneRootY)
def rankOneMatterD(Y:Flavors):RankOneQuotientPolynomial:=
  (MvPolynomial.C (Y 0)*rankOneRootX-rankOneRootY)*
    (MvPolynomial.C (Y 1)*rankOneRootX-rankOneRootY)
def rankOneNormalizedLower(k:ℕ)(Y:Flavors):RankOneQuotientPolynomial:=
  rankOneRootX^k*rankOneMatterA Y-rankOneMatterD Y
def rankOneNormalizedUpper(k:ℕ)(τ:ℂ)(Y:Flavors):RankOneQuotientPolynomial:=
  MvPolynomial.C τ*rankOneRootY^k*rankOneMatterA Y-rankOneMatterD Y

theorem monicCoefficientPoly_rank_one {R:Type*}[CommRing R](a:Fin 1→R):
    monicCoefficientPoly a=X+C (a 0):=by
  simp [monicCoefficientPoly,coefficientPoly,Fin.sum_univ_one,monomial_zero_left]

theorem rank_one_lower_quotient_polynomial(k:ℕ)(τ:ℂ)(Y:Flavors):
    quotientRowPolynomial k τ Y (Sum.inl (0:Fin 1))=rankOneNormalizedLower k Y:=by
  simp only [quotientRowPolynomial]
  unfold quotientLowerR symmetricLowerR
  rw [monicCoefficientPoly_rank_one,monicCoefficientPoly_rank_one]
  rw [show (X+C (lowerTuple (MvPolynomial.X:CoeffIndex 1→RankOneQuotientPolynomial) 0))=
      X-C rankOneRootX from by simp [lowerTuple,rankOneRootX]]
  rw [modByMonic_X_sub_C_eq_C_eval,show (0:Fin 1).val=0 by rfl,coeff_C_zero]
  simp only [eval_sub,eval_mul,eval_comp,eval_pow,eval_X,eval_C,eval_add,
    Function.comp_apply,lowerTuple,upperTuple]
  unfold rankOneNormalizedLower rankOneMatterA rankOneMatterD rankOneRootX rankOneRootY
  ring

theorem rank_one_balance_factor {Y:Flavors}(ny:∀a,Y a≠0)(B:balanced Y):
    (Y 0)⁻¹*(Y 1)⁻¹=Y 2*Y 3:=by
  unfold balanced at B
  rw [Fin.prod_univ_four] at B
  field_simp [ny 0,ny 1]
  linear_combination -B

theorem rank_one_upper_quotient_polynomial(k:ℕ)(τ:ℂ){Y:Flavors}(ny:∀a,Y a≠0)(B:balanced Y):
    quotientRowPolynomial k τ Y (Sum.inr (0:Fin 1))=MvPolynomial.C (Y 2*Y 3)*rankOneNormalizedUpper k τ Y:=by
  simp only [quotientRowPolynomial]
  unfold quotientUpperR symmetricUpperR
  rw [monicCoefficientPoly_rank_one,monicCoefficientPoly_rank_one]
  rw [show (X+C (upperTuple (MvPolynomial.X:CoeffIndex 1→RankOneQuotientPolynomial) 0))=
      X-C rankOneRootY from by simp [upperTuple,rankOneRootY]]
  rw [modByMonic_X_sub_C_eq_C_eval,show (0:Fin 1).val=0 by rfl,coeff_C_zero]
  simp only [eval_sub,eval_mul,eval_comp,eval_pow,eval_X,eval_C,eval_add,
    Function.comp_apply,lowerTuple,upperTuple]
  have cancelMatter (a:Fin 4):(MvPolynomial.C (Y a):RankOneQuotientPolynomial)*MvPolynomial.C ((Y a)⁻¹)=1:=by
    rw [←map_mul,mul_inv_cancel₀ (ny a),map_one]
  have K:(MvPolynomial.C ((Y 0)⁻¹):RankOneQuotientPolynomial)*MvPolynomial.C ((Y 1)⁻¹)=
      MvPolynomial.C (Y 2*Y 3):=by rw [←map_mul,rank_one_balance_factor ny B]
  have M:(MvPolynomial.C (Y 2):RankOneQuotientPolynomial)*MvPolynomial.C (Y 3)=MvPolynomial.C (Y 2*Y 3):=by rw [map_mul]
  have A:(MvPolynomial.C (Y 2*Y 3):RankOneQuotientPolynomial)*rankOneMatterA Y=
      (MvPolynomial.C (Y 2)*(-rankOneRootY)+rankOneRootX)*
      (MvPolynomial.C (Y 3)*(-rankOneRootY)+rankOneRootX):=by
    rw [←M]
    unfold rankOneMatterA
    calc
      _=(MvPolynomial.C (Y 2)*(MvPolynomial.C (Y 2)⁻¹*rankOneRootX-rankOneRootY))*
        (MvPolynomial.C (Y 3)*(MvPolynomial.C (Y 3)⁻¹*rankOneRootX-rankOneRootY)):=by ring
      _=_:=by simp only [mul_sub,←mul_assoc,cancelMatter,one_mul];ring
  have D:(MvPolynomial.C (Y 2*Y 3):RankOneQuotientPolynomial)*rankOneMatterD Y=
      (MvPolynomial.C ((Y 0)⁻¹)*(-rankOneRootY)+rankOneRootX)*
      (MvPolynomial.C ((Y 1)⁻¹)*(-rankOneRootY)+rankOneRootX):=by
    rw [←K]
    unfold rankOneMatterD
    calc
      _=(MvPolynomial.C ((Y 0)⁻¹)*(MvPolynomial.C (Y 0)*rankOneRootX-rankOneRootY))*
        (MvPolynomial.C ((Y 1)⁻¹)*(MvPolynomial.C (Y 1)*rankOneRootX-rankOneRootY)):=by ring
      _=_:=by
        simp only [mul_sub,←mul_assoc,show ∀a:Fin 4,(MvPolynomial.C ((Y a)⁻¹):RankOneQuotientPolynomial)*MvPolynomial.C (Y a)=1 from
          fun a=>by rw [mul_comm,cancelMatter],one_mul]
        ring
  unfold rankOneNormalizedUpper
  rw [mul_sub,show (MvPolynomial.C (Y 2*Y 3):RankOneQuotientPolynomial)*
    (MvPolynomial.C τ*rankOneRootY^k*rankOneMatterA Y)=
      MvPolynomial.C τ*rankOneRootY^k*(MvPolynomial.C (Y 2*Y 3)*rankOneMatterA Y) from by ring,A,D]
  unfold rankOneRootX rankOneRootY
  ring

theorem rank_one_weyl_polynomial_constant_one:
    quotientWeylFactorsPolynomial 1=1:=by
  unfold quotientWeylFactorsPolynomial quotientWeylFactorsR
  simp [monicCoefficientPoly_rank_one,derivative_add,derivative_X,derivative_C]

theorem rank_one_matter_polynomial_explicit(Y:Flavors):
    quotientMatterFactorsPolynomial 1 Y=rankOneRootX*rankOneRootY*rankOneMatterA Y*rankOneMatterD Y:=by
  unfold quotientMatterFactorsPolynomial quotientMatterFactorsR
  rw [monicCoefficientPoly_rank_one,monicCoefficientPoly_rank_one]
  have E:(X+C (lowerTuple (MvPolynomial.X:CoeffIndex 1→RankOneQuotientPolynomial) 0))=X-C rankOneRootX:=by
    simp [lowerTuple,rankOneRootX]
  rw [E]
  have D(a:Fin 4):
      (X-C rankOneRootX).resultant ((X+C (upperTuple (MvPolynomial.X:CoeffIndex 1→RankOneQuotientPolynomial) 0)).comp
        (C (if a.val<2 then (MvPolynomial.C (Y a):RankOneQuotientPolynomial) else MvPolynomial.C ((Y a)⁻¹))*X)) 1 1=
      (if a.val<2 then MvPolynomial.C (Y a) else MvPolynomial.C ((Y a)⁻¹))*rankOneRootX-rankOneRootY:=by
    rw [resultant_X_sub_C_left]
    · simp [upperTuple,rankOneRootY]
    · simp only [add_comp,X_comp,C_comp]
      apply (natDegree_add_le _ _).trans
      exact max_le (by simpa only [pow_one] using natDegree_C_mul_X_pow_le _ 1) (by simp)
  simp only [Function.comp_apply,D,eval_sub,eval_X,eval_C,eval_add,Fin.prod_univ_four]
  unfold rankOneMatterA rankOneMatterD rankOneRootX rankOneRootY upperTuple
  norm_num
  ring

#print axioms rank_one_lower_quotient_polynomial
#print axioms rank_one_upper_quotient_polynomial
#print axioms rank_one_matter_polynomial_explicit
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
