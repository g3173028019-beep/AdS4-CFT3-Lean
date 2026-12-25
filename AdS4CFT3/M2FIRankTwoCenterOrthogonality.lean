import AdS4CFT3.M2FIRankTwoDiagonalMode
/-! # All-degree decoupling of center and traceless rank-two trace states
U=Tr X and V=Tr(X²)−(Tr X)²/2. Unequal center occupation in the
actual real-FI sphere pairing vanishes. Equal occupation supplies the
free center oscillator factorial with no FI-dependent rescaling. -/
noncomputable section
open scoped Classical
namespace AdS4CFT3.M2FIRankTwo
open Finset MvPolynomial M2FIRankTwoColorFlow

def offDiagonal:MatrixPoly:=X (false,true)*X (true,false)
def relativeField:MatrixPoly:=C (1/2:ℂ)*(linearMode (-1))^2+2*offDiagonal
def separatedOperator (s j:ℕ):MatrixPoly:=(linearMode 1)^s*relativeField^j

theorem off_diagonal_neutral (slope:ℂ):lowerMode slope offDiagonal=0:=by
  simp [lowerMode,offDiagonal,pderiv_mul,pderiv_X,Pi.single_apply]

theorem relative_is_center_neutral :lowerMode 1 relativeField=0:=by
  have h:lowerMode 1 (linearMode (-1))=0:=by rw [lower_mode_linear];norm_num
  have hv:=lower_mode_power 1 (linearMode (-1)) 2
  rw [h,mul_zero] at hv
  have first:lowerMode 1 (C (1/2:ℂ)*(linearMode (-1))^2)=C (1/2:ℂ)*lowerMode 1 ((linearMode (-1))^2):=by
    simp [lowerMode,Algebra.smul_def,pderiv_C_mul,mul_add]
  rw [relativeField,show lowerMode 1 (C (1/2:ℂ)*(linearMode (-1))^2+2*offDiagonal)=
    lowerMode 1 (C (1/2:ℂ)*(linearMode (-1))^2)+2*lowerMode 1 offDiagonal by
      simp [lowerMode,two_mul,map_add] <;>ring,first,hv,off_diagonal_neutral,mul_zero,mul_zero,add_zero]

theorem neutral_primaries (j:ℕ):lowerMode 1 (relativeField^j)=0:=by
  rw [lower_mode_power,relative_is_center_neutral,mul_zero]

theorem real_separated (s j:ℕ):conjugateFields (separatedOperator s j)=separatedOperator s j:=by
  simp only [conjugateFields,separatedOperator,relativeField,linearMode,offDiagonal,map_mul,map_pow,
    map_add,MvPolynomial.map_C,MvPolynomial.map_X,map_neg,map_one,map_div₀,map_ofNat,starRingEnd_apply] <;>norm_num

theorem center_sectors_orthogonal (ζ:ℝ)(j k s t:ℕ)(ne:s≠t):
    polynomialDual ζ (separatedOperator t k) (separatedOperator s j)=0:=
  unmatched_modes ζ 1 _ _ (neutral_primaries _) (neutral_primaries _) _ _ ne

theorem equal_center_sector (ζ:ℝ)(j k s:ℕ):
    polynomialDual ζ (separatedOperator s k) (separatedOperator s j)=
      (2^s*(s.factorial:ℂ))*polynomialDual ζ (relativeField^k) (relativeField^j):=by
  have h:=matched_modes ζ 1 (relativeField^j) (relativeField^k) (neutral_primaries k) s
  norm_num at h;exact h

theorem actual_center_orthogonality {n:ℕ}(ζ:ℝ)(a b:TraceType n→ℂ)(s j t k:ℕ)
    (p:literalOperator a=separatedOperator s j)(q:literalOperator b=separatedOperator t k)(ne:s≠t):
    pairing a b ζ=0:=by
  rw [measured_fischer,p,q,real_separated,center_sectors_orthogonal ζ j k s t ne,zero_div]

#print axioms actual_center_orthogonality
#print axioms equal_center_sector
end AdS4CFT3.M2FIRankTwo
