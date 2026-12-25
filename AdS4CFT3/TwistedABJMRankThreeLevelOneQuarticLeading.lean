import AdS4CFT3.TwistedABJMRankThreeLevelOneQuartic
/-! # Explicit leading quartic coefficient and physical root bound
For balanced chemical parameters, the leading coefficient of the
universal reduced quartic is Y₀²Y₂(1-Y₀Y₁). In the positive
principal chamber this is nonzero. For unit chemical fugacities
each lower coefficient is bounded by twice the appropriate
binomial coefficient, by expanding products of four unit-modulus
linear factors. Thus all candidate roots are bounded near any
fixed positive principal point. This controls algebraic roots
even if they lie on excluded physical matter factors. -/
noncomputable section
open scoped Classical
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Finset

def fourLinearCoeff0(a b c d:ℂ):ℂ:=a*b*c*d
def fourLinearCoeff1(a b c d A B C D:ℂ):ℂ:=
  A*b*c*d+a*B*c*d+a*b*C*d+a*b*c*D
def fourLinearCoeff2(a b c d A B C D:ℂ):ℂ:=
  A*B*c*d+A*b*C*d+A*b*c*D+a*B*C*d+a*B*c*D+a*b*C*D
def fourLinearCoeff3(a b c d A B C D:ℂ):ℂ:=
  A*B*C*d+A*B*c*D+A*b*C*D+a*B*C*D

theorem four_linear_expansion(a b c d A B C D z:ℂ):
    (a+A*z)*(b+B*z)*(c+C*z)*(d+D*z)=
      A*B*C*D*z^4+fourLinearCoeff3 a b c d A B C D*z^3+
      fourLinearCoeff2 a b c d A B C D*z^2+
      fourLinearCoeff1 a b c d A B C D*z+fourLinearCoeff0 a b c d:=by
  unfold fourLinearCoeff0 fourLinearCoeff1 fourLinearCoeff2 fourLinearCoeff3
  ring

def levelOneQuarticCoeff0(Y:Flavors):ℂ:=
  fourLinearCoeff0 1 1 (-Y 3) (-1)-
    Y 0*Y 1*fourLinearCoeff0 (-(Y 3)^2) (-Y 2) (Y 0) (Y 1)
def levelOneQuarticCoeff1(Y:Flavors):ℂ:=
  fourLinearCoeff1 1 1 (-Y 3) (-1) (-Y 3) (-Y 0*(Y 2)^2) (Y 1) ((Y 0)^2)-
    Y 0*Y 1*fourLinearCoeff1 (-(Y 3)^2) (-Y 2) (Y 0) (Y 1) 1 (Y 0) (-1) (-Y 0*Y 2)
def levelOneQuarticCoeff2(Y:Flavors):ℂ:=
  fourLinearCoeff2 1 1 (-Y 3) (-1) (-Y 3) (-Y 0*(Y 2)^2) (Y 1) ((Y 0)^2)-
    Y 0*Y 1*fourLinearCoeff2 (-(Y 3)^2) (-Y 2) (Y 0) (Y 1) 1 (Y 0) (-1) (-Y 0*Y 2)
def levelOneQuarticCoeff3(Y:Flavors):ℂ:=
  fourLinearCoeff3 1 1 (-Y 3) (-1) (-Y 3) (-Y 0*(Y 2)^2) (Y 1) ((Y 0)^2)-
    Y 0*Y 1*fourLinearCoeff3 (-(Y 3)^2) (-Y 2) (Y 0) (Y 1) 1 (Y 0) (-1) (-Y 0*Y 2)
def levelOneQuarticLeading(Y:Flavors):ℂ:=(Y 0)^2*Y 2*(1-Y 0*Y 1)

theorem level_one_quartic_expansion {Y:Flavors}(B:balanced Y)(z:ℂ):
    levelOneSquareQuartic Y z=levelOneQuarticLeading Y*z^4+
      levelOneQuarticCoeff3 Y*z^3+levelOneQuarticCoeff2 Y*z^2+
      levelOneQuarticCoeff1 Y*z+levelOneQuarticCoeff0 Y:=by
  have H:Y 0*Y 1*Y 2*Y 3=1:=by simpa [balanced,Fin.prod_univ_four] using B
  unfold levelOneSquareQuartic levelOneQuarticLeading levelOneQuarticCoeff3 levelOneQuarticCoeff2
    levelOneQuarticCoeff1 levelOneQuarticCoeff0 fourLinearCoeff3 fourLinearCoeff2 fourLinearCoeff1 fourLinearCoeff0
  linear_combination (Y 0)^2*Y 2*z^4*H

theorem scalar_quartic_root_bound {A B C D E z:ℂ}{δ M:ℝ}
    (hδ:0<δ)(hM:0≤M)(hA:δ≤‖A‖)
    (hB:‖B‖≤M)(hC:‖C‖≤M)(hD:‖D‖≤M)(hE:‖E‖≤M)
    (P:A*z^4+B*z^3+C*z^2+D*z+E=0):
    ‖z‖≤max 1 (4*M/δ):=by
  by_cases H:‖z‖≤1
  · exact H.trans (le_max_left _ _)
  have hz:1<‖z‖:=lt_of_not_ge H
  have Eq:A*z^4=-(B*z^3+C*z^2+D*z+E):=by linear_combination P
  have nEq:=congrArg norm Eq
  rw [norm_mul,norm_pow,norm_neg] at nEq
  have T:‖B*z^3+C*z^2+D*z+E‖≤M*‖z‖^3+M*‖z‖^2+M*‖z‖+M:=by
    calc
      _≤‖B*z^3+C*z^2+D*z‖+‖E‖:=norm_add_le _ _
      _≤‖B*z^3+C*z^2‖+‖D*z‖+‖E‖:=by gcongr;exact norm_add_le _ _
      _≤‖B*z^3‖+‖C*z^2‖+‖D*z‖+‖E‖:=by gcongr;exact norm_add_le _ _
      _≤_:=by simp only [norm_mul,norm_pow];gcongr
  have V:δ*‖z‖^4≤4*M*‖z‖^3:=by
    calc
      _≤‖A‖*‖z‖^4:=mul_le_mul_of_nonneg_right hA (by positivity)
      _≤M*‖z‖^3+M*‖z‖^2+M*‖z‖+M:=nEq.trans_le T
      _≤_:=by
        have e2:‖z‖^2≤‖z‖^3:=pow_le_pow_right₀ hz.le (by decide)
        have e1:‖z‖≤‖z‖^3:=by simpa only [pow_one] using pow_le_pow_right₀ hz.le (show 1≤3 by decide)
        have e0:1≤‖z‖^3:=one_le_pow₀ hz.le
        nlinarith [mul_le_mul_of_nonneg_left e2 hM,mul_le_mul_of_nonneg_left e1 hM,
          mul_le_mul_of_nonneg_left e0 hM]
  have rp:0<‖z‖^3:=pow_pos (zero_lt_one.trans hz) _
  have W':(δ*‖z‖)*‖z‖^3≤(4*M)*‖z‖^3:=by
    convert V using 1 <;>ring
  have W:δ*‖z‖≤4*M:=le_of_mul_le_mul_right W' rp
  exact ((le_div_iff₀ hδ).mpr (by simpa [mul_comm] using W)).trans (le_max_right _ _)

#print axioms level_one_quartic_expansion
#print axioms scalar_quartic_root_bound
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
