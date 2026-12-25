import AdS4CFT3.MellinOddKKRegularAngularRowComplement
/-!
# Common polynomial numerator and denominator of the regular inverse row

At positive N the true scalar inverse has numerator (a)_N²/N!
and denominator (2a)_(2N−1), with a=z+M−D. The signed Newton
difference is kept as its original finite sum of actual
observation numerators times their exact denominator complements.
The resulting degree bounds are uniform in the physical spin.
-/
namespace AdS4CFT3.MellinOddKKRegularAngularPolynomial
open Finset Polynomial
open MellinOddKKCompositionQuadrature (poch)
open MellinOddKKPrimaryAngularNormalization (positive)
open MellinOddKKRadialSuccessorWeightRatio (risingPoly risingPoly_eval risingPoly_degree)
noncomputable section

def rowDifferencePoly (z:ℚ) (D N:ℕ):ℚ[X]:=
  ∑x∈range (N+1), C ((-1:ℚ)^(N-x)*(N.choose x:ℚ))*
    obsPoly z D x*complementPoly z D N x

def rowScalarNumerator (z:ℚ) (D N:ℕ):ℚ[X]:=
  C ((1:ℚ)/N.factorial)*risingPoly (z-D) N^2

def rowScalarDenominator (z:ℚ) (D N:ℕ):ℚ[X]:=
  affineRisingPoly 2 (2*z-2*D) (2*N-1)

def rowNumeratorPoly (z:ℚ) (D N:ℕ):ℚ[X]:=
  rowScalarNumerator z D N*rowDifferencePoly z D N

def rowDenominatorPoly (z:ℚ) (D N:ℕ):ℚ[X]:=
  rowScalarDenominator z D N*tailDenominatorPoly z D N

theorem rowDifferencePoly_eval (z M:ℚ) (D N:ℕ):
    (rowDifferencePoly z D N).eval M=
      ∑x∈range (N+1),(-1:ℚ)^(N-x)*(N.choose x:ℚ)*
        (obsPoly z D x).eval M*tailComplement (z+M-D) D N x:=by
  unfold rowDifferencePoly
  change (evalRingHom M) _=_
  rw [map_sum]
  apply sum_congr rfl
  intro x hx
  change (_:ℚ[X]).eval M=_
  rw [eval_mul,eval_mul,eval_C,complementPoly_eval]

theorem rowScalarNumerator_eval (z M:ℚ) (D N:ℕ):
    (rowScalarNumerator z D N).eval M=poch (z+M-D) N^2/(N.factorial:ℚ):=by
  unfold rowScalarNumerator
  rw [eval_mul,eval_C,eval_pow,risingPoly_eval,
    show M+(z-(D:ℚ))=z+M-D by ring]
  ring

theorem rowScalarDenominator_eval (z M:ℚ) (D N:ℕ):
    (rowScalarDenominator z D N).eval M=poch (2*(z+M-D)) (2*N-1):=by
  unfold rowScalarDenominator
  rw [affineRisingPoly_eval,
    show 2*M+(2*z-2*(D:ℚ))=2*(z+M-D) by ring]

theorem rowDifferencePoly_degree (z:ℚ) (D N:ℕ):
    (rowDifferencePoly z D N).natDegree≤5*D+N:=by
  unfold rowDifferencePoly
  apply natDegree_sum_le_of_forall_le
  intro x hx
  have HX:x≤N:=by have:=mem_range.mp hx;omega
  exact natDegree_mul_le_of_le
    ((natDegree_C_mul_le _ _).trans (obsPoly_degree z D x))
    (complementPoly_degree z D N x HX)

theorem rowScalarNumerator_degree (z:ℚ) (D N:ℕ):
    (rowScalarNumerator z D N).natDegree≤2*N:=by
  unfold rowScalarNumerator
  refine (natDegree_C_mul_le _ _).trans ?_
  rw [natDegree_pow]
  have H:=risingPoly_degree (z-D) N
  omega

theorem rowScalarDenominator_degree (z:ℚ) (D N:ℕ):
    (rowScalarDenominator z D N).natDegree≤2*N-1:=
  affineRisingPoly_degree 2 _ _

theorem rowNumeratorPoly_degree (z:ℚ) (D N:ℕ) (HN:N≤2*D):
    (rowNumeratorPoly z D N).natDegree≤11*D:=by
  unfold rowNumeratorPoly
  exact (natDegree_mul_le_of_le (rowScalarNumerator_degree z D N)
    (rowDifferencePoly_degree z D N)).trans (by omega)

theorem rowDenominatorPoly_degree (z:ℚ) (D N:ℕ) (HN:N≤2*D):
    (rowDenominatorPoly z D N).natDegree≤6*D+1:=by
  unfold rowDenominatorPoly
  exact (natDegree_mul_le_of_le (rowScalarDenominator_degree z D N)
    (tailDenominatorPoly_degree z D N)).trans (by omega)

theorem positive_row_degree (z:ℚ) (D N:ℕ) (N0:0<N) (HN:N≤2*D):
    (rowDenominatorPoly z D N).natDegree≤6*D:=by
  unfold rowDenominatorPoly
  exact (natDegree_mul_le_of_le (rowScalarDenominator_degree z D N)
    (tailDenominatorPoly_degree z D N)).trans (by omega)

theorem rowDenominatorPoly_positive {z M:ℚ} {D:ℕ} (A0:0<z+M-(D:ℚ)) (N:ℕ):
    0<(rowDenominatorPoly z D N).eval M:=by
  unfold rowDenominatorPoly
  rw [eval_mul,rowScalarDenominator_eval,tailDenominatorPoly_eval]
  unfold prefixBase
  exact mul_pos (positive (by positivity) _) (positive (by positivity) _)

end
end AdS4CFT3.MellinOddKKRegularAngularPolynomial
