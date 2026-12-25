import AdS4CFT3.MellinOddKKRegularAngularRowTail
/-!
# Polynomial denominator completion of the true regular inverse row

All terms with the same N now have the same polynomial
denominator. No product over all observation denominators
is needed: the contiguous beta ladders give one complete
length-(2D+1) factor and a complement of degree ≤N per term.
-/
namespace AdS4CFT3.MellinOddKKRegularAngularPolynomial
open Finset Polynomial
open MellinOddKKCompositionQuadrature (poch)
open MellinOddKKPrimaryAngularNormalization (positive)
noncomputable section

def tailBase (z:ℚ) (D N:ℕ):ℚ:=2*z-2*D+((N-1:ℕ):ℚ)

def complementPoly (z:ℚ) (D N x:ℕ):ℚ[X]:=
  affineRisingPoly 2 (tailBase z D N) x*
    affineRisingPoly 2 (tailBase z D N+x+tailLength D N) (N-x)

def tailDenominatorPoly (z:ℚ) (D N:ℕ):ℚ[X]:=
  affineRisingPoly 2 (tailBase z D N) (2*D+1)

theorem complementPoly_eval (z M:ℚ) (D N x:ℕ):
    (complementPoly z D N x).eval M=tailComplement (z+M-D) D N x:=by
  unfold complementPoly tailComplement
  rw [eval_mul,affineRisingPoly_eval,affineRisingPoly_eval]
  unfold tailBase prefixBase
  rw [show 2*M+(2*z-2*(D:ℚ)+((N-1:ℕ):ℚ))=2*(z+M-D)+((N-1:ℕ):ℚ) by ring,
    show 2*M+(2*z-2*(D:ℚ)+((N-1:ℕ):ℚ)+x+tailLength D N)=
      2*(z+M-D)+((N-1:ℕ):ℚ)+x+tailLength D N by ring]

theorem complementPoly_degree (z:ℚ) (D N x:ℕ) (HX:x≤N):
    (complementPoly z D N x).natDegree≤N:=by
  unfold complementPoly
  exact (natDegree_mul_le_of_le (affineRisingPoly_degree 2 _ _)
    (affineRisingPoly_degree 2 _ _)).trans (by omega)

theorem tailDenominatorPoly_eval (z M:ℚ) (D N:ℕ):
    (tailDenominatorPoly z D N).eval M=
      poch (prefixBase (z+M-D) N) (2*D+1):=by
  unfold tailDenominatorPoly tailBase prefixBase
  rw [affineRisingPoly_eval,
    show 2*M+(2*z-2*(D:ℚ)+((N-1:ℕ):ℚ))=2*(z+M-D)+((N-1:ℕ):ℚ) by ring]

theorem tailDenominatorPoly_degree (z:ℚ) (D N:ℕ):
    (tailDenominatorPoly z D N).natDegree≤2*D+1:=
  affineRisingPoly_degree 2 _ _

theorem tailDenominatorPoly_positive {z M:ℚ} (H:0<z+M) (D N:ℕ)
    (HD:(D:ℚ)<z+M):
    0<(tailDenominatorPoly z D N).eval M:=by
  rw [tailDenominatorPoly_eval]
  unfold prefixBase
  have A:0<z+M-(D:ℚ):=by linarith
  exact positive (by positivity) _

end
end AdS4CFT3.MellinOddKKRegularAngularPolynomial
