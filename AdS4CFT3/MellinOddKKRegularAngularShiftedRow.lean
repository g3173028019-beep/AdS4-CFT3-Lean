import AdS4CFT3.MellinOddKKRegularAngularRowExact
/-!
# Shifted actual angular rows have a single common spin denominator

For J=2j, incoming regular d≤j, and outgoing loss k≤d,
each retained radial r≤k has z=A+r, M=J−2r, D=d−r.
Both a=z+M−D=A+J−d and the inverse displacement
N=2(d−k) are invariant. Thus the full family can share the
d-length outer angular denominator rather than multiply one
denominator for each radial shell.
-/
namespace AdS4CFT3.MellinOddKKRegularAngularPolynomial
open Finset Polynomial
open MellinOddKKCompositionQuadrature (poch)
open MellinOddKKPrimaryAngularNormalization (positive)
open MellinOddKKPrimaryFourLegFactor (append)
noncomputable section

def shiftSpin (f:ℚ[X]) (r:ℕ):ℚ[X]:=f.comp (X-C (2*(r:ℚ)))

theorem shiftSpin_eval (f:ℚ[X]) (r:ℕ) (J:ℚ):
    (shiftSpin f r).eval J=f.eval (J-2*r):=by
  unfold shiftSpin
  rw [eval_comp,eval_sub,eval_X,eval_C]

theorem shiftSpin_degree (f:ℚ[X]) (r:ℕ):
    (shiftSpin f r).natDegree≤f.natDegree:=by
  unfold shiftSpin
  exact natDegree_comp_le.trans (by rw [natDegree_X_sub_C,Nat.mul_one])

def commonTailLength (d N:ℕ):ℕ:=if N=0 then 2*d else 2*d+1

def commonTailBase (A:ℚ) (d N:ℕ):ℚ:=
  2*A-2*d+((N-1:ℕ):ℚ)

def commonRowDenominator (A:ℚ) (d N:ℕ):ℚ[X]:=
  rowScalarDenominator A d N*
    affineRisingPoly 2 (commonTailBase A d N) (commonTailLength d N)

def missingRadialTail (A:ℚ) (d N r:ℕ):ℚ[X]:=
  affineRisingPoly 2 (commonTailBase A d N+commonTailLength (d-r) N) (2*r)

def localRowNumerator (A:ℚ) (d N:ℕ):ℚ[X]:=
  if N=0 then obsPoly A d 0 else rowNumeratorPoly A d N

def localRowDenominator (A:ℚ) (d N:ℕ):ℚ[X]:=
  if N=0 then obsDenominator A d 0 else rowDenominatorPoly A d N

def commonRowNumerator (A:ℚ) (d N r:ℕ):ℚ[X]:=
  shiftSpin (localRowNumerator (A+r) (d-r) N) r*missingRadialTail A d N r

theorem commonTailLength_add (d N r:ℕ) (R:r≤d):
    commonTailLength (d-r) N+2*r=commonTailLength d N:=by
  unfold commonTailLength
  split_ifs <;> omega

theorem commonRowDenominator_eval (A J:ℚ) (d N:ℕ):
    (commonRowDenominator A d N).eval J=
      poch (2*(A+J-d)) (2*N-1)*
        poch (2*(A+J-d)+((N-1:ℕ):ℚ)) (commonTailLength d N):=by
  unfold commonRowDenominator commonTailBase
  rw [eval_mul,rowScalarDenominator_eval,affineRisingPoly_eval,
    show 2*J+(2*A-2*(d:ℚ)+((N-1:ℕ):ℚ))=
      2*(A+J-d)+((N-1:ℕ):ℚ) by ring]

theorem localRowDenominator_eval (A J:ℚ) (d N:ℕ):
    (localRowDenominator A d N).eval J=(commonRowDenominator A d N).eval J:=by
  unfold localRowDenominator
  rw [commonRowDenominator_eval]
  split_ifs with H
  · rw [H,obsDenominator_eval]
    simp [commonTailLength,poch]
  · rw [rowDenominatorPoly,eval_mul,rowScalarDenominator_eval,tailDenominatorPoly_eval]
    simp [prefixBase,commonTailLength,H]

theorem missingRadialTail_eval (A J:ℚ) (d N r:ℕ):
    (missingRadialTail A d N r).eval J=
      poch (2*(A+J-d)+((N-1:ℕ):ℚ)+commonTailLength (d-r) N) (2*r):=by
  unfold missingRadialTail commonTailBase
  rw [affineRisingPoly_eval,
    show 2*J+(2*A-2*(d:ℚ)+((N-1:ℕ):ℚ)+commonTailLength (d-r) N)=
      2*(A+J-d)+((N-1:ℕ):ℚ)+commonTailLength (d-r) N by ring]

theorem commonRow_factor (A J:ℚ) (d N r:ℕ) (R:r≤d):
    (commonRowDenominator A d N).eval J=
      (localRowDenominator (A+r) (d-r) N).eval (J-2*r)*
        (missingRadialTail A d N r).eval J:=by
  rw [localRowDenominator_eval,commonRowDenominator_eval,commonRowDenominator_eval,
    missingRadialTail_eval,Nat.cast_sub R,
    show A+(r:ℚ)+(J-2*r)-((d:ℚ)-r)=A+J-d by ring,
    mul_assoc,←append,commonTailLength_add d N r R]

theorem commonRow_positive {A J:ℚ} (HA:1/2<A) (d N:ℕ) (HJ:2*(d:ℚ)≤J):
    0<(commonRowDenominator A d N).eval J:=by
  rw [commonRowDenominator_eval]
  have a0:0<A+J-(d:ℚ):=by linarith [Nat.cast_nonneg (α:=ℚ) d]
  exact mul_pos (positive (by positivity) _) (positive (by positivity) _)

theorem commonRowDenominator_degree (A:ℚ) (d N:ℕ) (HN:N≤2*d):
    (commonRowDenominator A d N).natDegree≤6*d:=by
  unfold commonRowDenominator
  have E:=natDegree_mul_le_of_le (rowScalarDenominator_degree A d N)
    (affineRisingPoly_degree 2 (commonTailBase A d N) (commonTailLength d N))
  unfold commonTailLength at E ⊢
  split_ifs at E ⊢ <;> omega

end
end AdS4CFT3.MellinOddKKRegularAngularPolynomial
