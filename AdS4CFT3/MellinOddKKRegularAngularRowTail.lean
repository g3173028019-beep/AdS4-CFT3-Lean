import AdS4CFT3.MellinOddKKRegularAngularObservationPolynomial
/-!
# Common exact tail denominator for one physical inverse row

The closed inverse at positive displacement N multiplies each
observation by (2a+x)_(N−1). Cancel this true prefix, leaving
(2a+x+N−1)_(2D−N+1). For every observed x≤N the residual
denominator is a contiguous subproduct of
(2a+N−1)_(2D+1), independent of x, and the actual complement
has exactly N factors. All cancellations use positive bases.
-/
namespace AdS4CFT3.MellinOddKKRegularAngularPolynomial
open Finset Polynomial
open MellinOddKKCompositionQuadrature (poch)
open MellinOddKKPrimaryAngularNormalization (positive)
open MellinOddKKPrimaryFourLegFactor (append)
noncomputable section

def tailLength (D N:ℕ):ℕ:=2*D-(N-1)
def prefixBase (a:ℚ) (N:ℕ):ℚ:=2*a+((N-1:ℕ):ℚ)
def tailComplement (a:ℚ) (D N x:ℕ):ℚ:=
  poch (prefixBase a N) x*
    poch (prefixBase a N+x+tailLength D N) (N-x)

theorem tailLength_eq {D N:ℕ} (N0:0<N) (HN:N≤2*D):
    tailLength D N+N=2*D+1:=by unfold tailLength;omega

theorem tailFactorization (a:ℚ) (D N x:ℕ)
    (N0:0<N) (HN:N≤2*D) (HX:x≤N):
    poch (prefixBase a N) (2*D+1)=
      poch (prefixBase a N+x) (tailLength D N)*
        tailComplement a D N x:=by
  unfold tailComplement
  have T:2*D+1=x+tailLength D N+(N-x):=by
    have:=tailLength_eq N0 HN
    omega
  conv_lhs=>rw [T,append,append]
  push_cast
  ring

theorem prefixFactorization (a:ℚ) (D N x:ℕ) (N0:0<N) (HN:N≤2*D):
    poch (2*a+x) (2*D)=poch (2*a+x) (N-1)*
      poch (prefixBase a N+x) (tailLength D N):=by
  have H:2*D=N-1+tailLength D N:=by unfold tailLength;omega
  conv_lhs=>rw [H,append]
  unfold prefixBase
  rw [show 2*a+(x:ℚ)+((N-1:ℕ):ℚ)=2*a+((N-1:ℕ):ℚ)+x by ring]

theorem tail_cancel {a:ℚ} (a0:0<a) (D N x:ℕ)
    (N0:0<N) (HN:N≤2*D) (HX:x≤N) (v:ℚ):
    poch (2*a+x) (N-1)*(v/poch (2*a+x) (2*D))=
      (v*tailComplement a D N x)/poch (prefixBase a N) (2*D+1):=by
  have B0:0<prefixBase a N:=by unfold prefixBase;positivity
  have P0:poch (2*a+x) (N-1)≠0:=(positive (by positivity) _).ne'
  have T0:poch (prefixBase a N+x) (tailLength D N)≠0:=
    (positive (by positivity) _).ne'
  have C0:tailComplement a D N x≠0:=by
    unfold tailComplement
    exact (mul_pos (positive B0 _) (positive (by positivity) _)).ne'
  rw [prefixFactorization a D N x N0 HN,tailFactorization a D N x N0 HN HX]
  field_simp [P0,T0,C0]
  <;> ring

end
end AdS4CFT3.MellinOddKKRegularAngularPolynomial
