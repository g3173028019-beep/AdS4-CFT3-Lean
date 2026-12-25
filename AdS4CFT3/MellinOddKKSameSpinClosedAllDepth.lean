import AdS4CFT3.MellinOddKKTopRootReflectedProfile
import AdS4CFT3.MellinOddKKCollinearDirectIncoming
/-!
# Fully collapsed physical same-spin descendant at all depths

Combine the genuine top-root beta-binomial contraction with the
original absolute four-leg and radial normalization. All spin
length rising ladders cancel, leaving three d-length factors
and one 2d-length factor. This is the actual original AdS Ward
same-spin transfer, including clipped J<2d, not extrapolation
from the first three radial bands.
-/
namespace AdS4CFT3.MellinOddKKSameSpinClosedAllDepth
open MellinOddKKCompositionQuadrature (poch)
open MellinOddKKPrimaryAngularNormalization (positive)
open MellinOddKKPrimaryFourLegFactor (append)
open MellinOddKKCollinearDirectIncoming (duplicate)
open MellinOddKKSameSpinTopRoot (topMark endpoint ladder)
open MellinOddKKClippedRadialNormalizer (clipped rawZero)
open MellinOddKKGeneralRadialEnvelopeFactor (lowest)
open MellinOddKKChargeReadout (a₀ head₀)
open MellinOddKKRationalPhysicalProjection (transfer)
noncomputable section

def closed (A:ℚ) (J d:ℕ):ℚ:=
  poch (A+J) d^2*poch (2*A+J-1) (2*d)/
    (16^d*(d.factorial:ℚ)*poch (A+J-1/2) d*poch (A+J+1/2) d*poch (2*A+J-1/2) d)

/-- Exchange the order of the two finite rising ladders without
using Gamma functions or a nonvanishing hypothesis. -/
theorem interchange (z:ℚ) (a b:ℕ):
    poch z a*poch (z+a) b=poch z b*poch (z+b) a:=by
  rw [←append,←append,Nat.add_comm]

theorem reduce {A:ℚ} (hA:1<A) (J d:ℕ):
    rawZero A J d*(poch (A+d) J^2/poch (2*(A+d)) (2*J))*
      (poch (A+J) d^2*poch (2*A+J-1) J/(poch A d^2*poch (2*A+2*d+J-1) J))=
    closed A J d:=by
  have A0:0<A:=by linarith
  have J0:0≤(J:ℚ):=by positivity
  have D0:0≤(d:ℚ):=by positivity
  have L:=interchange A d J
  have M:=interchange (2*A) (2*d) (2*J)
  have N:=interchange (2*A+J-1) (2*d) J
  rw [show 2*A+((2*d:ℕ):ℚ)=2*(A+d) by push_cast;ring,
    show 2*A+((2*J:ℕ):ℚ)=2*(A+J) by push_cast;ring] at M
  rw [show 2*A+J-1+((2*d:ℕ):ℚ)=2*A+2*d+J-1 by push_cast;ring,
    show 2*A+J-1+(J:ℚ)=2*(A+J-1/2) by ring] at N
  have S:poch (2*(A+J)) (2*d)=4^d*poch (A+J) d*poch (A+J+1/2) d:=duplicate _ _
  have T:poch (2*(A+J-1/2)) (2*d)=4^d*poch (A+J-1/2) d*poch (A+J) d:=by
    rw [duplicate,show A+J-1/2+1/2=A+J by ring]
  have U:poch A d≠0:=(positive A0 _).ne'
  have V:poch (A+J) d≠0:=(positive (by positivity) _).ne'
  have W:poch A J≠0:=(positive A0 _).ne'
  have P:poch (2*A) (2*d)≠0:=(positive (by positivity) _).ne'
  have Q:poch (2*(A+d)) (2*J)≠0:=(positive (by positivity) _).ne'
  have R:poch (2*(A+J)) (2*d)≠0:=(positive (by positivity) _).ne'
  have R':poch (2*(A+J-1/2)) (2*d)≠0:=(positive (by linarith) _).ne'
  have B:poch (2*A+J-1/2) d≠0:=(positive (by linarith) _).ne'
  have F:poch (2*A+2*d+J-1) J≠0:=(positive (by linarith) _).ne'
  have G:(d.factorial:ℚ)≠0:=by positivity
  have L':poch (A+d) J=poch A J*poch (A+J) d/poch A d:=by
    apply (eq_div_iff U).2;linear_combination L
  have M':poch (2*A) (2*J)=poch (2*A) (2*d)*poch (2*(A+d)) (2*J)/poch (2*(A+J)) (2*d):=by
    apply (eq_div_iff R).2;linear_combination -M
  have N':poch (2*A+J-1) J/poch (2*A+2*d+J-1) J=
      poch (2*A+J-1) (2*d)/poch (2*(A+J-1/2)) (2*d):=by
    apply (div_eq_div_iff F R').2;linear_combination -N
  unfold rawZero closed
  rw [L',M']
  rw [show poch (A+J) d^2*poch (2*A+J-1) J/(poch A d^2*poch (2*A+2*d+J-1) J)=
      (poch (A+J) d^2/poch A d^2)*(poch (2*A+J-1) J/poch (2*A+2*d+J-1) J) by ring,N',S,T]
  have H:poch (A+J+1/2) d≠0:=(positive (by positivity) _).ne'
  have K:poch (A+J-1/2) d≠0:=(positive (by linarith) _).ne'
  have D:(4:ℚ)^d≠0:=by positivity
  rw [show (16:ℚ)^d=(4:ℚ)^d*(4:ℚ)^d by rw [←mul_pow];norm_num]
  field_simp [U,V,W,P,Q,B,F,G,H,K,D] <;> ring

theorem actual (p i j d:ℕ) (hp:1<(p:ℚ)):
    transfer p i (2*j) d (2*j)=head₀ p i (2*j)*closed (a₀ p+i) (2*j) d:=by
  let A:=a₀ (p:ℚ)+i;let J:=2*j
  have A0:1<A:=by unfold A a₀;linarith [Nat.cast_nonneg (α:=ℚ) i]
  rw [←MellinOddKKScalarTopRoot.exact p i j d hp]
  unfold MellinOddKKScalarTopRoot.computed
  dsimp only
  rw [MellinOddKKTopRootReflectedProfile.exact A0 j d]
  have V:1<(p:ℤ)+4+2*i:=by omega
  have E:((↑((p:ℤ)+4+2*i):ℚ)/2)=A:=by unfold A a₀;push_cast;ring
  have R:=MellinOddKKClippedRadialNormalizer.absolute ((p:ℤ)+4+2*i) j d V
  rw [MellinOddKKClippedRadialNormalizer.raw_actual _ _ _ V,E] at R
  change rawZero A J d*lowest A J d=clipped A J d at R
  change head₀ p i J*clipped A J d*endpoint A J d*
      (poch (A+J) d^2*poch (2*A+J-1) J/(poch A d^2*poch (2*A+2*d+J-1) J))=_
  rw [←R]
  calc
    _=head₀ p i J*(rawZero A J d*(lowest A J d*endpoint A J d)*
      (poch (A+J) d^2*poch (2*A+J-1) J/(poch A d^2*poch (2*A+2*d+J-1) J))):=by ring
    _=_:=by rw [←ladder A J d,reduce A0]

#print axioms actual
end
end AdS4CFT3.MellinOddKKSameSpinClosedAllDepth
