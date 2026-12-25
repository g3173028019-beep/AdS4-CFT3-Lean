import AdS4CFT3.MellinOddKKGeneralLiveMarkDifference
import AdS4CFT3.MellinOddKKAllShiftedBetaTilt
/-!
# True marked angular beta normalization including every clipped spin

The marked degree cap is C=min(M,2D), whether or not the total
incoming spin is large compared to radial depth. Repeating the
finite factorization with that actual cap (rather than assuming
C=2D) gives the short beta tilt for every surviving original mark.
This addresses low-spin clipping directly, not by extending a
regular-spin rational coefficient through its apparent poles.
-/
namespace AdS4CFT3.MellinOddKKAllClippedMarkDifference
open Finset
open MellinOddKKCompositionQuadrature (poch)
open MellinOddKKPrimaryFourLegFactor (append)
open MellinOddKKPrimaryAngularNormalization (positive)
open MellinOddKKDirichletNodeFunctional (B)
open MellinOddKKBandLimitedDescendant (coeff)
open MellinOddKKFactoredLiveMark (live)
open MellinOddKKBetaShiftedDifference (shifted)
open MellinOddKKAllShiftedBetaTilt (short)
noncomputable section

theorem factor {a:ℚ} (ha:0<a) (C x h k:ℕ) (H:h≤C) (K:k≤C-h):
    poch (a+x) (C-h-k)*poch (2*a+x+((C-k:ℕ):ℚ)) k/
      poch (2*a+x) C=B (a+x) (a+h) (C-h-k) 0/poch (2*a+x) h:=by
  let j:=C-h
  have E:C-k=h+(j-k):=by unfold j;omega
  have F:C=(C-k)+k:=by omega
  have P:poch (2*a+x) C=poch (2*a+x) (C-k)*
      poch (2*a+x+((C-k:ℕ):ℚ)) k:=by rw [←append,←F]
  have Q:poch (2*a+x) (C-k)=poch (2*a+x) h*poch (2*a+x+h) (j-k):=by
    rw [←append,←E]
  have R:poch (2*a+x+((C-k:ℕ):ℚ)) k≠0:=(positive (by positivity) _).ne'
  rw [P,Q]
  unfold B
  simp only [poch,mul_one,Nat.add_zero]
  rw [show a+(x:ℚ)+(a+h)=2*a+x+h by ring]
  change poch (a+x) (j-k)*poch (2*a+x+((C-k:ℕ):ℚ)) k/
    (poch (2*a+x) h*poch (2*a+x+h) (j-k)*poch (2*a+x+((C-k:ℕ):ℚ)) k)=_
  rw [mul_div_mul_right _ _ R]
  ring

def clippedMark (z:ℚ) (M D x h:ℕ):ℚ:=
    let a:=z+D+(M-2*D:ℕ);let j:=min M (2*D)-h
    coeff M D j z*(x.descFactorial h:ℚ)/poch (2*a+x) h*
      short (z-1/2) (a+h) j (x-h)

theorem exact {z:ℚ} (hz:1/2<z) (m D x h:ℕ) (H:h≤min (2*m) (2*D)) (X:h≤x):
    let M:=2*m;let s:=M-2*D;let a:=z+D+s;let C:=min M (2*D);let j:=C-h
    live (z+D) (z-1/2) z s M M D j x/poch (2*a+x) C=clippedMark z M D x h:=by
  let M:=2*m;let s:=M-2*D;let a:=z+D+s;let C:=min M (2*D);let j:=C-h
  have CM:C≤M:=by unfold C;omega
  have J:j≤M:=by unfold j;omega
  have a0:0<a:=by unfold a;positivity
  have CS:M=s+C:=by unfold s C;omega
  change live (z+D) (z-1/2) z s M M D j x/poch (2*a+x) C=_
  unfold clippedMark
  change _=coeff M D j z*(x.descFactorial h:ℚ)/poch (2*a+x) h*
    short (z-1/2) (a+h) j (x-h)
  rw [←MellinOddKKAllShiftedBetaTilt.actual (by linarith:0<z-1/2)
    (by positivity:0<a+h),show a+(h:ℚ)+((x-h:ℕ):ℚ)=a+x by rw [Nat.cast_sub X];ring]
  unfold live shifted
  simp only [mul_div_assoc,Finset.sum_div,mul_sum]
  apply sum_congr rfl
  intro k hk
  have K:k≤j:=by have:=mem_range.mp hk;omega
  have E:M-j-s=h:=by unfold j;omega
  have MK:M-(M-k)=k:=by omega
  have KC:k≤C:=by unfold j at K;omega
  have SC:(M:ℚ)=s+C:=by exact_mod_cast CS
  have B0:2*(z+(D:ℚ))+(↑M-k)+s+x=2*a+x+((C-k:ℕ):ℚ):=by
    rw [Nat.cast_sub KC,SC];unfold a;ring
  have Z:(-1:ℚ)^(M-j)*(-1)^(j-k)=(-1)^k:=by
    rw [←pow_add,show M-j+(j-k)=M-k by omega]
    have T:=MellinOddKKBarnesCrossedMoment.signed M k (by omega)
    rw [show (-1:ℚ)^M=1 by unfold M;rw [pow_mul];norm_num,one_mul] at T
    exact T.symm
  rw [E,MK,B0]
  calc
    _=coeff M D j z*(x.descFactorial h:ℚ)*
      ((-1:ℚ)^(M-j)*(-1)^(j-k))*(j.choose k:ℚ)*B (z-1/2) (z-1/2) k 0*
      (poch (a+x) (j-k)*poch (2*a+x+((C-k:ℕ):ℚ)) k/
        poch (2*a+x) C):=by unfold a;ring
    _=_:=by rw [Z,factor a0 C x h k H (by unfold j at K;exact K)];ring

#print axioms exact
end
end AdS4CFT3.MellinOddKKAllClippedMarkDifference
