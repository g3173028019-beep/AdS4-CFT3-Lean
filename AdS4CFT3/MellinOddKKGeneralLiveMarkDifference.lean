import AdS4CFT3.MellinOddKKBetaShiftedDifference
import AdS4CFT3.MellinOddKKPrunedShellNormalizedReadout
/-!
# Exact all-depth beta factorization of the original live angular marks

At Taylor displacement x the h=2D−j live offset satisfies h≤x.
Splitting the original common Pochhammer denominator at h leaves
a normalized beta factor with parameters a+x and a+h. The
finite difference degree is j, not the full original spin cap.
This identity applies before the inverse collinear projection.
It preserves signed physical source coefficients and directly
permits the symmetric closed moment at x=h.
-/
namespace AdS4CFT3.MellinOddKKGeneralLiveMarkDifference
open Finset
open MellinOddKKCompositionQuadrature (poch)
open MellinOddKKPrimaryFourLegFactor (append)
open MellinOddKKPrimaryAngularNormalization (positive)
open MellinOddKKDirichletNodeFunctional (B)
open MellinOddKKBandLimitedDescendant (coeff)
open MellinOddKKFactoredLiveMark (live)
open MellinOddKKBetaShiftedDifference (shifted)
noncomputable section

theorem factor {a:ℚ} (ha:0<a) (D x h k:ℕ) (H:h≤2*D) (K:k≤2*D-h):
    poch (a+x) (2*D-h-k)*poch (2*a+x+((2*D-k:ℕ):ℚ)) k/
      poch (2*a+x) (2*D)=B (a+x) (a+h) (2*D-h-k) 0/poch (2*a+x) h:=by
  let j:=2*D-h
  have E:2*D-k=h+(j-k):=by unfold j;omega
  have F:2*D=(2*D-k)+k:=by omega
  have P:poch (2*a+x) (2*D)=poch (2*a+x) (2*D-k)*
      poch (2*a+x+((2*D-k:ℕ):ℚ)) k:=by rw [←append,←F]
  have Q:poch (2*a+x) (2*D-k)=poch (2*a+x) h*poch (2*a+x+h) (j-k):=by
    rw [←append,←E]
  have R:poch (2*a+x+((2*D-k:ℕ):ℚ)) k≠0:=(positive (by positivity) _).ne'
  have S:poch (2*a+x) h≠0:=(positive (by positivity) _).ne'
  have T:poch (2*a+x+h) (j-k)≠0:=(positive (by positivity) _).ne'
  rw [P,Q]
  unfold B
  simp only [poch,mul_one,Nat.add_zero]
  rw [show a+(x:ℚ)+(a+h)=2*a+x+h by ring]
  change poch (a+x) (j-k)*poch (2*a+x+((2*D-k:ℕ):ℚ)) k/
    (poch (2*a+x) h*poch (2*a+x+h) (j-k)*poch (2*a+x+((2*D-k:ℕ):ℚ)) k)=_
  rw [mul_div_mul_right _ _ R]
  change poch (a+x) (j-k)/(poch (2*a+x) h*poch (2*a+x+h) (j-k))=
    poch (a+x) (j-k)/poch (2*a+x+h) (j-k)/poch (2*a+x) h
  ring

theorem normalized {z:ℚ} (hz:1/2<z) (m D x h:ℕ) (HD:D≤m) (H:h≤2*D):
    let M:=2*m;let s:=M-2*D;let a:=z+D+s;let j:=2*D-h
    live (z+D) (z-1/2) z s M M D j x/poch (2*a+x) (2*D)=
      coeff M D j z*(x.descFactorial h:ℚ)/poch (2*a+x) h*
        shifted (z-1/2) (a+x) (a+h) j:=by
  let M:=2*m;let s:=M-2*D;let a:=z+D+s;let j:=2*D-h
  have MD:2*D≤M:=by unfold M;omega
  have J:j≤M:=by unfold j;omega
  have a0:0<a:=by unfold a;positivity
  change live (z+D) (z-1/2) z s M M D j x/poch (2*a+x) (2*D)=_
  unfold live shifted
  simp only [mul_div_assoc,Finset.sum_div,mul_sum]
  apply sum_congr rfl
  intro k hk
  have K:k≤j:=by have:=mem_range.mp hk;omega
  have E:M-j-s=h:=by unfold s j;omega
  have MK:M-(M-k)=k:=by omega
  have S:(s:ℚ)=M-2*D:=by unfold s;rw [Nat.cast_sub MD];push_cast;ring
  have B0:2*(z+(D:ℚ))+(↑M-k)+s+x=2*a+x+((2*D-k:ℕ):ℚ):=by
    rw [Nat.cast_sub (by unfold j at K;omega: k≤2*D)]
    unfold a;rw [S];push_cast;ring
  have Z:(-1:ℚ)^(M-j)*(-1)^(j-k)=(-1)^k:=by
    rw [←pow_add,show M-j+(j-k)=M-k by omega]
    have T:=MellinOddKKBarnesCrossedMoment.signed M k (by omega)
    rw [show (-1:ℚ)^M=1 by unfold M;rw [pow_mul];norm_num,one_mul] at T
    exact T.symm
  rw [E,MK,B0]
  calc
    _=coeff M D j z*(x.descFactorial h:ℚ)*
      ((-1:ℚ)^(M-j)*(-1)^(j-k))*(j.choose k:ℚ)*B (z-1/2) (z-1/2) k 0*
      (poch (a+x) (j-k)*poch (2*a+x+((2*D-k:ℕ):ℚ)) k/
        poch (2*a+x) (2*D)):=by unfold a;ring
    _=_:=by rw [Z,factor a0 D x h k H (by unfold j at K;exact K)];ring

#print axioms normalized
end
end AdS4CFT3.MellinOddKKGeneralLiveMarkDifference
