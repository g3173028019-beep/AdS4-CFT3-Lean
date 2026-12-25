import AdS4CFT3.MellinOddKKWeightedBetaEvenShift
/-!
# Exact joint shift of a reciprocal Vandermonde product

The beta insertion formulas use the actual reciprocal
Vandermonde ratio at shifted second parameter and lowered
finite degree. For s≥2k, D≥k, three exact Pochhammer splits
give a short ratio whose lengths depend only on the shifts.
This covers all five ratios needed at displacement four,
and also their higher-tilt extensions.
-/
namespace AdS4CFT3.MellinOddKKReciprocalVandermondeShift
open MellinOddKKCompositionQuadrature (poch)
open MellinOddKKPrimaryAngularNormalization (positive)
open MellinOddKKPrimaryFourLegFactor (append)
open MellinOddKKWeightedBetaEvenShift (rec)
noncomputable section

def ratio (x y:ℚ) (D s k:ℕ):ℚ:=
    let T:=x+y+D-1
    poch (x+((D-k:ℕ):ℚ)) k*poch y s*poch (T+D) (s-2*k)/
      (poch (y+D) (s-k)*poch T (s-k))

theorem exact {x y:ℚ} (hx:0<x) (hy:0<y) (hxy:1<x+y) (D s k:ℕ)
    (K:k≤D) (S:2*k≤s):
    rec x (y+s) (D-k)=rec x y D*ratio x y D s k:=by
  let T:ℚ:=x+y+D-1
  have T0:0<T:=by unfold T;linarith [Nat.cast_nonneg (α:=ℚ) D]
  have N:poch T (s-k)*poch (T+((s-k:ℕ):ℚ)) (D-k)=
      poch T D*poch (T+D) (s-2*k):=by
    rw [←append,←append,show s-k+(D-k)=D+(s-2*k) by omega]
  have Y:poch y s*poch (y+s) (D-k)=poch y D*poch (y+D) (s-k):=by
    rw [←append,←append,show s+(D-k)=D+(s-k) by omega]
  have X:poch x D=poch x (D-k)*poch (x+((D-k:ℕ):ℚ)) k:=by
    rw [←append,show D-k+k=D by omega]
  have P:poch T (s-k)≠0:=(positive T0 _).ne'
  have Q:poch y s≠0:=(positive hy _).ne'
  have N':poch (T+((s-k:ℕ):ℚ)) (D-k)=poch T D*poch (T+D) (s-2*k)/poch T (s-k):=by
    apply (eq_div_iff P).2
    linear_combination N
  have Y':poch (y+s) (D-k)=poch y D*poch (y+D) (s-k)/poch y s:=by
    apply (eq_div_iff Q).2
    linear_combination Y
  unfold rec ratio
  dsimp only
  rw [show x+(y+(s:ℚ))+((D-k:ℕ):ℚ)-1=T+((s-k:ℕ):ℚ) by
    unfold T;rw [Nat.cast_sub K,Nat.cast_sub (by omega:k≤s)];ring,N',Y',X]
  have A:poch x (D-k)≠0:=(positive hx _).ne'
  have B:poch (x+((D-k:ℕ):ℚ)) k≠0:=(positive (by positivity) _).ne'
  have C:poch y D≠0:=(positive hy _).ne'
  have E:poch (y+D) (s-k)≠0:=(positive (by positivity) _).ne'
  change (poch T D*poch (T+D) (s-2*k)/poch T (s-k))/
    (poch x (D-k)*(poch y D*poch (y+D) (s-k)/poch y s))=
    (poch T D/(poch x (D-k)*poch (x+((D-k:ℕ):ℚ)) k*poch y D))*
      (poch (x+((D-k:ℕ):ℚ)) k*poch y s*poch (T+D) (s-2*k)/
        (poch (y+D) (s-k)*poch T (s-k)))
  field_simp [P,Q,A,B,C,E] <;> ring

#print axioms exact
end
end AdS4CFT3.MellinOddKKReciprocalVandermondeShift
