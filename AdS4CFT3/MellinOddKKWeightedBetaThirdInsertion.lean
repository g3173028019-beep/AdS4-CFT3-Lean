import AdS4CFT3.MellinOddKKWeightedBetaOddShift
/-!
# Closed third centered insertion at every odd difference degree

The original odd binomial occupancy fixes the sign. The
additional centered power leaves two shifted reciprocal
Vandermonde products, with the exact factor v/(v+3/2).
This is the genuinely new cubic beta tilt for displacement four.
-/
namespace AdS4CFT3.MellinOddKKWeightedBetaThirdInsertion
open Finset
open MellinOddKKCompositionQuadrature (poch)
open MellinOddKKPrimaryAngularNormalization (positive)
open MellinOddKKPrimaryFourLegFactor (append)
open MellinOddKKWeightedCenteredDifference (central centeredWeighted)
open MellinOddKKCenteredBetaPairClosed (reciprocal)
open MellinOddKKWeightedBetaOddShift (odd_binomial)
noncomputable section

theorem ladder {x v:ℚ} (hx:0<x) (hv:0<v) (k e:ℕ):
    let y:=v+1/2
    (3/2+(e:ℚ))/(poch x k*poch y (e+2))=
      (1/y)*(1/(poch x k*poch (y+1) e)-
        v/(y+1)*(1/(poch x k*poch (y+2) e))) :=by
  let y:=v+1/2
  have hy:0<y:=by unfold y;positivity
  have X:poch x k≠0:=(positive hx _).ne'
  have Y1:poch (y+1) e≠0:=(positive (by positivity) _).ne'
  have Y2:poch (y+2) e≠0:=(positive (by positivity) _).ne'
  have F:poch y (e+2)=(y+e+1)*(y*poch (y+1) e):=by
    rw [show e+2=(e+1)+1 by omega,append,show e+1=1+e by omega,append]
    norm_num [poch]
    push_cast
    ring
  have G:poch y (e+2)=y*(y+1)*poch (y+2) e:=by
    rw [show e+2=2+e by omega,append]
    norm_num only [Nat.cast_ofNat]
    rw [show poch y 2=y*(y+1) by norm_num [poch] <;> ring]
  have T:0<y+(e:ℚ)+1:=by positivity
  change (3/2+(e:ℚ))/(poch x k*poch y (e+2))=
    (1/y)*(1/(poch x k*poch (y+1) e)-v/(y+1)*(1/(poch x k*poch (y+2) e)))
  calc
    _=(y+e+1)/(poch x k*poch y (e+2))-v/(poch x k*poch y (e+2)):=by
      unfold y;ring
    _=(1/y)*(1/(poch x k*poch (y+1) e))-v/(y*(y+1)*poch x k*poch (y+2) e):=by
      congr 1
      · rw [F];field_simp [X,Y1,hy.ne',T.ne'] <;> ring
      · rw [G];ring
    _=_:=by simp only [div_eq_mul_inv,mul_inv_rev];ring

theorem odd_three {u v:ℚ} (hu:0<u) (hv:0<v) (d:ℕ):
    centeredWeighted u v (2*d+1) 3=
      -(1/2:ℚ)^(2*d+1)*(((2*d+1:ℕ):ℚ)/2)*poch (1/2) d/(v+1/2)*
        (MellinOddKKWeightedBetaEvenShift.rec (u+1/2) (v+3/2) d-v/(v+3/2)*MellinOddKKWeightedBetaEvenShift.rec (u+1/2) (v+5/2) d):=by
  let x:=u+1/2;let y:=v+1/2
  have hx:0<x:=by unfold x;positivity
  have hy:0<y:=by unfold y;positivity
  unfold centeredWeighted
  rw [show 2*d+1+1=(2*d+1)+1 by rfl,sum_range_succ]
  have O:central u (2*d+1)=0:=by simp [central,show (2*d+1)%2≠0 by omega]
  rw [O];simp only [mul_zero,zero_mul,add_zero]
  rw [MellinOddKKPhysicalEvenCollinearExpansion.even_sum]
  · have E:(∑k∈range (d+1),(-1:ℚ)^(2*d+1-2*k)*((2*d+1).choose (2*k):ℚ)*
          central u (2*k)*central v (2*d+1-2*k+3))=
      (-(((2*d+1:ℕ):ℚ)/2)*poch (1/2) d/y)*
        ∑k∈range (d+1),((d.choose k:ℚ)/(poch x k*poch (y+1) (d-k))-
          (v/(y+1))*((d.choose k:ℚ)/(poch x k*poch (y+2) (d-k)))):=by
      rw [mul_sum]
      apply sum_congr rfl
      intro k hk
      have K:k≤d:=by have:=mem_range.mp hk;omega
      let e:=d-k
      rw [show 2*d+1-2*k=2*e+1 by unfold e;omega,pow_succ,pow_mul]
      norm_num only [neg_sq,one_pow,one_mul]
      rw [show 2*e+1+3=2*(e+2) by omega]
      unfold central
      rw [if_pos (by omega:2*k%2=0),if_pos (by omega:2*(e+2)%2=0),
        show 2*k/2=k by omega,show 2*(e+2)/2=e+2 by omega]
      rw [show poch (1/2) (e+2)=(3/2+(e:ℚ))*poch (1/2) (e+1) by
        rw [show e+2=(e+1)+1 by omega,append];norm_num [poch];push_cast;ring]
      change (-1:ℚ)*((2*d+1).choose (2*k):ℚ)*(poch (1/2) k/poch x k)*
        ((3/2+(e:ℚ))*poch (1/2) (e+1)/poch y (e+2))=_
      rw [show (-1:ℚ)*((2*d+1).choose (2*k):ℚ)*(poch (1/2) k/poch x k)*
        ((3/2+(e:ℚ))*poch (1/2) (e+1)/poch y (e+2))=
        -(((2*d+1).choose (2*k):ℚ)*poch (1/2) k*poch (1/2) (e+1))*
          ((3/2+(e:ℚ))/(poch x k*poch y (e+2))) by ring]
      rw [odd_binomial d k K,show d-k=e by rfl,ladder hx hv k e]
      ring
    rw [E,sum_sub_distrib,←mul_sum,reciprocal hx (by positivity),reciprocal hx (by positivity)]
    unfold MellinOddKKWeightedBetaEvenShift.rec x y
    rw [show v+1/2+1=v+3/2 by ring,show v+1/2+2=v+5/2 by ring]
    ring
  · intro k hk
    simp [central,show (2*k+1)%2≠0 by omega]

#print axioms odd_three
end
end AdS4CFT3.MellinOddKKWeightedBetaThirdInsertion
