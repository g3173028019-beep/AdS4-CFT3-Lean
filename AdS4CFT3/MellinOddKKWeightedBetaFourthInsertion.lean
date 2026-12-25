import AdS4CFT3.MellinOddKKWeightedBetaEvenShift
/-!
# Closed fourth centered insertion at every even difference degree

The true even centered beta moments are evaluated at the
fourth second-variable insertion. Factoring the two extra
rising factors leaves three reciprocal Vandermonde sums, with
exact coefficients 1, −2v/y, v(v+1)/(y(y+1)). No angular
node or finite-depth fit enters the result.
-/
namespace AdS4CFT3.MellinOddKKWeightedBetaFourthInsertion
open Finset
open MellinOddKKCompositionQuadrature (poch)
open MellinOddKKPrimaryAngularNormalization (positive)
open MellinOddKKPrimaryFourLegFactor (append)
open MellinOddKKWeightedCenteredDifference (central centeredWeighted)
open MellinOddKKCenteredBetaPairClosed (half_binomial reciprocal)
noncomputable section

theorem ladder {x v:ℚ} (hx:0<x) (hv:0<v) (k e:ℕ):
    let y:=v+1/2
    ((1/2+(e:ℚ))*(3/2+(e:ℚ)))/(poch x k*poch y (e+2))=
      1/(poch x k*poch y e)-2*v/y*(1/(poch x k*poch (y+1) e))+
        v*(v+1)/(y*(y+1))*(1/(poch x k*poch (y+2) e)):=by
  let y:=v+1/2
  have hy:0<y:=by unfold y;positivity
  have X:poch x k≠0:=(positive hx _).ne'
  have Y:poch y e≠0:=(positive hy _).ne'
  have Y1:poch (y+1) e≠0:=(positive (by positivity) _).ne'
  have Y2:poch (y+2) e≠0:=(positive (by positivity) _).ne'
  have A:poch y (e+2)=(y+e)*(y+e+1)*poch y e:=by
    rw [append]
    norm_num [poch]
    ring
  have F:poch y (e+2)=(y+e+1)*(y*poch (y+1) e):=by
    rw [show e+2=(e+1)+1 by omega,append,show e+1=1+e by omega,append]
    norm_num [poch]
    push_cast
    ring
  have G:poch y (e+2)=y*(y+1)*poch (y+2) e:=by
    rw [show e+2=2+e by omega,append]
    norm_num only [Nat.cast_ofNat]
    rw [show poch y 2=y*(y+1) by norm_num [poch] <;> ring]
  change ((1/2+(e:ℚ))*(3/2+(e:ℚ)))/(poch x k*poch y (e+2))=
    1/(poch x k*poch y e)-2*v/y*(1/(poch x k*poch (y+1) e))+
      v*(v+1)/(y*(y+1))*(1/(poch x k*poch (y+2) e))
  calc
    _=(y+e)*(y+e+1)/(poch x k*poch y (e+2))-
      2*v*(y+e+1)/(poch x k*poch y (e+2))+
      v*(v+1)/(poch x k*poch y (e+2)):=by unfold y;ring
    _=_:=by
      have A0:0<y+(e:ℚ):=by positivity
      have A1:0<y+(e:ℚ)+1:=by positivity
      congr 1
      · congr 1
        · rw [A];field_simp [X,Y,A0.ne',A1.ne']
        · rw [F];field_simp [X,Y1,hy.ne',A1.ne'] <;> ring
      · rw [G];simp only [div_eq_mul_inv,mul_inv_rev];ring

theorem even_four {u v:ℚ} (hu:0<u) (hv:0<v) (d:ℕ):
    centeredWeighted u v (2*d) 4=(1/4:ℚ)^d*poch (1/2) d*
      (MellinOddKKWeightedBetaEvenShift.rec (u+1/2) (v+1/2) d-2*v/(v+1/2)*MellinOddKKWeightedBetaEvenShift.rec (u+1/2) (v+3/2) d+
        v*(v+1)/((v+1/2)*(v+3/2))*MellinOddKKWeightedBetaEvenShift.rec (u+1/2) (v+5/2) d):=by
  let x:=u+1/2;let y:=v+1/2
  have hx:0<x:=by unfold x;positivity
  have hy:0<y:=by unfold y;positivity
  unfold centeredWeighted
  rw [pow_mul,show (1/2:ℚ)^2=1/4 by norm_num,MellinOddKKPhysicalEvenCollinearExpansion.even_sum]
  · have E:(∑k∈range (d+1),(-1:ℚ)^(2*d-2*k)*((2*d).choose (2*k):ℚ)*
        central u (2*k)*central v (2*d-2*k+4))=
      poch (1/2) d*∑k∈range (d+1),
        ((d.choose k:ℚ)/(poch x k*poch y (d-k))-
          (2*v/y)*((d.choose k:ℚ)/(poch x k*poch (y+1) (d-k)))+
          (v*(v+1)/(y*(y+1)))*((d.choose k:ℚ)/(poch x k*poch (y+2) (d-k)))):=by
      rw [mul_sum]
      apply sum_congr rfl
      intro k hk
      have K:k≤d:=by have:=mem_range.mp hk;omega
      let e:=d-k
      rw [show 2*d-2*k=2*e by unfold e;omega,pow_mul]
      norm_num only [neg_sq,one_pow,one_mul]
      rw [show 2*e+4=2*(e+2) by omega]
      unfold central
      rw [if_pos (by omega:2*k%2=0),if_pos (by omega:2*(e+2)%2=0),
        show 2*k/2=k by omega,show 2*(e+2)/2=e+2 by omega]
      have P:poch (1/2) (e+2)=(1/2+(e:ℚ))*(3/2+(e:ℚ))*poch (1/2) e:=by
        rw [append];norm_num [poch];ring
      rw [P]
      change ((2*d).choose (2*k):ℚ)*(poch (1/2) k/poch x k)*
          (((1/2+(e:ℚ))*(3/2+(e:ℚ)))*poch (1/2) e/poch y (e+2))=_
      rw [show ((2*d).choose (2*k):ℚ)*(poch (1/2) k/poch x k)*
        (((1/2+(e:ℚ))*(3/2+(e:ℚ)))*poch (1/2) e/poch y (e+2))=
        (((2*d).choose (2*k):ℚ)*poch (1/2) k*poch (1/2) e)*
          (((1/2+(e:ℚ))*(3/2+(e:ℚ)))/(poch x k*poch y (e+2))) by ring]
      rw [half_binomial d k K,show d-k=e by rfl]
      rw [ladder hx hv k e]
      ring
    rw [E,sum_add_distrib,sum_sub_distrib,←mul_sum,←mul_sum,
      reciprocal hx hy,reciprocal hx (by positivity),reciprocal hx (by positivity)]
    unfold MellinOddKKWeightedBetaEvenShift.rec x y
    rw [show v+1/2+1=v+3/2 by ring,show v+1/2+2=v+5/2 by ring]
    ring
  · intro k hk
    simp [central,show (2*k+1)%2≠0 by omega]

#print axioms even_four
end
end AdS4CFT3.MellinOddKKWeightedBetaFourthInsertion
