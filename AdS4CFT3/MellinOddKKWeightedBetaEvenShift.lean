import AdS4CFT3.MellinOddKKWeightedCenteredDifference
/-!
# Single Vandermonde sums for the second centered-power insertion

For an even difference degree, the even quadratic insertion
raises one centered rising factor by one step. Split that
linear factor into its denominator plus the complementary
constant. Both resulting reciprocal-binomial convolutions
have the previously proved closed Vandermonde evaluation.
-/
namespace AdS4CFT3.MellinOddKKWeightedBetaEvenShift
open Finset
open MellinOddKKCompositionQuadrature (poch)
open MellinOddKKPrimaryAngularNormalization (positive)
open MellinOddKKPrimaryFourLegFactor (append)
open MellinOddKKWeightedCenteredDifference (central centeredWeighted)
open MellinOddKKCenteredBetaPairClosed (half_binomial reciprocal)
noncomputable section

def rec (x y:ℚ) (d:ℕ):ℚ:=
  poch (x+y+d-1) d/(poch x d*poch y d)

theorem even_zero {u v:ℚ} (hu:0<u) (hv:0<v) (d:ℕ):
    centeredWeighted u v (2*d) 0=(1/4:ℚ)^d*poch (1/2) d*rec (u+1/2) (v+1/2) d:=by
  rw [←MellinOddKKWeightedCenteredDifference.exact hu hv (2*d) (2*d) 0 (by omega)]
  simp only [pow_zero,mul_one]
  rw [MellinOddKKCenteredBetaPair.measured,MellinOddKKCenteredBetaPairClosed.actual hu hv]
  unfold rec
  rw [show u+1/2+(v+1/2)+d-1=u+v+d by ring,show (1/4:ℚ)=(4:ℚ)⁻¹ by norm_num]
  simp only [div_eq_mul_inv,mul_inv_rev,inv_pow]
  ring

theorem even_two {u v:ℚ} (hu:0<u) (hv:0<v) (d:ℕ):
    centeredWeighted u v (2*d) 2=(1/4:ℚ)^d*poch (1/2) d*
      (rec (u+1/2) (v+1/2) d-v/(v+1/2)*rec (u+1/2) (v+3/2) d):=by
  let x:=u+1/2;let y:=v+1/2
  have hx:0<x:=by unfold x;positivity
  have hy:0<y:=by unfold y;positivity
  unfold centeredWeighted
  rw [pow_mul,show (1/2:ℚ)^2=1/4 by norm_num,MellinOddKKPhysicalEvenCollinearExpansion.even_sum]
  · have E:(∑k∈range (d+1),(-1:ℚ)^(2*d-2*k)*((2*d).choose (2*k):ℚ)*
        central u (2*k)*central v (2*d-2*k+2))=
        poch (1/2) d*∑k∈range (d+1),((d.choose k:ℚ)/(poch x k*poch y (d-k))-
          (v/y)*((d.choose k:ℚ)/(poch x k*poch (y+1) (d-k)))):=by
      rw [mul_sum]
      apply sum_congr rfl;intro k hk
      have K:k≤d:=by have:=mem_range.mp hk;omega
      let e:=d-k
      have P:poch y (e+1)=y*poch (y+1) e:=by
        rw [show e+1=1+e by omega,append,poch,poch];norm_num
      have Q:poch y (e+1)=(y+e)*poch y e:=rfl
      have X:poch x k≠0:=(positive hx _).ne'
      have Y:poch y e≠0:=(positive hy _).ne'
      have Z:poch (y+1) e≠0:=(positive (by positivity) _).ne'
      have T:(y+(e:ℚ))≠0:=by positivity
      have Y0:y≠0:=hy.ne'
      rw [show 2*d-2*k=2*e by unfold e;omega,pow_mul]
      norm_num only [neg_sq,one_pow,one_mul]
      rw [show 2*e+2=2*(e+1) by omega]
      unfold central
      rw [if_pos (by omega:2*k%2=0),if_pos (by omega:2*(e+1)%2=0),
        show 2*k/2=k by omega,show 2*(e+1)/2=e+1 by omega,show poch (1/2) (e+1)=(1/2+(e:ℚ))*poch (1/2) e by rfl]
      change ((2*d).choose (2*k):ℚ)*(poch (1/2) k/poch x k)*
        ((1/2+e)*poch (1/2) e/poch y (e+1))=_
      rw [show ((2*d).choose (2*k):ℚ)*(poch (1/2) k/poch x k)*
          ((1/2+e)*poch (1/2) e/poch y (e+1))=
        (((2*d).choose (2*k):ℚ)*poch (1/2) k*poch (1/2) e)*
          ((1/2+e)/(poch x k*poch y (e+1))) by ring]
      rw [half_binomial d k K]
      rw [show d-k=e by rfl]
      have I:(1/2+(e:ℚ))/(poch x k*poch y (e+1))=
          (1/(poch x k*poch y e))-(v/y)*(1/(poch x k*poch (y+1) e)):=by
        calc
          _=(y+e)/(poch x k*poch y (e+1))-
            v/(poch x k*poch y (e+1)):=by unfold y;ring
          _=_:=by
            congr 1
            · rw [Q];field_simp [X,Y,T]
            · rw [P];ring
      rw [I];ring
    rw [E,Finset.sum_sub_distrib,←mul_sum,
      reciprocal hx hy,reciprocal hx (by positivity)]
    unfold rec x y
    rw [show v+1/2+1=v+3/2 by ring]
    ring
  · intro k hk
    simp [central,show (2*k+1)%2≠0 by omega]

#print axioms even_zero
#print axioms even_two
end
end AdS4CFT3.MellinOddKKWeightedBetaEvenShift
