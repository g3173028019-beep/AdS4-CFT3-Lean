import AdS4CFT3.MellinOddKKWeightedBetaEvenShift
/-!
# Linear centered insertion into an odd difference moment

The sole surviving parity sector has an even first centered
power and the second centered power increased from odd to
even. The factorial/binomial weight cancels exactly against
that increase, leaving one reciprocal Vandermonde sum with
shifted second parameter. This gives the original sign and
full rational normalization, at every odd finite degree.
-/
namespace AdS4CFT3.MellinOddKKWeightedBetaOddShift
open Finset
open MellinOddKKCompositionQuadrature (poch)
open MellinOddKKPrimaryAngularNormalization (positive)
open MellinOddKKPrimaryFourLegFactor (append)
open MellinOddKKWeightedCenteredDifference (central centeredWeighted)
open MellinOddKKCenteredBetaPairClosed (half_binomial reciprocal)
noncomputable section

theorem odd_binomial (d k:ℕ) (K:k≤d):
    ((2*d+1).choose (2*k):ℚ)*poch (1/2) k*poch (1/2) (d-k+1)=
      ((2*d+1:ℕ):ℚ)/2*(d.choose k:ℚ)*poch (1/2) d:=by
  have N:=Nat.choose_mul_succ_eq (2*d) (2*k)
  rw [show 2*d+1-2*k=2*(d-k)+1 by omega] at N
  have T:((2*d).choose (2*k):ℚ)*(2*d+1)=
      ((2*d+1).choose (2*k):ℚ)*(2*((d-k:ℕ):ℚ)+1):=by exact_mod_cast N
  rw [show poch (1/2) (d-k+1)=(1/2+((d-k:ℕ):ℚ))*poch (1/2) (d-k) by rfl]
  have E:((2*d+1).choose (2*k):ℚ)*(1/2+((d-k:ℕ):ℚ))=
      ((2*d).choose (2*k):ℚ)*(2*d+1)/2:=by linear_combination -T/2
  calc
    _=(((2*d+1).choose (2*k):ℚ)*(1/2+((d-k:ℕ):ℚ)))*
          (poch (1/2) k*poch (1/2) (d-k)):=by ring
    _=_:=by
      rw [E]
      push_cast
      have B:=half_binomial d k K
      linear_combination ((2*(d:ℚ)+1)/2)*B

theorem odd_one {u v:ℚ} (hu:0<u) (hv:0<v) (d:ℕ):
    centeredWeighted u v (2*d+1) 1=
      -(1/2:ℚ)^(2*d+1)*(((2*d+1:ℕ):ℚ)/2)*poch (1/2) d/
        (v+1/2)*MellinOddKKWeightedBetaEvenShift.rec (u+1/2) (v+3/2) d:=by
  let x:=u+1/2;let y:=v+1/2
  have hx:0<x:=by unfold x;positivity
  have hy:0<y:=by unfold y;positivity
  unfold centeredWeighted
  rw [show 2*d+1+1=(2*d+1)+1 by rfl,sum_range_succ]
  have O:central u (2*d+1)=0:=by simp [central,show (2*d+1)%2≠0 by omega]
  rw [O];simp only [mul_zero,zero_mul,add_zero]
  rw [MellinOddKKPhysicalEvenCollinearExpansion.even_sum]
  · have E:(∑k∈range (d+1),(-1:ℚ)^(2*d+1-2*k)*((2*d+1).choose (2*k):ℚ)*
          central u (2*k)*central v (2*d+1-2*k+1))=
      (-(((2*d+1:ℕ):ℚ)/2)*poch (1/2) d/y)*
        ∑k∈range (d+1),(d.choose k:ℚ)/(poch x k*poch (y+1) (d-k)):=by
      rw [mul_sum]
      apply sum_congr rfl;intro k hk
      have K:k≤d:=by have:=mem_range.mp hk;omega
      let e:=d-k
      rw [show 2*d+1-2*k=2*e+1 by unfold e;omega,pow_succ,pow_mul]
      norm_num only [neg_sq,one_pow,one_mul]
      rw [show 2*e+1+1=2*(e+1) by omega]
      unfold central
      rw [if_pos (by omega:2*k%2=0),if_pos (by omega:2*(e+1)%2=0),
        show 2*k/2=k by omega,show 2*(e+1)/2=e+1 by omega]
      change (-1:ℚ)*((2*d+1).choose (2*k):ℚ)*(poch (1/2) k/poch x k)*
        (poch (1/2) (e+1)/poch y (e+1))=_
      rw [show poch y (e+1)=y*poch (y+1) e by
        rw [show e+1=1+e by omega,append,poch,poch];norm_num]
      rw [show (-1:ℚ)*((2*d+1).choose (2*k):ℚ)*(poch (1/2) k/poch x k)*
          (poch (1/2) (e+1)/(y*poch (y+1) e))=
        -(((2*d+1).choose (2*k):ℚ)*poch (1/2) k*poch (1/2) (e+1))/
           (poch x k*y*poch (y+1) e) by ring]
      rw [odd_binomial d k K]
      unfold e;ring
    rw [E,reciprocal hx (by positivity)]
    unfold MellinOddKKWeightedBetaEvenShift.rec x y
    rw [show v+1/2+1=v+3/2 by ring]
    ring
  · intro k hk
    simp [central,show (2*k+1)%2≠0 by omega]

#print axioms odd_binomial
#print axioms odd_one
end
end AdS4CFT3.MellinOddKKWeightedBetaOddShift
