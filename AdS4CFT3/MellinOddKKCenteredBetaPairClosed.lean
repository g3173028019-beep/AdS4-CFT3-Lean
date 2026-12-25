import AdS4CFT3.MellinOddKKCenteredBetaPair
import AdS4CFT3.MellinOddKKBalancedBetaSaalschuetz
/-!
# Closed even moment of the physical two-beta difference

The factorial identity converts the binomial coefficients of
the centered even expansion to a D-length binomial convolution.
The reciprocal rising factors reflect to two complementary
Pochhammer factors, whose exact finite Vandermonde sum is
already established. The resulting short positive product
is the actual inner sum of the lowest marked shell.
-/
namespace AdS4CFT3.MellinOddKKCenteredBetaPairClosed
open Finset
open MellinOddKKCompositionQuadrature (poch)
open MellinOddKKPrimaryAngularNormalization (positive reflected)
open MellinOddKKPrimaryFourLegFactor (append)
open MellinOddKKCenteredBetaMoments (half_factorial)
open MellinOddKKCenteredBetaPair (difference)
open MellinOddKKTopRootProfileConvolution (convolution)
noncomputable section

theorem half_binomial (D k:ℕ) (K:k≤D):
    ((2*D).choose (2*k):ℚ)*poch (1/2) k*poch (1/2) (D-k)=
      (D.choose k:ℚ)*poch (1/2) D:=by
  have H:2*k≤2*D:=by omega
  have Q:((2*D).choose (2*k):ℚ)=
      ((2*D).factorial:ℚ)/(((2*k).factorial:ℚ)*((2*(D-k)).factorial:ℚ)):=by
    apply (eq_div_iff (by positivity)).2
    have T:=Nat.choose_mul_factorial_mul_factorial H
    rw [show 2*D-2*k=2*(D-k) by omega] at T
    rw [←mul_assoc]
    exact_mod_cast (show (2*D).choose (2*k)*(2*k).factorial*(2*(D-k)).factorial=(2*D).factorial from T)
  have R:(D.choose k:ℚ)=D.factorial/((k.factorial:ℚ)*(D-k).factorial):=by
    apply (eq_div_iff (by positivity)).2
    rw [←mul_assoc]
    exact_mod_cast (Nat.choose_mul_factorial_mul_factorial K)
  have F (m:ℕ):poch (1/2) m=((2*m).factorial:ℚ)/(4^m*(m.factorial:ℚ)):=by
    have T:=half_factorial m
    apply (eq_div_iff (by positivity)).2
    field_simp (disch:=positivity) at T
    linear_combination -T
  rw [Q,R,F,F,F,show (4:ℚ)^D=4^k*4^(D-k) by rw [←pow_add,Nat.add_sub_of_le K]]
  field_simp (disch:=positivity) <;> ring

theorem reciprocal {x y:ℚ} (hx:0<x) (hy:0<y) (D:ℕ):
    (∑k∈range (D+1),(D.choose k:ℚ)/(poch x k*poch y (D-k)))=
      poch (x+y+D-1) D/(poch x D*poch y D):=by
  let C:=poch x D*poch y D
  have C0:C≠0:=mul_ne_zero (positive hx _).ne' (positive hy _).ne'
  apply (mul_right_inj' C0).mp
  rw [mul_sum]
  have E:(∑k∈range (D+1),C*((D.choose k:ℚ)/(poch x k*poch y (D-k))))=
      ∑k∈range (D+1),(D.choose k:ℚ)*poch (x+k) (D-k)*poch (y+((D-k:ℕ):ℚ)) k:=by
    apply sum_congr rfl;intro k hk
    have K:k≤D:=by have:=mem_range.mp hk;omega
    have P:poch x D=poch x k*poch (x+k) (D-k):=by rw [←append,Nat.add_sub_of_le K]
    have Q:poch y D=poch y (D-k)*poch (y+((D-k:ℕ):ℚ)) k:=by rw [←append,Nat.sub_add_cancel K]
    unfold C
    rw [P,Q]
    field_simp [(positive hx k).ne',(positive hy (D-k)).ne'] <;> ring
  rw [E]
  have H:(∑k∈range (D+1),(D.choose k:ℚ)*poch (x+k) (D-k)*poch (y+((D-k:ℕ):ℚ)) k)=
      (-1:ℚ)^D*∑k∈range (D+1),(D.choose k:ℚ)*poch (1-y-D) k*poch (1-x-D) (D-k):=by
    rw [mul_sum]
    apply sum_congr rfl;intro k hk
    have K:k≤D:=by have:=mem_range.mp hk;omega
    have U:poch (1-x-D) (D-k)=(-1:ℚ)^(D-k)*poch (x+k) (D-k):=by
      rw [show 1-x-D=1-(x+k)-((D-k:ℕ):ℚ) by rw [Nat.cast_sub K];ring,reflected]
    have V:poch (1-y-D) k=(-1:ℚ)^k*poch (y+((D-k:ℕ):ℚ)) k:=by
      rw [show 1-y-D=1-(y+((D-k:ℕ):ℚ))-k by rw [Nat.cast_sub K];ring,reflected]
    rw [U,V]
    have S:(-1:ℚ)^D*((-1)^(D-k)*(-1)^k)=1:=by
      rw [←pow_add,Nat.sub_add_cancel K,←mul_pow];norm_num
    calc
      _=((-1:ℚ)^D*((-1)^(D-k)*(-1)^k))*((D.choose k:ℚ)*poch (x+k) (D-k)*poch (y+((D-k:ℕ):ℚ)) k):=by rw [S,one_mul]
      _=_:=by ring
  rw [H,convolution,show 1-y-D+(1-x-D)=1-(x+y+D-1)-D by ring,reflected]
  have S:(-1:ℚ)^D*(-1)^D=1:=by rw [←mul_pow];norm_num
  rw [←mul_assoc,S,one_mul]
  change _=C*(poch (x+y+D-1) D/C)
  field_simp [C0]

theorem actual {u v:ℚ} (hu:0<u) (hv:0<v) (D:ℕ):
    difference u v (2*D)=poch (1/2) D*poch (u+v+D) D/
      (4^D*poch (u+1/2) D*poch (v+1/2) D):=by
  rw [MellinOddKKCenteredBetaPair.even_reduced hu hv]
  have E:(∑k∈range (D+1),((2*D).choose (2*k):ℚ)*(poch (1/2) k/poch (u+1/2) k)*
      (poch (1/2) (D-k)/poch (v+1/2) (D-k)))=
      poch (1/2) D*(∑k∈range (D+1),(D.choose k:ℚ)/(poch (u+1/2) k*poch (v+1/2) (D-k))):=by
    rw [mul_sum]
    apply sum_congr rfl;intro k hk
    have K:k≤D:=by have:=mem_range.mp hk;omega
    rw [show ((2*D).choose (2*k):ℚ)*(poch (1/2) k/poch (u+1/2) k)*(poch (1/2) (D-k)/poch (v+1/2) (D-k))=
        (((2*D).choose (2*k):ℚ)*poch (1/2) k*poch (1/2) (D-k))/
          (poch (u+1/2) k*poch (v+1/2) (D-k)) by ring,half_binomial D k K]
    ring
  rw [E,reciprocal (by positivity) (by positivity),show u+1/2+(v+1/2)+D-1=u+v+D by ring]
  rw [show (1/4:ℚ)=(4:ℚ)⁻¹ by norm_num]
  simp only [div_eq_mul_inv,mul_inv_rev,inv_pow]
  ring

#print axioms actual
end
end AdS4CFT3.MellinOddKKCenteredBetaPairClosed
