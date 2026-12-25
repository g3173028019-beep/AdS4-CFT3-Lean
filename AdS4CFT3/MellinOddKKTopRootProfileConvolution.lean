import AdS4CFT3.MellinOddKKTopRootSignedRatio
import AdS4CFT3.MellinOddKKTopRootBernstein
import AdS4CFT3.MellinOddKKDescendantColumnProfile
/-!
# The highest root becomes a two-Pochhammer convolution

The original finite marked profile at α=1−A−d−J shifts the
two complementary signed rising factors by exactly d. Its
Bernstein moment can be collapsed by Vandermonde after applying
the two exact profile reflections. This is all spins and depths.
-/
namespace AdS4CFT3.MellinOddKKTopRootProfileConvolution
open Finset
open MellinOddKKCompositionQuadrature (poch)
open MellinOddKKScalarTopRoot (scalar)
open MellinOddKKTopRootSignedRatio (alpha)
open MellinOddKKDescendantColumnProfile (profile)
open MellinOddKKDescendantColumnMarker (delta)
open MellinOddKKBandLimitedDescendant (coeff)
open MellinOddKKPrimaryFourLegFactor (append)
open MellinOddKKPrimaryAngularNormalization (positive reflected)
noncomputable section

theorem pascal (n:ℕ) (f:ℕ→ℚ):
    (∑a∈range (n+2),((n+1).choose a:ℚ)*f a)=
      (∑a∈range (n+1),(n.choose a:ℚ)*f a)+(∑a∈range (n+1),(n.choose a:ℚ)*f (a+1)):=by
  have run:(∑a∈range (n+1),(n.choose (a+1):ℚ)*f (a+1))+f 0=
      ∑a∈range (n+1),(n.choose a:ℚ)*f a:=by
    calc _=∑a∈range (n+2),(n.choose a:ℚ)*f a:=by
           rw [sum_range_succ' (fun a=>(n.choose a:ℚ)*f a)];simp
         _=_:=by rw [sum_range_succ];simp
  rw [sum_range_succ' (fun a=>((n+1).choose a:ℚ)*f a)]
  simp only [Nat.choose_succ_succ,Nat.cast_add,add_mul,sum_add_distrib,Nat.choose_zero_right,Nat.cast_one,one_mul]
  linear_combination run

theorem convolution (u v:ℚ) (J:ℕ):
    (∑k∈range (J+1),(J.choose k:ℚ)*poch u k*poch v (J-k))=poch (u+v) J:=by
  induction J with
  | zero=>simp [poch]
  | succ J ih=>
    change (∑k∈range (J+2),((J+1).choose k:ℚ)*poch u k*poch v (J+1-k))=
      (u+v+J)*poch (u+v) J
    simp_rw [mul_assoc]
    rw [pascal J (fun k=>poch u k*poch v (J+1-k)),←sum_add_distrib,←ih,mul_sum]
    apply sum_congr rfl;intro k hk
    have K:k≤J:=by have:=mem_range.mp hk;omega
    rw [show J+1-k=(J-k)+1 by omega,show J+1-(k+1)=J-k by omega,poch,poch,Nat.cast_sub K]
    ring

theorem profile_shift {A:ℚ} (hA:1/2<A) (J d k:ℕ) (hk:k≤J):
    profile A J d k*poch (alpha A J d) k*poch (alpha A J d) (J-k)=
      poch (alpha A J d) (k+d)*poch (alpha A J d) (J-k+d)/(poch A d)^2:=by
  unfold profile
  have Z:poch A d≠0:=(positive (by linarith) _).ne'
  let a:=alpha A J d
  have K:((J-k:ℕ):ℚ)=J-k:=Nat.cast_sub hk
  have R:poch (a+k) d=(-1:ℚ)^d*poch (A+J-k) d:=by
    rw [show a+k=1-(A+J-k)-d by unfold a alpha;ring,reflected]
  have S:poch (a+(J-k:ℕ)) d=(-1:ℚ)^d*poch (A+k) d:=by
    rw [K,show a+((J:ℚ)-k)=1-(A+k)-d by unfold a alpha;ring,reflected]
  change poch (A+k) d*poch (A+J-k) d/(poch A d)^2*poch a k*poch a (J-k)=_
  rw [append a k d,append a (J-k) d,R,S]
  have E:(-1:ℚ)^d*(-1)^d=1:=by rw [←mul_pow];norm_num
  calc
    _=(poch a k*poch a (J-k)*poch (A+J-k) d*poch (A+k) d)/(poch A d)^2:=by ring
    _=_:=by
      rw [show poch a k*((-1:ℚ)^d*poch (A+J-k) d)*(poch a (J-k)*((-1:ℚ)^d*poch (A+k) d))=
         ((-1:ℚ)^d*(-1)^d)*(poch a k*poch a (J-k)*poch (A+J-k) d*poch (A+k) d) by ring,E,one_mul]

theorem signedProfile {A:ℚ} (hA:1<A) (J d:ℕ):
    scalar A J d=(-1:ℚ)^J*((poch (alpha A J d) d)^2*poch (2*alpha A J d+2*d) J/
       ((poch A d)^2*poch (2*alpha A J d) J)):=by
  let a:=alpha A J d
  let m:=min J (2*d)
  have H:a+a+J<0:=by unfold a alpha;linarith [Nat.cast_nonneg (α:=ℚ) d,Nat.cast_nonneg (α:=ℚ) J]
  rw [MellinOddKKTopRootSignedRatio.exact (by linarith) J d]
  congr 1
  have S:(∑j∈range (m+1),coeff J d j A*poch a j/poch (2*a) j)=
      ∑j∈range (J+1),coeff J d j A*poch a j/poch (2*a) j:=by
    conv_rhs => rw [show J+1=m+1+(J-m) by unfold m;omega,sum_range_add]
    have Z:(∑j∈range (J-m),coeff J d (m+1+j) A*poch a (m+1+j)/poch (2*a) (m+1+j))=0:=by
      apply sum_eq_zero;intro j hj
      have K:=mem_range.mp hj
      have L:2*d<m+1+j:=by unfold m at *;omega
      unfold coeff
      rw [MellinOddKKDescendantColumnProfile.vanishes A J d _ L,mul_zero,zero_mul,zero_div]
    rw [Z,add_zero]
  change (∑j∈range (m+1),coeff J d j A*poch a j/poch (2*a) j)=_
  rw [S,show 2*a=a+a by ring]
  unfold coeff
  rw [MellinOddKKTopRootBernstein.signed (profile A J d) J H]
  rw [show a+a=2*a by ring]
  let D:=(poch A d)^2*poch (2*a) J
  have F: (∑k∈range (J+1),(J.choose k:ℚ)*profile A J d k*poch a k*poch a (J-k)/poch (2*a) J)=
      ∑k∈range (J+1),(J.choose k:ℚ)*poch a (k+d)*poch a (J-k+d)/D:=by
    apply sum_congr rfl;intro k hk
    have K:k≤J:=by have:=mem_range.mp hk;omega
    rw [show (J.choose k:ℚ)*profile A J d k*poch a k*poch a (J-k)=
      (J.choose k:ℚ)*(profile A J d k*poch a k*poch a (J-k)) by ring,
      profile_shift (by linarith) J d k K]
    unfold D
    simp only [div_eq_mul_inv,mul_inv_rev];ring
  rw [F]
  calc
    _=(poch a d)^2*(∑k∈range (J+1),(J.choose k:ℚ)*poch (a+d) k*poch (a+d) (J-k))/D:=by
      rw [mul_sum,Finset.sum_div]
      apply sum_congr rfl;intro k hk
      rw [Nat.add_comm k d,Nat.add_comm (J-k) d,append,append];ring
    _=_:=by rw [convolution,show a+d+(a+d)=2*a+2*d by ring]

#print axioms signedProfile
end
end AdS4CFT3.MellinOddKKTopRootProfileConvolution
