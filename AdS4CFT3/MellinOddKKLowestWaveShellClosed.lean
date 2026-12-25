import AdS4CFT3.MellinOddKKLowestWaveTopMark
import AdS4CFT3.MellinOddKKCenteredBetaPairClosed
import AdS4CFT3.MellinOddKKPrunedShellNormalizedReadout
/-!
# Closed normalized lowest wave of each non-clipped physical shell

At its lowest spin s=M−2D, the original finite inverse evaluates
only the displacement-zero observation. The falling Newton
factor forces the highest outer mark j=2D, and the original
inner marked sum becomes the proved difference of two symmetric
finite beta moments. This gives a short exact shell readout
before multiplication by the actual radial coefficient.
-/
namespace AdS4CFT3.MellinOddKKLowestWaveShellClosed
open Finset
open MellinOddKKCompositionQuadrature (poch)
open MellinOddKKPrimaryAngularNormalization (positive)
open MellinOddKKPrimaryFourLegFactor (append)
open MellinOddKKPrunedShellNormalizedReadout (readout observed)
open MellinOddKKFiniteEnvelopeInverse (inverse)
open MellinOddKKFactoredLiveMark (angular live)
open MellinOddKKBandLimitedDescendant (coeff)
open MellinOddKKDirichletNodeFunctional (B)
open MellinOddKKCenteredBetaPair (difference)
noncomputable section

theorem lowest_inverse (z:ℚ) (M D:ℕ):
    readout z M D (M-2*D)=observed z M D 0:=by
  unfold readout inverse
  dsimp only
  rw [ite_eq_right (by omega),Nat.sub_self,ite_eq_left (by decide)]

theorem zero_observation {z:ℚ} (hz:1/2<z) (m D:ℕ) (h:D≤m):
    let M:=2*m;let A:=z+D;let s:=M-2*D;let a:=A+s
    observed z M D 0=coeff M D (2*D) z*difference (z-1/2) a (2*D):=by
  let M:=2*m;let A:=z+D;let s:=M-2*D;let a:=A+s
  have H:2*D≤M:=by unfold M;omega
  have S:M-s=2*D:=by unfold s;omega
  have E:(-1:ℚ)^(M-2*D)=1:=by
    rw [show M-2*D=2*(m-D) by unfold M;omega,pow_mul];norm_num
  have a0:0<a:=by unfold a A;positivity
  change observed z M D 0=_
  unfold observed angular
  dsimp only
  rw [min_eq_right H]
  simp only [Nat.sub_zero,Nat.zero_min,Nat.zero_add,range_one,sum_singleton,Nat.add_zero,Nat.cast_zero,add_zero]
  change live A (z-1/2) z s M M D (2*D) 0/poch (2*a) (M-s)=_
  unfold live
  rw [E,show M-2*D-s=0 by unfold s;omega,Nat.descFactorial_zero,Nat.cast_one,S]
  simp only [one_mul,mul_one,Nat.cast_zero,add_zero,mul_div_assoc,Finset.sum_div]
  unfold difference
  congr 1
  apply sum_congr rfl;intro k hk
  have K:k≤2*D:=by have:=mem_range.mp hk;omega
  have M0:k≤M:=K.trans H
  have Sg:(-1:ℚ)^(2*D-k)=(-1:ℚ)^k:=by
    have T:=MellinOddKKBarnesCrossedMoment.signed (2*D) k K
    rw [pow_mul] at T
    norm_num at T
    exact T.symm
  have C:poch (2*a) (2*D)=poch (2*a) (2*D-k)*poch (2*a+((2*D-k:ℕ):ℚ)) k:=by
    rw [←append,Nat.sub_add_cancel K]
  rw [Sg,show M-(M-k)=k by omega]
  have B0:2*A+((M:ℚ)-k)+s=2*a+((2*D-k:ℕ):ℚ):=by
    rw [Nat.cast_sub K]
    have T:(s:ℚ)=M-2*D:=by unfold s;rw [Nat.cast_sub H];push_cast;ring
    unfold a
    rw [T]
    push_cast
    ring
  rw [B0,C]
  unfold B
  simp only [Nat.add_zero,poch,mul_one]
  rw [show a+a=2*a by ring]
  have P:poch (2*a) (2*D-k)≠0:=(positive (by positivity) _).ne'
  have Q:poch (2*a+((2*D-k:ℕ):ℚ)) k≠0:=(positive (by positivity) _).ne'
  field_simp [P,Q] <;> ring

def closed (z:ℚ) (M D:ℕ):ℚ:=
  let s:=M-2*D;let a:=z+D+s
  (-1:ℚ)^D*(M.descFactorial (2*D):ℚ)*poch (1/2) D*poch (2*z+M-1/2) D/
    (4^D*(poch z D)^3*poch (a+1/2) D)

theorem actual {z:ℚ} (hz:1/2<z) (m D:ℕ) (h:D≤m):
    readout z (2*m) D (2*m-2*D)=closed z (2*m) D:=by
  rw [lowest_inverse,zero_observation hz m D h,MellinOddKKLowestWaveTopMark.exact (by linarith)]
  let M:=2*m;let s:=M-2*D;let a:=z+D+s
  have za:0<z:=by linarith
  have a0:0<a:=by unfold a;positivity
  rw [MellinOddKKCenteredBetaPairClosed.actual (by linarith:0<z-1/2) a0]
  unfold closed
  change ((-1:ℚ)^D*(M.descFactorial (2*D):ℚ)/(poch z D)^2)*
    (poch (1/2) D*poch (z-1/2+a+D) D/
      (4^D*poch (z-1/2+1/2) D*poch (a+1/2) D))=_
  have S:(s:ℚ)=M-2*D:=by unfold s M;rw [Nat.cast_sub (by omega:2*D≤2*m)];push_cast;ring
  rw [show z-1/2+1/2=z by ring,show z-1/2+a+D=2*z+M-1/2 by unfold a;rw [S];ring]
  simp only [div_eq_mul_inv,mul_inv_rev];ring

#print axioms actual
end
end AdS4CFT3.MellinOddKKLowestWaveShellClosed
