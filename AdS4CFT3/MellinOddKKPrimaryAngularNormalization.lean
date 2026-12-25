import AdS4CFT3.MellinOddKKLeadingMackOrigin
import AdS4CFT3.MellinOddKKIntegerReplay
/-!
# Closed all-spin continuous-Hahn normalization of the original leading Mack pole

For V=2A>1, the actual charge-V Mellin polynomial at its Newton
origin is (−2)^J(A)_J²/(2A+J−1)_J. Neither this normalization nor its
relative sign is borrowed from the collinear Hahn wave. They follow
from the original four angular legs. One point does not prove the
whole polynomial, and this theorem does not replace the other
Mack nodes in a higher-radial-row source.
-/
namespace AdS4CFT3.MellinOddKKPrimaryAngularNormalization
open MellinOddKKCompositionQuadrature (poch)
open MellinOddKKIntegerAngular (ladder ladder_cast denom shell)
open MellinOddKKIntegerReplay (node radial)
open MellinOddKKTriangularReplay (addTerms)
open MellinOddKKChargeReadout (mag₀)
noncomputable section

theorem poch_front (x:ℚ) (n:ℕ):poch x (n+1)=x*poch (x+1) n:=by
  induction n with
  | zero=>simp [poch]
  | succ n ih=>
    calc _=(x+((n+1:ℕ):ℚ))*poch x (n+1):=rfl
         _=_:=by rw [ih,poch];push_cast;ring

theorem reflected (x:ℚ) (n:ℕ):poch (1-x-n) n=(-1:ℚ)^n*poch x n:=by
  induction n with
  | zero=>simp [poch]
  | succ n ih=>
    rw [poch_front,show 1-x-((n+1:ℕ):ℚ)+1=1-x-n by push_cast;ring,ih,pow_succ,poch]
    push_cast;ring

theorem positive {x:ℚ} (h:0<x) (n:ℕ):0<poch x n:=by
  induction n with
  | zero=>norm_num [poch]
  | succ n ih=>rw [poch];exact mul_pos (by positivity) ih

theorem raw (V:ℤ) (J:ℕ):((shell V J 0 0 0:ℤ):ℚ)=
    (2:ℚ)^(3*J)*poch ((V:ℚ)-1) J*poch ((V:ℚ)/2) J^2:=by
  rw [MellinOddKKLeadingMackOrigin.origin,Int.cast_mul,Int.cast_pow,ladder_cast,ladder_cast]
  push_cast
  rw [show (2*(V:ℚ)-2)/2=V-1 by ring,show 3*J=J*3 by omega,pow_mul]
  ring

theorem first_radial (V:ℤ) (J:ℕ):
    radial V J 0 0=2^J*(J.factorial:ℚ)/
      (poch (2-(V:ℚ)-J) J*poch ((V:ℚ)+J-1) J):=by
  unfold radial
  norm_num only [Nat.cast_zero,Nat.zero_mul,Nat.mul_zero,Nat.sub_zero,Nat.add_zero,zero_mul,
    pow_zero,Nat.factorial_zero,Nat.cast_one,one_mul,mul_one,add_zero,sub_zero,poch,
    div_self (show (J.factorial:ℚ)≠0 by exact_mod_cast J.factorial_ne_zero)]
  have A:2*((V:ℚ)/2)=V:=by ring
  rw [A]

theorem original {V:ℤ} (hV:1<V) (J:ℕ):
    node V J 0 0=(-2:ℚ)^J*poch ((V:ℚ)/2) J^2/poch ((V:ℚ)+J-1) J:=by
  have h:1<(V:ℚ):=by exact_mod_cast hV
  have H:poch (2-(V:ℚ)-J) J=(-1:ℚ)^J*poch ((V:ℚ)-1) J:=by
    simpa only [show 1-((V:ℚ)-1)=2-V by ring] using reflected ((V:ℚ)-1) J
  have D:poch ((V:ℚ)-1) J≠0:=(positive (by linarith) _).ne'
  have T:poch ((V:ℚ)+J-1) J≠0:=(positive (by linarith [Nat.cast_nonneg (α:=ℚ) J]) _).ne'
  have F:(J.factorial:ℚ)≠0:=by exact_mod_cast J.factorial_ne_zero
  have E:((-1:ℚ)^J)^2=1:=by rw [←pow_mul,mul_comm J 2,pow_mul];norm_num
  unfold node;rw [Nat.zero_min];simp only [Nat.zero_add,addTerms,zero_add]
  rw [first_radial,raw,H,show (-2:ℚ)=(-1)*2 by norm_num,mul_pow]
  unfold denom;simp only [Nat.mul_zero,Nat.sub_zero]
  have nz:(2:ℚ)^(3*J)≠0:=by positivity
  field_simp [D,T,F,nz,pow_ne_zero J (by norm_num:(-1:ℚ)≠0)]
  ring_nf
  simp [show (-1:ℚ)^(J*2)=1 by rw [mul_comm J 2,pow_mul];norm_num]

/-- Include the complete radial normalization used at the source
before applying any moment functional. This fixes the all-spin
sign of the raw input to the triangular conformal expansion. -/
theorem normalized {V:ℤ} (hV:1<V) (J:ℕ):
    mag₀ ((V:ℚ)/2) J 0*node V J 0 0=
      (-1:ℚ)^J*poch (V:ℚ) (2*J)/poch ((V:ℚ)/2) J^2:=by
  have h:1<(V:ℚ):=by exact_mod_cast hV
  have P:poch ((V:ℚ)/2) J≠0:=(positive (by linarith) J).ne'
  have T:poch ((V:ℚ)+J-1) J≠0:=(positive (by linarith [Nat.cast_nonneg (α:=ℚ) J]) _).ne'
  rw [original hV,show (-2:ℚ)=(-1)*2 by norm_num,mul_pow]
  unfold mag₀
  norm_num only [Nat.cast_zero,Nat.mul_zero,poch,one_pow,Nat.factorial_zero,Nat.cast_one,mul_one]
  rw [show 2*((V:ℚ)/2)=V by ring]
  field_simp [P,T,pow_ne_zero J (by norm_num:(2:ℚ)≠0)] <;> ring

theorem even {V:ℤ} (hV:1<V) (j:ℕ):0<node V (2*j) 0 0:=by
  have h:1<(V:ℚ):=by exact_mod_cast hV
  rw [original hV,pow_mul]
  exact div_pos (mul_pos (pow_pos (by norm_num) _) (pow_pos (positive (by linarith) _) 2))
    (positive (by push_cast;linarith [Nat.cast_nonneg (α:=ℚ) j]) _)

#print axioms original
#print axioms normalized
end
end AdS4CFT3.MellinOddKKPrimaryAngularNormalization
