import AdS4CFT3.MellinOddKKClippedRadialNormalizer
/-!
# Exact original clipped raw-envelope ratio under the shell shift

Derive the same short scalar ratio from the original rawZero
normalization independently of the regular balanced expression.
This retains the true clipped support rather than extending the
regular closed form beyond its physical range.
-/
namespace AdS4CFT3.MellinOddKKRadialSuccessorWeightRatio
open MellinOddKKCompositionQuadrature (poch)
open MellinOddKKPrimaryAngularNormalization (poch_front positive)
open MellinOddKKClippedRadialNormalizer (rawZero)
noncomputable section

theorem two_front (x:ℚ) (n:ℕ):
    poch x (n+2)=x*(x+1)*poch (x+2) n:=by
  rw [show n+2=n+1+1 by omega,poch_front,poch_front,
    show x+1+1=x+2 by ring]
  ring

theorem two_back (x:ℚ) (n:ℕ):
    poch x (n+2)=(x+n)*(x+n+1)*poch x n:=by
  rw [show n+2=n+1+1 by omega,poch,poch]
  push_cast
  ring

theorem double_spin_shift (A:ℚ) (J:ℕ) (HJ:2≤J):
    poch (2*A) (2*J)=
      (2*A)*(2*A+1)*(2*A+2*(J:ℚ)-2)*(2*A+2*(J:ℚ)-1)*
        poch (2*(A+1)) (2*(J-2)):=by
  let n:=2*(J-2)
  have N:(n:ℚ)=2*(J:ℚ)-4:=by
    unfold n
    rw [Nat.cast_mul,Nat.cast_sub HJ]
    norm_num <;> ring
  have H:2*J=n+2+2:=by unfold n;omega
  rw [H,two_front,two_back,show 2*A+2=2*(A+1) by ring,N]
  ring

theorem single_spin_shift (A:ℚ) (J:ℕ) (HJ:2≤J):
    poch A J=A*(A+J-1)*poch (A+1) (J-2):=by
  calc
    _=poch A (J-2+1+1):=by rw [show J-2+1+1=J by omega]
    _=A*poch (A+1) (J-2+1):=poch_front A (J-2+1)
    _=_:=by rw [poch,Nat.cast_sub HJ];norm_num <;> ring

theorem clipped_raw_envelope_shift {A:ℚ} (HA:1/2<A) (J e:ℕ) (HJ:2≤J):
    rawZero A J (e+1)=
      (4*A^2*(A+J-1/2)/(((e:ℚ)+1)*(2*A+J+e-1/2)*(A+J-1)))*
        rawZero (A+1) (J-2) e:=by
  have AP:0<A:=by linarith
  have JQ:(2:ℚ)≤J:=by exact_mod_cast HJ
  have A2:0<2*A:=by positivity
  have A2p:0<2*A+1:=by positivity
  have AX:0<A+(J:ℚ)-1:=by linarith
  have T:0<2*A+(J:ℚ)-1/2:=by linarith
  have Te:0<2*A+(J:ℚ)+(e:ℚ)-1/2:=by
    linarith [Nat.cast_nonneg (α:=ℚ) e]
  have EP:0<(e:ℚ)+1:=by positivity
  have F:((e.factorial:ℚ))≠0:=by exact_mod_cast Nat.factorial_ne_zero e
  have P:poch (2*(A+1)) (2*e)≠0:=(positive (by positivity) _).ne'
  have Q:poch (A+1) (J-2)≠0:=(positive (by positivity) _).ne'
  have B:poch (2*A+(J:ℚ)-1/2) e≠0:=(positive T _).ne'
  have D:poch (2*A) (2*(e+1))=(2*A)*(2*A+1)*poch (2*(A+1)) (2*e):=by
    rw [show 2*(e+1)=2*e+2 by omega,two_front,show 2*A+2=2*(A+1) by ring]
  unfold rawZero
  rw [double_spin_shift A J HJ,D,single_spin_shift A J HJ,poch_front A e,
    show poch (2*A+(J:ℚ)-1/2) (e+1)=
      (2*A+J+e-1/2)*poch (2*A+J-1/2) e by rw [poch];ring,
    Nat.factorial_succ]
  simp only [Nat.cast_mul,Nat.cast_sub HJ,Nat.cast_succ,Nat.cast_zero,zero_add,
    show (1:ℚ)+1=2 by norm_num]
  rw [show 2*(A+1)+((J:ℚ)-2)-1/2=2*A+J-1/2 by ring]
  field_simp [AP.ne',A2.ne',A2p.ne',AX.ne',T.ne',Te.ne',EP.ne',F,P,Q,B] <;> ring

-- Direct kernel compile; no separate transitive axiom diagnostic.
end
end AdS4CFT3.MellinOddKKRadialSuccessorWeightRatio
