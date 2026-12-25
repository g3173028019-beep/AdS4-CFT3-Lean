import AdS4CFT3.MellinOddKKGeneralRadialEnvelopeFactor
/-!
# Exact original regular radial-envelope ratio under a shell shift

The lower radial successor has the same s=J−2d, A+d, and
2A+J−1/2. The original regular normalization therefore cancels by
finite endpoint ladders. No clipped normalization is inferred
from this regular identity; the clipped branch is separate.
-/
namespace AdS4CFT3.MellinOddKKRadialSuccessorWeightRatio
open MellinOddKKCompositionQuadrature (poch)
open MellinOddKKPrimaryAngularNormalization (poch_front positive)
open MellinOddKKGeneralRadialEnvelopeFactor (closed)
noncomputable section

theorem regular_ladder (A X T:ℚ) (e:ℕ) (HX:0<X) (HT:0<T):
    4^(e+1)*poch A (e+1)^2*poch (X+1/2) (e+1)/
        (((e+1).factorial:ℚ)*poch T (e+1)*poch X (e+1))=
      (4*A^2*(X+(e:ℚ)+1/2)/(((e:ℚ)+1)*(T+e)*(X+e)))*
        (4^e*poch (A+1) e^2*poch (X+1/2) e/
          ((e.factorial:ℚ)*poch T e*poch X e)):=by
  have F:((e.factorial:ℚ))≠0:=by exact_mod_cast Nat.factorial_ne_zero e
  have P:poch T e≠0:=(positive HT _).ne'
  have Q:poch X e≠0:=(positive HX _).ne'
  have TP:0<T+(e:ℚ):=by positivity
  have XP:0<X+(e:ℚ):=by positivity
  have EP:0<(e:ℚ)+1:=by positivity
  rw [pow_succ,poch_front A e,
    show poch (X+1/2) (e+1)=(X+1/2+e)*poch (X+1/2) e by rfl,
    show poch T (e+1)=(T+e)*poch T e by rfl,
    show poch X (e+1)=(X+e)*poch X e by rfl]
  simp only [Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ]
  field_simp [F,P,Q,TP.ne',XP.ne',EP.ne'] <;> ring

theorem regular_envelope_shift {A:ℚ} (HA:1/2<A) (J e:ℕ) (HJ:2*(e+1)≤J):
    closed A J (e+1)=
      (4*A^2*(A+J-1/2)/(((e:ℚ)+1)*(2*A+J+e-1/2)*(A+J-1)))*
        closed (A+1) (J-2) e:=by
  let s:=J-2*(e+1)
  let X:ℚ:=A+(e:ℚ)+1+s
  let T:ℚ:=2*A+J-1/2
  have AP:0<A:=by linarith
  have HX:0<X:=by unfold X;positivity
  have HT:0<T:=by unfold T;linarith [Nat.cast_nonneg (α:=ℚ) J]
  have Xend:X+(e:ℚ)=A+J-1:=by
    unfold X s
    rw [Nat.cast_sub HJ]
    push_cast
    ring
  have Tend:T+(e:ℚ)=2*A+J+e-1/2:=by unfold T;ring
  have E:=regular_ladder A X T e HX HT
  rw [show X+(e:ℚ)+1/2=A+J-1/2 by linarith,Xend,Tend] at E
  unfold closed
  dsimp only
  rw [show J-2*(e+1)=s by rfl,show J-2-2*e=s by unfold s;omega,
    Nat.cast_sub (by omega:2≤J)]
  simp only [Nat.cast_succ,Nat.cast_zero,zero_add,show (1:ℚ)+1=2 by norm_num]
  rw [show A+((e:ℚ)+1)+(s:ℚ)=X by unfold X;ring,
    show A+1+(e:ℚ)+(s:ℚ)=X by unfold X;ring,
    show 2*A+(J:ℚ)-1/2=T by rfl,
    show 2*(A+1)+((J:ℚ)-2)-1/2=T by unfold T;ring]
  exact E

-- Direct kernel compile; already checked prior physical definitions.
end
end AdS4CFT3.MellinOddKKRadialSuccessorWeightRatio
