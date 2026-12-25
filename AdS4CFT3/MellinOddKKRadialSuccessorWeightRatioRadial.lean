import AdS4CFT3.MellinOddKKGeneralRadialShellRatio
/-!
# Exact radial-factor component of the physical shell-successor shift

The original radial Pochhammer factors of the successor shell at
(A,J,d,r+1) and inherited lower shell at (A+1,J−2,d−1,r)
share their shifted numerator ladders. Cancel only positive length
denominator ladders (not a possibly zero numerator or an angular
moment). This is one component of the depth-independent physical
weight ratio; the distinct clipped envelope and scale factors remain.
-/
namespace AdS4CFT3.MellinOddKKRadialSuccessorWeightRatio
open MellinOddKKCompositionQuadrature (poch)
open MellinOddKKPrimaryAngularNormalization (poch_front positive)
open MellinOddKKGeneralRadialShellRatio (radialFactor)
noncomputable section

theorem front_tail (b:ℚ) (r:ℕ):
    b*poch (b+1) (r+1)=poch b r*(b+r)*(b+r+1):=by
  calc
    _=(b+r+1)*(b*poch (b+1) r):=by rw [poch];ring
    _=(b+r+1)*poch b (r+1):=by rw [poch_front]
    _=_:=by rw [poch];ring

theorem radial_shift (A:ℚ) (J d r:ℕ)
    (HJ:2*(r+1)≤J) (HD:1≤d):
    radialFactor A J d (r+1)=
      ((3/2-2*A-J-d)*(d:ℚ)*((J:ℚ)-r-3/2)/
        (((r:ℚ)+1)*((J:ℚ)-3/2)*((J:ℚ)-1/2)))*
      radialFactor (A+1) (J-2) (d-1) r:=by
  let X:ℚ:=3/2-2*A-J-d
  let B:ℚ:=(J:ℚ)-r-3/2
  have Jbound:2*((r:ℚ)+1)≤J:=by exact_mod_cast HJ
  have Bp:0<B:=by unfold B;linarith [Nat.cast_nonneg (α:=ℚ) r]
  have Jp:0<(J:ℚ)-3/2:=by linarith [Nat.cast_nonneg (α:=ℚ) r]
  have Jq:0<(J:ℚ)-1/2:=by linarith
  have Rp:0<(r:ℚ)+1:=by positivity
  have PN:poch B r≠0:=(positive Bp _).ne'
  have FN:((r.factorial:ℚ))≠0:=by exact_mod_cast Nat.factorial_ne_zero r
  have Q:poch (B+1) (r+1)=poch B r*((J:ℚ)-3/2)*((J:ℚ)-1/2)/B:=by
    apply (eq_div_iff Bp.ne').2
    rw [mul_comm (poch (B+1) (r+1)) B,front_tail,
      show B+(r:ℚ)+1=J-1/2 by unfold B;ring,
      show B+(r:ℚ)=J-3/2 by unfold B;ring]
  change radialFactor A J d (r+1)=
    (X*(d:ℚ)*B/(((r:ℚ)+1)*((J:ℚ)-3/2)*((J:ℚ)-1/2)))*
    radialFactor (A+1) (J-2) (d-1) r
  unfold radialFactor
  rw [pow_succ,poch_front (3/2-2*A-J-d) r,poch_front (-(d:ℚ)) r,
    Nat.cast_sub (by omega:2≤J),Nat.cast_sub HD]
  simp only [Nat.cast_succ,Nat.factorial_succ,Nat.cast_mul,Nat.cast_zero,zero_add,
    show (1:ℚ)+1=2 by norm_num]
  rw [show 1/2+(J:ℚ)-((r:ℚ)+1)=B+1 by unfold B;ring,
    show 1/2+((J:ℚ)-2)-(r:ℚ)=B by unfold B;ring,
    show 3/2-2*(A+1)-((J:ℚ)-2)-((d:ℚ)-1)=X+1 by unfold X;ring,
    show -((d:ℚ)-1)=-(d:ℚ)+1 by ring]
  change (-1:ℚ)^r*(-1)*(X*poch (X+1) r)*(-(d:ℚ)*poch (-(d:ℚ)+1) r)/
    (poch (B+1) (r+1)*(((r:ℚ)+1)*(r.factorial:ℚ)))=
    (X*(d:ℚ)*B/(((r:ℚ)+1)*((J:ℚ)-3/2)*((J:ℚ)-1/2)))*
      ((-1:ℚ)^r*poch (X+1) r*poch (-(d:ℚ)+1) r/(poch B r*(r.factorial:ℚ)))
  rw [Q]
  field_simp [Bp.ne',Jp.ne',Jq.ne',Rp.ne',PN,FN] <;> ring

-- A new low-load direct kernel compile; the checked physical inputs
-- retain their earlier axiom receipts. No independent axiom traversal here.
end
end AdS4CFT3.MellinOddKKRadialSuccessorWeightRatio
