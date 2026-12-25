import AdS4CFT3.MellinOddKKFirstRadialShellFactors
/-!
# Cancellation of the full primary-spin ladder at depth one

Multiplying the r=0 original radial normalization by the lowest
even collinear envelope at spin J−2 cancels all spin-length
Pochhammer products. The surviving factor is an absolute rational
function of A and even J. No fitted spin sample enters the
cancellation; every ladder is split at its exact endpoint.
-/
namespace AdS4CFT3.MellinOddKKFirstRadialEnvelopeFactor
open MellinOddKKCompositionQuadrature (poch)
open MellinOddKKPrimaryFourLegFactor (append)
open MellinOddKKPrimaryAngularNormalization (positive reflected)
open MellinOddKKIntegerReplay (radial)
open MellinOddKKIntegerAngular (denom)
open MellinOddKKDescendantFourLegFactor (scale)
open MellinOddKKChargeReadout (mag₀)
open MellinOddKKFirstRadialShellFactors (firstScale firstNorm envelope)
noncomputable section

theorem radial_zero (V:ℤ) (j:ℕ) :
    radial V (2*j) 1 0=(2:ℚ)^(2*j)*((2*j).factorial:ℚ)/
      (poch (2*((V:ℚ)/2)-1) (2*j)*poch (2*((V:ℚ)/2)+2*j-1) (2*j)):=by
  let J:=2*j
  let A:ℚ:=(V:ℚ)/2
  have E:(-1:ℚ)^J=1:=by unfold J;rw [pow_mul];norm_num
  have R:poch (2-2*A-J) J=poch (2*A-1) J:=by
    rw [show 2-2*A-J=1-(2*A-1)-J by ring,reflected,E,one_mul]
  rw [←show ((2*j:ℕ):ℚ)=2*(j:ℚ) by push_cast;ring]
  change radial V J 1 0=(2:ℚ)^J*(J.factorial:ℚ)/(poch (2*A-1) J*poch (2*A+J-1) J)
  unfold radial
  simp only [Nat.cast_zero,zero_add,Nat.mul_zero,Nat.sub_zero,pow_zero,one_mul,mul_one,poch,Nat.factorial_zero,Nat.cast_one]
  rw [R]
  have F:(J.factorial:ℚ)≠0:=by positivity
  rw [div_self F,one_mul,Nat.add_zero]

theorem scale_zero (A:ℚ) (J:ℕ):
    firstScale A J 0=poch (2*A-1) J*poch A J^2/(J.factorial:ℚ):=by
  unfold firstScale scale denom
  norm_num only [Nat.cast_zero,add_zero,Nat.mul_zero,Nat.sub_zero,poch,one_pow,mul_one,div_one,one_mul]
  rw [show A-1/2+(A-1/2)=2*A-1 by ring]
  field_simp <;> ring

theorem combined (V:ℤ) (j:ℕ) (hV:1<V) (j0:1≤j):
    let A:ℚ:=(V:ℚ)/2;let J:=2*j
    firstNorm A V J 0*envelope A J=
      2*A^2*(2*A+2*J-1)/((2*A+J-1/2)*(A+J-1)):=by
  let A:ℚ:=(V:ℚ)/2;let J:=2*j;let L:=J-2
  change firstNorm A V J 0*envelope A J=
      2*A^2*(2*A+2*J-1)/((2*A+J-1/2)*(A+J-1))
  have A0:1/2<A:=by
    unfold A
    have H:(1:ℚ)<(V:ℚ):=by exact_mod_cast hV
    linarith
  have J0:2≤J:=by unfold J;omega
  have Jr:(2:ℚ)≤J:=by exact_mod_cast J0
  have F:poch A J=A*poch (A+1) L*(A+J-1):=by
    have E:J=1+L+1:=by unfold L;omega
    conv_lhs=>rw [E,append,append]
    simp only [Nat.cast_one,poch,Nat.cast_zero,add_zero,mul_one,Nat.cast_add]
    have H:(L:ℚ)+2=J:=by unfold L;rw [Nat.cast_sub J0];ring
    rw [show A+(1+(L:ℚ))=A+J-1 by linarith]
  have G:poch (2*A) (2*J)=(2*A)*(2*A+1)*poch (2*A+2) (2*L)*
      (2*A+2*J-2)*(2*A+2*J-1):=by
    have E:2*J=2+2*L+2:=by unfold L;omega
    conv_lhs=>rw [E,append,append]
    norm_num only [poch,Nat.cast_ofNat,Nat.cast_one,Nat.cast_zero,add_zero,mul_one,Nat.cast_add,Nat.cast_mul]
    have H:(L:ℚ)+2=J:=by unfold L;rw [Nat.cast_sub J0];ring
    rw [show 2*A+(2+2*(L:ℚ))=2*A+2*J-2 by linarith]
    ring
  unfold firstNorm
  rw [radial_zero,scale_zero,←show ((2*j:ℕ):ℚ)=2*(j:ℚ) by push_cast;ring]
  change mag₀ A J 1*((2:ℚ)^J*(J.factorial:ℚ)/
      (poch (2*A-1) J*poch (2*A+J-1) J))*
      (poch (2*A-1) J*poch A J^2/(J.factorial:ℚ))*envelope A J=_
  unfold mag₀ envelope
  norm_num only [poch,Nat.factorial_one,Nat.cast_one,Nat.cast_zero,add_zero,mul_one]
  rw [show J-2=L by rfl]
  rw [F,G]
  have Apos:0<A:=by linarith
  have D:poch (2*A+J-1) J≠0:=(positive (by linarith) _).ne'
  have B:poch (2*A-1) J≠0:=(positive (by linarith) _).ne'
  have C:poch (A+1) L≠0:=(positive (by positivity) _).ne'
  have E:poch (2*A+2) (2*L)≠0:=(positive (by positivity) _).ne'
  have G1:0<A+J-1:=by linarith
  have G2:0<2*A+J-1/2:=by linarith
  field_simp [Apos.ne',D,B,C,E,G1.ne',G2.ne'] <;> ring_nf
  let Z:=poch (2+A*2) (L*2)
  have Z0:Z≠0:=by unfold Z;exact (positive (by positivity) _).ne'
  have D0:-1+A*4+(J:ℚ)*2≠0:=by linarith
  rw [show A*Z*4-Z+Z*J*2=Z*(-1+A*4+J*2) by ring]
  field_simp [Z0,D0] <;> unfold Z <;> ring

#print axioms combined
end
end AdS4CFT3.MellinOddKKFirstRadialEnvelopeFactor
