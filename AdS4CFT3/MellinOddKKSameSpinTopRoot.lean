import AdS4CFT3.MellinOddKKMarkedShellTopRoot
import AdS4CFT3.MellinOddKKClippedRadialNormalizer
import AdS4CFT3.MellinOddKKRadialShellPrunedTransfer
/-!
# Direct same-spin transfer of the actual even descendant at any depth

The exact radial pruning theorem discards every r>0 shell at
L=J. The remaining marked-shell highest coefficient is obtained
at the top-isolating root. Its common absolute normalization
cancels against the lowest collinear weight, leaving only a
bounded rising endpoint ratio and the surviving outer mark sum.
This is an alternate exact evaluation of the original physical
same-spin block for every radial depth, even J and integer p>1.
-/
namespace AdS4CFT3.MellinOddKKSameSpinTopRoot
open Polynomial
open MellinOddKKCompositionQuadrature (poch)
open MellinOddKKPrimaryFourLegFactor (append)
open MellinOddKKChargeReadout (a₀ head₀ mag₀)
open MellinOddKKIntegerReplay (radial)
open MellinOddKKIntegerAngular (denom)
open MellinOddKKDescendantFourLegFactor (scale)
open MellinOddKKGeneralRadialShellRatio (physicalNorm physicalScale)
open MellinOddKKGeneralRadialEnvelopeFactor (lowest)
open MellinOddKKClippedRadialNormalizer (clipped)
open MellinOddKKMarkedShellTopRoot (node numerator)
open MellinOddKKRationalPhysicalProjection (transfer)
noncomputable section

def topMark (A:ℚ) (J d:ℕ):ℚ:=
  let s:=J-2*d
  numerator (A+d) A J d/(descPochhammer ℚ (J-s)).eval (node (A+d) s J)

def endpoint (A:ℚ) (J d:ℕ):ℚ:=
  let s:=J-2*d;let e:=J-s
  poch (A+d+s) e^2/poch (2*(A+d+s)) (2*e)

theorem ladder (A:ℚ) (J d:ℕ):
    poch (A+d) J^2/poch (2*(A+d)) (2*J)=lowest A J d*endpoint A J d:=by
  let s:=J-2*d;let e:=J-s
  have H:poch (A+d) J=poch (A+d) s*poch (A+d+s) e:=by
    rw [←append,show s+e=J by omega]
  have G:poch (2*(A+d)) (2*J)=poch (2*(A+d)) (2*s)*poch (2*(A+d+s)) (2*e):=by
    rw [←show 2*(A+d)+((2*s:ℕ):ℚ)=2*(A+d+s) by push_cast;ring,
      ←append,show 2*s+2*e=2*J by omega]
  unfold lowest endpoint
  rw [H,G]
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

theorem actual (p i j d:ℕ) (hp:1<(p:ℚ)):
    let V:ℤ:=(p:ℤ)+4+2*i;let A:ℚ:=(V:ℚ)/2;let J:=2*j
    transfer p i J d J=head₀ p i J*clipped A J d*endpoint A J d*topMark A J d:=by
  let V:ℤ:=(p:ℤ)+4+2*i;let A:ℚ:=(V:ℚ)/2;let J:=2*j
  have E:a₀ (p:ℚ)+i=A:=by unfold a₀ A V;push_cast;ring
  have V0:1<V:=by unfold V;omega
  have A0:1/2<A:=by
    unfold A
    have H:(1:ℚ)<V:=by exact_mod_cast V0
    linarith
  change transfer p i J d J=head₀ p i J*clipped A J d*endpoint A J d*topMark A J d
  rw [MellinOddKKRadialShellPrunedTransfer.same_spin p i J d hp,E]
  unfold MellinOddKKRadialShellPrunedTransfer.angularShell
  dsimp only
  change head₀ p i J*mag₀ A J d*(radial V J d 0/denom J 0*scale (A-1/2) A J 0*
      MellinOddKKClosedCollinearProjection.project (A+d)
        (fun n=>MellinOddKKPhysicalWardSpinBand.projected (J-2*0) (d-0) n (A+↑(0:ℕ)) (A-1/2+↑(0:ℕ)) (A+d)) J)=_
  simp only [Nat.mul_zero,Nat.sub_zero,Nat.cast_zero,add_zero]
  have D0:1/2<A+d:=by linarith [Nat.cast_nonneg (α:=ℚ) d]
  rw [MellinOddKKMarkedShellTopRoot.direct D0,ladder A J d]
  change _=_
  have P:=MellinOddKKClippedRadialNormalizer.absolute V j d V0
  change physicalNorm V J d 0*lowest A J d=clipped A J d at P
  calc
    _=head₀ p i J*(physicalNorm V J d 0*lowest A J d)*endpoint A J d*topMark A J d:=by
      unfold physicalNorm physicalScale topMark
      dsimp only
      simp only [div_eq_mul_inv]
      ac_rfl
    _=_:=by rw [P]

#print axioms actual
end
end AdS4CFT3.MellinOddKKSameSpinTopRoot
