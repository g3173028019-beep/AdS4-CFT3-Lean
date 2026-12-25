import AdS4CFT3.MellinOddKKGeneralRadialShellRatio
import AdS4CFT3.MellinOddKKFirstRadialEnvelopeFactor
/-!
# Depth-only absolute envelope normalization of every even descendant

For even J≥2d, take s=J−2d. The common lowest collinear
normalization cancels *all* spin-length Pochhammer factors
against the original r=0 Mack shell magnitude. The remaining
absolute formula involves only d-length rising products.
Combined with the general relative radial ratio it gives all
r-shell prefactors for the true finite even-collinear band.
There is no asymptotic or flat-space limit involved.
-/
namespace AdS4CFT3.MellinOddKKGeneralRadialEnvelopeFactor
open MellinOddKKCompositionQuadrature (poch)
open MellinOddKKPrimaryFourLegFactor (append)
open MellinOddKKPrimaryAngularNormalization (positive)
open MellinOddKKCollinearDirectIncoming (duplicate)
open MellinOddKKIntegerReplay (radial)
open MellinOddKKChargeReadout (mag₀)
open MellinOddKKGeneralRadialShellRatio (physicalNorm physicalScale radialFactor scaleFactor)
noncomputable section

def lowest (A:ℚ) (J d:ℕ):ℚ:=
  let s:=J-2*d
  poch (A+d) s^2/poch (2*(A+d)) (2*s)

def closed (A:ℚ) (J d:ℕ):ℚ:=
  let s:=J-2*d
  4^d*poch A d^2*poch (A+d+s+1/2) d/
    ((d.factorial:ℚ)*poch (2*A+J-1/2) d*poch (A+d+s) d)

theorem radial0 (V:ℤ) (J d:ℕ):radial V J d 0=radial V J 1 0:=by
  simp only [radial,poch]

theorem primary_scale (A:ℚ) (J:ℕ):
    physicalScale A J 0=poch (2*A-1) J*poch A J^2/(J.factorial:ℚ):=
  MellinOddKKFirstRadialEnvelopeFactor.scale_zero A J

theorem physical {V:ℤ} (hV:1<V) (j d:ℕ) (hd:d≤j):
    let A:ℚ:=(V:ℚ)/2;let J:=2*j
    physicalNorm V J d 0*lowest A J d=closed A J d:=by
  let A:ℚ:=(V:ℚ)/2;let J:=2*j;let s:=J-2*d
  change physicalNorm V J d 0*lowest A J d=closed A J d
  have A0:1/2<A:=by
    unfold A
    have H:(1:ℚ)<V:=by exact_mod_cast hV
    linarith
  have a0:0<A:=by linarith
  have D:2*d≤J:=by unfold J;omega
  have S:d+s+d=J:=by unfold s;omega
  have SP:poch A J=poch A d*poch (A+d) s*poch (A+d+s) d:=by
    rw [←append,←show A+((d+s:ℕ):ℚ)=A+d+s by push_cast;ring,←append,S]
  have DP:poch (2*A) (2*J)=poch (2*A) (2*d)*poch (2*(A+d)) (2*s)*
      (4^d*poch (A+d+s) d*poch (A+d+s+1/2) d):=by
    rw [show 2*J=2*d+(2*s+2*d) by omega,append (2*A) (2*d) (2*s+2*d),
      show 2*A+((2*d:ℕ):ℚ)=2*(A+d) by push_cast;ring,
      append (2*(A+d)) (2*s) (2*d),
      show 2*(A+d)+((2*s:ℕ):ℚ)=2*(A+d+s) by push_cast;ring,
      duplicate (A+d+s) d]
    ring

  unfold physicalNorm
  dsimp only
  rw [radial0, MellinOddKKFirstRadialEnvelopeFactor.radial_zero,primary_scale,
    ←show ((2*j:ℕ):ℚ)=2*(j:ℚ) by push_cast;ring]
  change mag₀ A J d*((2:ℚ)^J*(J.factorial:ℚ)/
      (poch (2*A-1) J*poch (2*A+J-1) J))*
      (poch (2*A-1) J*poch A J^2/(J.factorial:ℚ))*lowest A J d=closed A J d
  unfold lowest closed mag₀
  rw [show J-2*d=s by rfl,SP,DP]
  have H1:poch (2*A-1) J≠0:=(positive (by linarith) _).ne'
  have H2:poch (2*A+J-1) J≠0:=(positive (by linarith) _).ne'
  have H3:poch (2*A+J-1/2) d≠0:=(positive (by linarith [Nat.cast_nonneg (α:=ℚ) J]) _).ne'
  have H4:poch (2*A) (2*d)≠0:=(positive (by positivity) _).ne'
  have H5:poch A d≠0:=(positive a0 _).ne'
  have H6:poch (A+d) s≠0:=(positive (by positivity) _).ne'
  have H7:poch (A+d+s) d≠0:=(positive (by positivity) _).ne'
  have H8:poch (2*(A+d)) (2*s)≠0:=(positive (by positivity) _).ne'
  field_simp [H1,H2,H3,H4,H5,H6,H7,H8] <;> ring

theorem every_shell {V:ℤ} (hV:1<V) (j d r:ℕ) (hd:d≤j) (hr:r≤j):
    let A:ℚ:=(V:ℚ)/2;let J:=2*j
    physicalNorm V J d r*lowest A J d=closed A J d*
      (radialFactor A J d r*scaleFactor A J r):=by
  let A:ℚ:=(V:ℚ)/2;let J:=2*j
  change physicalNorm V J d r*lowest A J d=_
  rw [MellinOddKKGeneralRadialShellRatio.relative V J d r hV (by unfold J;omega),mul_right_comm,
    physical hV j d hd]

#print axioms physical
#print axioms every_shell
end
end AdS4CFT3.MellinOddKKGeneralRadialEnvelopeFactor
