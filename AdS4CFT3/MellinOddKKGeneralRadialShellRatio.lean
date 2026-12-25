import AdS4CFT3.MellinOddKKFirstRadialShellFactors
import AdS4CFT3.MellinOddKKSpinFactoredSource
/-!
# Exact relative normalization of every clipped descendant radial shell

The original radial coefficients and four-leg scales at r>0
are compared to r=0 with all signs and factorials retained.
Reflection cancels from the ratio because the original common
angular denominator is identical. The four-leg ladder cancels
by the exact Pochhammer duplication. Thus every shell factor
requires only r-length rising products and a falling spin
factorial, not a separately evaluated spin-length normalization.
-/
namespace AdS4CFT3.MellinOddKKGeneralRadialShellRatio
open MellinOddKKCompositionQuadrature (poch)
open MellinOddKKPrimaryFourLegFactor (append)
open MellinOddKKPrimaryAngularNormalization (positive)
open MellinOddKKCollinearDirectIncoming (duplicate)
open MellinOddKKIntegerReplay (radial)
open MellinOddKKIntegerAngular (denom)
open MellinOddKKDescendantFourLegFactor (scale)
open MellinOddKKChargeReadout (mag₀)
noncomputable section

def radialFactor (A:ℚ) (J d r:ℕ):ℚ:=
  (-1:ℚ)^r*poch (3/2-2*A-J-d) r*poch (-(d:ℚ)) r/
   (poch (1/2+J-r) r*(r.factorial:ℚ))

def scaleFactor (A:ℚ) (J r:ℕ):ℚ:=
  ((J.descFactorial (2*r):ℕ):ℚ)*poch (A-1/2) r/
    (4^r*poch A r^3)

def physicalScale (A:ℚ) (J r:ℕ):ℚ:=scale (A-1/2) A J r/denom J r

def physicalNorm (V:ℤ) (J d r:ℕ):ℚ:=
  let A:ℚ:=(V:ℚ)/2
  mag₀ A J d*radial V J d r*physicalScale A J r

theorem radial_relative (V:ℤ) (J d r:ℕ) (hr:2*r≤J):
    radial V J d r=radial V J d 0*radialFactor ((V:ℚ)/2) J d r:=by
  have hr' : (r:ℚ)≤J:=by exact_mod_cast (show r≤J by omega)
  have D:0<1/2+(J:ℚ)-r:=by linarith
  have P:poch (1/2+J-r) r≠0:=(positive D _).ne'
  have F:((J-2*r).factorial:ℚ)≠0:=by positivity
  unfold radial radialFactor
  simp only [Nat.cast_zero,Nat.sub_zero,Nat.mul_zero,Nat.add_zero,sub_zero,pow_zero,one_mul,mul_one,
    poch,Nat.factorial_zero,Nat.cast_one]
  rw [show 3/2+(J:ℚ)-1-r=1/2+J-r by ring,pow_add]
  field_simp [P,F] <;> ring

theorem scale_relative {A:ℚ} (hA:1/2<A) (J r:ℕ) (hr:2*r≤J):
    physicalScale A J r=physicalScale A J 0*scaleFactor A J r:=by
  let U:=A-1/2
  have hU:0<U:=by unfold U;linarith
  have a0:0<A:=by linarith
  have H:poch (2*U) J=4^r*poch U r*poch A r*poch (2*(U+r)) (J-2*r):=by
    rw [←show U+1/2=A by unfold U;ring,←duplicate,
      show 2*(U+r)=2*U+((2*r:ℕ):ℚ) by push_cast;ring,←append,
      show 2*r+(J-2*r)=J by omega]
  have F:(J.descFactorial (2*r):ℚ)*((J-2*r).factorial:ℚ)=J.factorial:=by
    exact_mod_cast (show J.descFactorial (2*r)*(J-2*r).factorial=J.factorial by
      rw [Nat.mul_comm];exact Nat.factorial_mul_descFactorial hr)
  have P:poch A r≠0:=(positive a0 _).ne'
  have T:poch U r≠0:=(positive hU _).ne'
  have F0:((J-2*r).factorial:ℚ)≠0:=by positivity
  have F1:(J.factorial:ℚ)≠0:=by positivity
  unfold physicalScale scale denom scaleFactor
  simp only [Nat.cast_zero,Nat.mul_zero,Nat.sub_zero,poch,one_pow,pow_zero,mul_one,one_mul,add_zero,div_one]
  change (2:ℚ)^(3*J-2*r)*poch U r^2*poch (U+r+(U+r)) (J-2*r)*(poch A J/poch A r)^2/
      ((2:ℚ)^(3*J-2*r)*((J-2*r).factorial:ℚ))=
    ((2:ℚ)^(3*J)*poch (U+U) J*poch A J^2/((2:ℚ)^(3*J)*(J.factorial:ℚ)))*
      ((J.descFactorial (2*r):ℚ)*poch U r/(4^r*poch A r^3))
  rw [show U+r+(U+r)=2*(U+r) by ring,show U+U=2*U by ring,H,←F]
  -- At r=0 the falling factorial is one; at r>0 it is strictly positive.
  have Q:(J.descFactorial (2*r):ℚ)≠0:=by
    intro Z;rw [Z,zero_mul] at F;exact F1 F.symm
  field_simp [P,T,F0,Q] <;> ring

theorem relative (V:ℤ) (J d r:ℕ) (hV:1<V) (hr:2*r≤J):
    physicalNorm V J d r=physicalNorm V J d 0*
      (radialFactor ((V:ℚ)/2) J d r*scaleFactor ((V:ℚ)/2) J r):=by
  have h:1/2<(V:ℚ)/2:=by
    have Q:(1:ℚ)<V:=by exact_mod_cast hV
    linarith
  unfold physicalNorm
  dsimp only
  rw [radial_relative V J d r hr,scale_relative h J r hr]
  ring

#print axioms relative
end
end AdS4CFT3.MellinOddKKGeneralRadialShellRatio
