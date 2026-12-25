import AdS4CFT3.MellinOddKKFirstRadialTwoWave
import AdS4CFT3.MellinOddKKPhysicalWardSpinBand
/-!
# Absolute radial factors at descendant depth one

The two original Mack radial shells are simplified retaining
the exact absolute factors (including the signed reflected
Pochhammer). The r=1/r=0 radial ratio is elementary. The
analogous four-leg scale ratio consumes the original factorial
and both column Pochhammer products; the spin parity fixes the
reflected sign of the leading factor.
-/
namespace AdS4CFT3.MellinOddKKFirstRadialShellFactors
open MellinOddKKCompositionQuadrature (poch)
open MellinOddKKPrimaryFourLegFactor (append)
open MellinOddKKPrimaryAngularNormalization (positive reflected)
open MellinOddKKIntegerReplay (radial)
open MellinOddKKIntegerAngular (denom)
open MellinOddKKDescendantFourLegFactor (scale)
open MellinOddKKChargeReadout (mag₀)
noncomputable section

def firstScale (A:ℚ) (J r:ℕ):ℚ:=scale (A-1/2) A J r/denom J r

def firstNorm (A:ℚ) (V:ℤ) (J r:ℕ):ℚ:=mag₀ A J 1*radial V J 1 r*firstScale A J r

def envelope (A:ℚ) (J:ℕ):ℚ:=poch (A+1) (J-2)^2/poch (2*A+2) (2*(J-2))

theorem radial_ratio (V:ℤ) (J:ℕ) (J0:2≤J):
    radial V J 1 1=radial V J 1 0*(-(2*((V:ℚ)/2)+J-1/2)/(J-1/2)):=by
  have K:((J-2).factorial:ℚ)≠0:=by positivity
  have H:(J:ℚ)-1/2≠0:=by
    have E:(2:ℚ)≤J:=by exact_mod_cast J0
    linarith
  unfold radial
  norm_num [poch] at *
  rw [show J+2=J+2 by rfl,pow_add]
  -- The reflected ladder is common and need not be cancelled.
  field_simp [K,H]
  ring

theorem scale_ratio {A:ℚ} (ha:1/2<A) (J:ℕ) (J0:2≤J):
    firstScale A J 1=firstScale A J 0*
      ((A-1/2)*J*(J-1)/(4*A^3)):=by
  let U:=A-1/2
  have U0:0<U:=by unfold U;linarith
  have a0:0<A:=by linarith
  have H:poch (2*U) J=poch (2*U) 2*poch (2*U+2) (J-2):=by
    rw [←show 2*U+((2:ℕ):ℚ)=2*U+2 by norm_num,←append,show 2+(J-2)=J by omega]
  have F:(J.factorial:ℚ)=(J:ℚ)*((J:ℚ)-1)*((J-2).factorial:ℚ):=by
    have E:J=(J-2+1)+1:=by omega
    conv_lhs=>rw [E,Nat.factorial_succ,Nat.factorial_succ,Nat.cast_mul,Nat.cast_mul]
    push_cast
    rw [Nat.cast_sub J0]
    ring
  unfold firstScale scale denom
  change _=_
  norm_num only [Nat.mul_zero,Nat.sub_zero,Nat.mul_one,poch,div_one,Nat.cast_zero,zero_add,Nat.cast_one,add_zero,mul_one,one_pow]
  have T:(U+U)=2*U:=by ring
  have S:(U+1+(U+1))=2*U+2:=by ring
  change (2:ℚ)^(3*J-2)*U^2*poch (U+1+(U+1)) (J-2)*(poch A J/A)^2/
      ((2:ℚ)^(3*J-2)*((J-2).factorial:ℚ))=
     ((2:ℚ)^(3*J)*poch (U+U) J*poch A J^2/((2:ℚ)^(3*J)*(J.factorial:ℚ)))*
       ((A-1/2)*J*(J-1)/(4*A^3))
  rw [T,S,H,F];norm_num [poch]
  have k:((J-2).factorial:ℚ)≠0:=by positivity
  have JJ:(J:ℚ)≠0:=by exact_mod_cast (show J≠0 by omega)
  have J1:(J:ℚ)-1≠0:=by
    have E:(2:ℚ)≤J:=by exact_mod_cast J0
    linarith
  field_simp [k,JJ,J1,a0.ne'] <;> ring

theorem norm_ratio (V:ℤ) (J:ℕ) (J0:2≤J) (hV:1<V):
    firstNorm ((V:ℚ)/2) V J 1=
      firstNorm ((V:ℚ)/2) V J 0*
        (-J*(J-1)*(2*((V:ℚ)/2)+J-1/2)*((V:ℚ)/2-1/2)/
          (4*((V:ℚ)/2)^3*(J-1/2))) :=by
  have h:1/2<(V:ℚ)/2:=by
    have E:(1:ℚ)<V:=by exact_mod_cast hV
    linarith
  unfold firstNorm
  rw [radial_ratio V J J0,scale_ratio h J J0]
  have E:(J:ℚ)-1/2≠0:=by
    have K:(2:ℚ)≤J:=by exact_mod_cast J0
    linarith
  have A:(V:ℚ)/2≠0:=by linarith
  field_simp [E,A] <;> ring

#print axioms norm_ratio
end
end AdS4CFT3.MellinOddKKFirstRadialShellFactors
