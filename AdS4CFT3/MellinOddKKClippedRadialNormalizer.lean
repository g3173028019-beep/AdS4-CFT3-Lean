import AdS4CFT3.MellinOddKKGeneralRadialEnvelopeFactor
/-!
# Absolute descendant normalizer for both large and clipped spin

If J≥2d, the general depth-only common envelope cancels every
large spin ladder. If J<2d, the lowest spin is zero and the
unshifted r=0 normalization already has all factorial and
rising orders bounded by depth. Combining the two exact cases
removes the high-spin restriction from the normalized block.
-/
namespace AdS4CFT3.MellinOddKKClippedRadialNormalizer
open MellinOddKKCompositionQuadrature (poch)
open MellinOddKKPrimaryAngularNormalization (positive)
open MellinOddKKChargeReadout (mag₀)
open MellinOddKKGeneralRadialShellRatio (physicalNorm physicalScale radialFactor scaleFactor)
open MellinOddKKGeneralRadialEnvelopeFactor (lowest closed primary_scale radial0 physical)
noncomputable section

def rawZero (A:ℚ) (J d:ℕ):ℚ:=
  poch (2*A) (2*J)*poch A d^4/
   ((d.factorial:ℚ)*poch (2*A+J-1/2) d*poch (2*A) (2*d)*poch A J^2)

def clipped (A:ℚ) (J d:ℕ):ℚ:=if 2*d≤J then closed A J d else rawZero A J d

theorem raw_actual (V:ℤ) (j d:ℕ) (hV:1<V):
    physicalNorm V (2*j) d 0=rawZero ((V:ℚ)/2) (2*j) d:=by
  let A:ℚ:=(V:ℚ)/2;let J:=2*j
  have A0:1/2<A:=by
    unfold A
    have H:(1:ℚ)<V:=by exact_mod_cast hV
    linarith
  change physicalNorm V J d 0=rawZero A J d
  unfold physicalNorm
  dsimp only
  rw [radial0,MellinOddKKFirstRadialEnvelopeFactor.radial_zero,primary_scale,
    ←show ((2*j:ℕ):ℚ)=2*(j:ℚ) by push_cast;ring]
  change mag₀ A J d*((2:ℚ)^J*(J.factorial:ℚ)/
      (poch (2*A-1) J*poch (2*A+J-1) J))*
      (poch (2*A-1) J*poch A J^2/(J.factorial:ℚ))=rawZero A J d
  unfold mag₀ rawZero
  have B:poch (2*A-1) J≠0:=(positive (by linarith) _).ne'
  have C:poch (2*A+J-1) J≠0:=(positive (by linarith [Nat.cast_nonneg (α:=ℚ) J]) _).ne'
  have D:poch (2*A+J-1/2) d≠0:=(positive (by linarith [Nat.cast_nonneg (α:=ℚ) J]) _).ne'
  have E:poch (2*A) (2*d)≠0:=(positive (by linarith) _).ne'
  have F:poch A J≠0:=(positive (by linarith) _).ne'
  field_simp [B,C,D,E,F] <;> ring

theorem absolute (V:ℤ) (j d:ℕ) (hV:1<V):
    physicalNorm V (2*j) d 0*lowest ((V:ℚ)/2) (2*j) d=clipped ((V:ℚ)/2) (2*j) d:=by
  unfold clipped
  split_ifs with D
  · exact physical hV j d (by omega)
  · rw [raw_actual V j d hV]
    unfold lowest
    rw [show 2*j-2*d=0 by omega]
    norm_num [poch]

theorem every (V:ℤ) (j d r:ℕ) (hV:1<V) (hr:r≤j):
    let A:ℚ:=(V:ℚ)/2;let J:=2*j
    physicalNorm V J d r*lowest A J d=clipped A J d*
      (radialFactor A J d r*scaleFactor A J r):=by
  let A:ℚ:=(V:ℚ)/2;let J:=2*j
  change physicalNorm V J d r*lowest A J d=_
  rw [MellinOddKKGeneralRadialShellRatio.relative V J d r hV (by unfold J;omega)]
  rw [mul_right_comm,absolute V j d hV]

#print axioms absolute
#print axioms every
end
end AdS4CFT3.MellinOddKKClippedRadialNormalizer
