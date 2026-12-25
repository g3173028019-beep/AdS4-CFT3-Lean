import AdS4CFT3.MellinOddKKThirdRadialPrimaryAttachment
import AdS4CFT3.MellinOddKKNormalizedTrialRows
import AdS4CFT3.MellinOddKKFirstRadialWeightShifts
/-!
# The all-spin third-inward physical primary gain

The exact nine-ancestor normalized residue is converted back to
the original absolute Ward head. The resulting quartic charge
polynomial holds at every even physical spin, provided the
separately proved original depth-three intermediate wave
identities are used. This module does not infer the spectrum
from the historical finite scalar or spinning table.
-/
namespace AdS4CFT3.MellinOddKKThirdRadialPrimaryGain
open MellinOddKKChargeReadout (a₀ head₀ spectrum)
open MellinOddKKCompositionQuadrature (poch)
open MellinOddKKPrimaryAngularNormalization (positive)
open MellinOddKKFirstRadialPublishedFactor (ward headRatio head_reduced)
open MellinOddKKThirdRadialPrimaryFactor (closed)
open MellinOddKKCollinearDirectIncoming (weight)
noncomputable section

def quartic (J p:ℚ):ℚ:=
  (8*J^3+60*J^2+142*J+105)*p^4+
  (24*J^4+360*J^3+1770*J^2+3474*J+2310)*p^3+
  (24*J^5+564*J^4+4768*J^3+18000*J^2+30428*J+18396)*p^2+
  (8*J^6+288*J^5+3788*J^4+23688*J^3+74492*J^2+111672*J+62040)*p+
  24*J^6+648*J^5+6912*J^4+36936*J^3+103176*J^2+141264*J+73056

def gain (J p:ℚ):ℚ:=
  4*(2*J+p)*(p-1)*(p+1)*(p+3)*(2*J+p+2)*(2*J+p+4)*quartic J p/
    (3*p*(2*J+3)*(2*J+5)*(2*J+7)*(2*J+p+1)*(2*J+p+3)*(2*J+p+5)*
      (2*J+2*p+11)*(2*J+2*p+13)*(2*J+2*p+15))

theorem head3 {p:ℚ} (hp:1<p) (j:ℕ):head₀ p 0 j/head₀ p 3 j=4096*ward p j/ward (p+6) j:=by
  have E:poch (1/2) j≠0:=(positive (by norm_num) _).ne'
  have B:MellinOddKKChargeReadout.ward₀ p 0≠0:=(MellinOddKKFiniteWardWindow.ward_pos hp 0).ne'
  have W:MellinOddKKChargeReadout.ward₀ (p+6) j≠0:=(MellinOddKKFiniteWardWindow.ward_pos (by linarith) j).ne'
  unfold head₀
  norm_num only [Nat.cast_zero,Nat.cast_ofNat,Nat.mul_zero,Nat.zero_add,add_zero,mul_zero,Nat.mul_one]
  rw [pow_add]
  change _=4096*MellinOddKKChargeReadout.ward₀ p j/MellinOddKKChargeReadout.ward₀ (p+6) j
  field_simp [E,B,W] <;> ring

theorem triple_head {p J:ℚ} (hp:1<p) (hJ:0≤J):
    ward p J/ward (p+6) J=headRatio p J*headRatio (p+2) J*headRatio (p+4) J:=by
  have W2:ward (p+2) J≠0:=by unfold ward;positivity [show 0<p+2-1 by linarith]
  have W4:ward (p+4) J≠0:=by unfold ward;positivity [show 0<p+4-1 by linarith]
  rw [←head_reduced hp hJ,←head_reduced (by linarith:1<p+2) hJ,←head_reduced (by linarith:1<p+4) hJ]
  rw [show p+2+2=p+4 by ring,show p+4+2=p+6 by ring]
  field_simp [W2,W4] <;> ring

set_option maxHeartbeats 5000000 in
theorem closed_gain {p J:ℚ} (hp:1<p) (hJ:0≤J):
    closed ((p+4)/2) J*4096*ward p J/ward (p+6) J=gain J p:=by
  rw [show closed ((p+4)/2) J*4096*ward p J/ward (p+6) J=
     closed ((p+4)/2) J*4096*(ward p J/ward (p+6) J) by ring,triple_head hp hJ]
  unfold closed MellinOddKKThirdRadialPrimaryFactor.factor MellinOddKKThirdRadialPrimaryFactor.reducedClosed
    MellinOddKKThirdRadialPrimaryFactor.poly headRatio gain quartic
  have p0:0<p:=by linarith
  field_simp (disch:=first | positivity | linarith) <;> ring

theorem actual (p l:ℕ) (hp:1<(p:ℚ)):
    spectrum p 3 l=spectrum p 0 l*gain (2*l:ℕ) p:=by
  let A:=a₀ (p:ℚ);let J:=2*l
  have H0:head₀ p 0 J≠0:=(MellinOddKKFiniteWardWindow.head_pos hp 0 J).ne'
  have H3:head₀ p 3 J≠0:=(MellinOddKKFiniteWardWindow.head_pos hp 3 J).ne'
  rw [MellinOddKKNormalizedTrialRows.to_absolute p 3 l hp (MellinOddKKThirdRadialPrimaryAttachment.actual p l hp),
    MellinOddKKFirstRadialWeightShifts.leading p l hp,←closed_gain hp (Nat.cast_nonneg (α:=ℚ) J)]
  change weight A J*closed A J/head₀ p 3 J=weight A J/head₀ p 0 J*
    (closed A J*4096*ward p J/ward ((p:ℚ)+6) J)
  rw [show closed A J*4096*ward p J/ward ((p:ℚ)+6) J=closed A J*
    (4096*ward p J/ward ((p:ℚ)+6) J) by ring,←head3 hp J]
  field_simp [H0,H3] <;> ring

/-- The established scalar formula is recovered directly from
the complete rational gain, with no external spin fit. -/
theorem scalar_gain {p:ℚ} (hp:1<p):
    gain 0 p=4*(p-1)*(p+2)*(p+4)*(35*p^4+770*p^3+6132*p^2+20680*p+24352)/
      (105*(p+5)*(2*p+11)*(2*p+13)*(2*p+15)):=by
  unfold gain quartic
  norm_num
  have p0:0<p:=by linarith
  field_simp (disch:=positivity) <;> ring

#print axioms actual
#print axioms scalar_gain
end
end AdS4CFT3.MellinOddKKThirdRadialPrimaryGain
