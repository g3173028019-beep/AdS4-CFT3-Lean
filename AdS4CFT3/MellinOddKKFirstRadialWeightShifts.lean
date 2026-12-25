import AdS4CFT3.MellinOddKKFirstRadialPublishedFactor
import AdS4CFT3.MellinOddKKClosedProjectedRecurrence
/-!
# Exact adjacent-spin and adjacent-depth Ward normalization ratios

The full bare-source weight factors at A and A+1, and at J and
J+2, differ by elementary Pochhammer endpoint ratios. This proof
tracks the original physical Ward head and its common absolute
normalization. The all-spin first inward primary comparison then
reduces to the separately proved rational expression.
-/
namespace AdS4CFT3.MellinOddKKFirstRadialWeightShifts
open Finset
open MellinOddKKCompositionQuadrature (poch)
open MellinOddKKPrimaryFourLegFactor (append)
open MellinOddKKPrimaryAngularNormalization (positive)
open MellinOddKKCollinearDirectIncoming (weight)
open MellinOddKKChargeReadout (a₀ B₀ residue₀ spectrum head₀ ward₀)
open MellinOddKKClosedProjectedRecurrence (exactSource)
open MellinOddKKFirstRadialPublishedFactor (shiftA shiftJ ward)
noncomputable section

theorem poch_shift {A:ℚ} (hA:0<A) (J:ℕ):
    poch (A+1) J=poch A J*(A+J)/A:=by
  have H:=append A 1 J
  rw [show 1+J=J+1 by omega,show poch A 1=A by simp [poch],Nat.cast_one] at H
  rw [poch] at H
  apply (eq_div_iff hA.ne').mpr
  linear_combination -H

theorem radial_weight {A:ℚ} (hA:0<A) (J:ℕ):weight (A+1) J=weight A J*shiftA A J:=by
  unfold weight shiftA
  rw [show A+1+1/2=(A+1/2)+1 by ring,poch_shift hA,poch_shift (by positivity:0<A+1/2)]
  have E:poch (A+1/2) J≠0:=(positive (by positivity) _).ne'
  have B:0<A+J+1/2:=by positivity
  field_simp [E,hA.ne',B.ne'] <;> ring

theorem spin_weight {A:ℚ} (hA:0<A) (J:ℕ):weight A (J+2)=weight A J*shiftJ A J:=by
  unfold weight shiftJ
  rw [append,append (A+1/2) J 2,pow_add]
  norm_num only [poch,Nat.cast_zero,Nat.cast_one,add_zero,mul_one]
  have E:poch (A+1/2) J≠0:=(positive (by positivity) _).ne'
  field_simp [E] <;> ring

theorem leading_source {p:ℚ} (hp:1<p) (l:ℕ):exactSource p 0 l=weight (a₀ p) (2*l):=by
  rw [MellinOddKKSpinFactoredSource.physical hp]
  unfold MellinOddKKSpinFactoredSource.reduced
  simp only [Nat.cast_zero,add_zero,Nat.zero_add,range_one,sum_singleton,Nat.sub_zero]
  rw [MellinOddKKLeadingBarnesSource.single,MellinOddKKFirstRadialClosedSource.zero_ratio]
  have E:B₀ p≠0:=by unfold B₀;linarith
  rw [mul_one_div_cancel E,mul_one]

theorem leading (p l:ℕ) (hp:1<(p:ℚ)):
    spectrum p 0 l=weight (a₀ p) (2*l)/head₀ p 0 (2*l):=by
  rw [MellinOddKKClosedProjectedRecurrence.primary p l hp,leading_source hp]

theorem head_ratio {p:ℚ} (hp:1<p) (J:ℕ):
    head₀ p 0 J/head₀ p 1 J=16*ward p J/ward (p+2) J:=by
  have E:poch (1/2) J≠0:=(positive (by norm_num) _).ne'
  have B:ward₀ p 0≠0:=(MellinOddKKFiniteWardWindow.ward_pos hp 0).ne'
  have D:ward₀ (p+2) J≠0:=(MellinOddKKFiniteWardWindow.ward_pos (by linarith) J).ne'
  unfold head₀
  norm_num only [Nat.cast_zero,Nat.cast_one,Nat.mul_zero,Nat.zero_add,add_zero,mul_zero,mul_one,Nat.mul_one]
  rw [pow_add]
  change _=16*ward₀ p J/ward₀ (p+2) J
  field_simp [E,B,D] <;> ring

#print axioms leading
#print axioms head_ratio
end
end AdS4CFT3.MellinOddKKFirstRadialWeightShifts
