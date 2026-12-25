import AdS4CFT3.MellinMixedKKOptical
import AdS4CFT3.MellinEvenKKGravityFrame
/-! # First genuine inelastic Einstein mixed matrix element
At τ=5 the odd inelastic space has two charge rows.  Combining the
actual one-loop block coefficient with the independent 2255 threshold
tree residue fixes the previously unresolved 2233 off-diagonal
entry, conditional only on the standard two-tree optical contraction.
The even τ=2 endpoint is a separate absolute three-factor check. -/
namespace AdS4CFT3.MellinMixedKKThresholdChecks
open Real MellinEvenKKR4Physical MellinEvenKKR4Sum MellinOddKKR4
open MellinOddMixedInversion MellinOddGravityThreshold
noncomputable section
/-- The optical contraction for two nonidentical vertices includes both orderings.
The two known solutions agree in the common convention; g is the Einstein
weighted OPE coefficient, not an individual anomalous dimension. -/
theorem odd_second (g:ℝ):
   (mixed 1=2*g*ope 1 0/freeΓ (o 0) (o 1)+
     2*G 1*ope 1 1/freeΓ (o 1) (o 1)) ↔ g= -18240/13:=by
  have p0:ov 1 0= -838252800/13:=by decide +kernel
  have p1:ov 1 1=279417600:=by decide +kernel
  have f0:og 1 0=64/39:=by decide +kernel
  have f1:og 1 1=64/21:=by decide +kernel
  have m:MellinOddMixedRatio.Q 1=6437781504000/13:=by decide +kernel
  rw [MellinOddMixedRatio.normalized,onorm 1 0 (by decide),onorm 1 1 (by decide),
    gnorm 1 0 (by decide),gnorm 1 1 (by decide),first_three.2.1,p0,p1,f0,f1,m]
  have N:π^2*C₄ 1≠0:=mul_ne_zero (pow_ne_zero _ pi_ne_zero) MellinOddMixedOptical.cp.ne'
  push_cast
  constructor
  · intro h
    apply (mul_left_cancel₀ N)
    linear_combination 32/1257379200*h
  · rintro rfl;ring
/-- The independently obtained physical integrated even dDisc equals the
elastic GFFT norm times the two signed tree shifts, with the actual
4π² monodromy and log²/4.  The Einstein shift carries π⁻². -/
theorem even_first:
    MellinEvenMixedRatio.DD 0=660602880*C₄ 1 ∧
    MellinEvenMixedRatio.DD 0=π^2*freeΓ (ch 0) (ch 0)*
      ((MellinEvenKKGravityFrame.shift 0 0:ℝ)/π^2)*MellinKKPhaseGrowth.mean 0 1:=by
  have q:(factor 0*(MellinEvenMixedRatio.correction 0+
       MellinEvenMixedRatio.d 0/112):ℚ)=660602880:=by decide +kernel
  have d:=MellinEvenMixedRatio.total 0
  rw [mul_assoc,←Rat.cast_mul,q] at d
  have h:MellinEvenKKGravityFrame.shift 0 0= -1120:=by decide +kernel
  have a:free 0 0=32/35:=by decide +kernel
  have b:MellinKKPhaseGrowth.pol 0= -645120:=by decide +kernel
  rw [d,free_real 0 0 (by decide),MellinKKPhaseGrowth.first,h,a,b]
  push_cast
  constructor <;> field_simp [pi_ne_zero] <;>ring
#print axioms odd_second
#print axioms even_first
end
end AdS4CFT3.MellinMixedKKThresholdChecks
