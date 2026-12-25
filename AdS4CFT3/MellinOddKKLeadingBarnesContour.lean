import AdS4CFT3.MellinOddKKLeadingBarnesSource
import AdS4CFT3.MellinOddGravityLeading
/-!
# The exact q=0 Mack source against the all-spin Einstein contour

This adapter joins the original pointwise charge readout directly to
the independent nonlocal Mellin integral. At all odd charges and all
physical angular spins the collinear projection is an absolute contour
amplitude. This does not silently identify the general four-leg Mack
block with its collinear reduction at arbitrary spin.
-/
namespace AdS4CFT3.MellinOddKKLeadingBarnesContour
open Finset
open MellinOddKKChargeReadout (source₀)
open MellinOddKKChargeValuation (oddCharge)
open MellinOddKKLeadingBarnesSource (symmetric reflect incoming)
open MellinOddGravityJetQ (R aQ Q)
open MellinOddGravityThresholdU (U BQ side inv)
open MellinOddGravityJetCrossing (act w)
open MellinOddKKCompositionQuadrature (poch)
noncomputable section

theorem rise (a:ℚ) (n:ℕ):poch a n=R n a:=by
  induction n with | zero=>rfl | succ n h=>simp only [poch,R,h]
theorem one_channel (b:ℕ):incoming ((b:ℚ)+3) ((b:ℚ)+7/2)=side false b:=by
  funext n;rw [MellinOddGravityThresholdU.someSide]
  unfold incoming U BQ aQ MellinEvenKKR4Sum.f
  simp only [rise];ring
theorem reflected (a:ℚ) (v:ℕ→ℚ):reflect a v=act a v:=by
  funext n
  simp only [reflect,act,w,rise,MellinEvenKKR4Sum.f]
theorem both (b:ℕ):source₀ (oddCharge b) 0=Q b 0:=by
  rw [MellinOddKKLeadingBarnesSource.charge,one_channel]
  funext n
  change (reflect (aQ b) (side false b) n+side false b n)/2=Q b 0 n
  rw [reflected,←MellinOddGravityJetCrossing.crossing,MellinOddGravityThresholdU.both]

theorem projected (b J:ℕ):
    inv (aQ b) (source₀ (oddCharge b) 0) J=
      ((1+(-1:ℚ)^J)/2)*((-1:ℚ)^J*R J (aQ b)/(4^J*R J (BQ b+1))):=by
  rw [both];exact MellinOddGravityCollinear.projected b J

theorem absolute (b l:ℕ):
    MellinOddKKThreshold.W b*MellinOddGravityThreshold.G b*
        (inv (aQ b) (source₀ (oddCharge b) 0) (2*l):ℝ)=
      (MellinOddGravityBlock.head b 0 (2*l):ℝ)*(MellinOddGravityLeadingNorm.C b (2*l):ℝ) :=by
  rw [both,←MellinOddGravityLeading.normalized,MellinOddGravityLeading.even]
theorem odd_cancel (b l:ℕ):inv (aQ b) (source₀ (oddCharge b) 0) (2*l+1)=0:=by
  rw [projected,pow_succ,pow_mul];norm_num
#print axioms absolute
end
end AdS4CFT3.MellinOddKKLeadingBarnesContour
