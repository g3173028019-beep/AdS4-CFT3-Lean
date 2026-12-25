import AdS4CFT3.MellinOddKKThresholdProjectorRay
import AdS4CFT3.MellinOddKKLeadingBarnesContour
/-!
# All physical angular spins of the true threshold source on the regular ray

The physical odd-charge identity comes from the two crossed Einstein
contours, not from fitting arbitrary rational charges. Positive
denominators on p>1 are established on both sides independently. The
result extends the actual threshold *source projector*. A generic
Mack-block input at arbitrary spin, rather than a standard leading
collinear expansion, still needs its own block normalization comparison.
-/
namespace AdS4CFT3.MellinOddKKAllSpinWardRay
open MellinOddKKChargeValuation (oddCharge)
open MellinOddKKThresholdProjectorRay (project ray)
open MellinOddKKChargeReadout (source₀ B₀ a₀)
open MellinOddGravityJetQ (aQ)
open MellinOddGravityThresholdU (BQ inv)
open MellinOddKKRegularChargeContinuation (rising_pos)
noncomputable section

theorem physical (b J:ℕ):project (oddCharge b) J=ray (oddCharge b) J:=by
  have M:a₀ (oddCharge b)=aQ b:=(MellinOddKKLeadingBarnesSource.parameters b).2
  have B:B₀ (oddCharge b)=BQ b:=(MellinOddKKLeadingBarnesSource.parameters b).1
  simpa only [project,ray,MellinOddKKThresholdProjectorRay.anti,inv,MellinOddGravityThresholdU.anti,
    M,B,MellinOddKKLeadingBarnesContour.rise,MellinEvenKKR4Sum.f]
    using MellinOddKKLeadingBarnesContour.projected b J
theorem all {p:ℚ} (regular:1<p) (J:ℕ):project p J=ray p J:=
  MellinOddKKThresholdProjectorRay.regular J (fun b=>physical b J) regular
theorem odd {p:ℚ} (regular:1<p) (l:ℕ):project p (2*l+1)=0:=by
  rw [all regular];unfold ray;rw [pow_succ,pow_mul];norm_num
theorem even {p:ℚ} (regular:1<p) (l:ℕ):
    project p (2*l)=MellinOddKKCompositionQuadrature.poch (a₀ p) (2*l)/
      (4^(2*l)*MellinOddKKCompositionQuadrature.poch (B₀ p+1) (2*l)):=by
  have s:(-1:ℚ)^(2*l)=1:=by rw [pow_mul];norm_num
  rw [all regular];norm_num [ray,s]
theorem active {p:ℚ} (reg:1<p) (l:ℕ):0<project p (2*l):=by
  rw [even reg]
  exact div_pos (rising_pos _ (zero_lt_one.trans (MellinOddKKThresholdProjectorRay.aPos reg)))
    (mul_pos (by positivity) (rising_pos _ (by positivity [MellinOddKKThresholdProjectorRay.bPos reg])))
#print axioms all
end
end AdS4CFT3.MellinOddKKAllSpinWardRay
