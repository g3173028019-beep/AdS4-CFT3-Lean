import AdS4CFT3.MellinOddKKPrunedShellPhysicalTransfer
/-!
# Exact radial-successor transport for physical clipped Ward-shell products

A radial successor of the original shell changes (A,J,d) to
(A+1,J−2,d−1); the angular readout is literally unchanged when its
radial index drops by one. Only the original absolute normalization
factors differ. The identity also holds in clipped small-spin support.
It transports any independently known nonzero-normalization shell
coefficient using an exact rational scalar balance, never division by
an angular moment (which may vanish).
-/
namespace AdS4CFT3.MellinOddKKClippedRadialShiftTransport
open MellinOddKKClippedRadialNormalizer (clipped)
open MellinOddKKGeneralRadialShellRatio (radialFactor scaleFactor)
open MellinOddKKPrunedShellNormalizedReadout (readout)
noncomputable section

theorem exact_shift (A:ℚ) (J d r L:ℕ) (t v:ℚ)
    (HJ:2≤J) :
    let a:=clipped A J d*radialFactor A J d (r+1)*scaleFactor A J (r+1)
    let b:=clipped (A+1) (J-2) (d-1)*
      radialFactor (A+1) (J-2) (d-1) r*scaleFactor (A+1) (J-2) r
    b*readout (A+1+r) (J-2-2*r) (d-1-r) L=t →
    b≠0 → a*t=b*v →
    a*readout (A+(r+1:ℕ)) (J-2*(r+1)) (d-(r+1)) L=v:=by
  dsimp only
  intro h hb e
  rw [show A+((r+1:ℕ):ℚ)=A+1+(r:ℚ) by push_cast;ring,
      show J-2*(r+1)=J-2-2*r by omega,
      show d-(r+1)=d-1-r by omega]
  let a:=clipped A J d*radialFactor A J d (r+1)*scaleFactor A J (r+1)
  let b:=clipped (A+1) (J-2) (d-1)*
    radialFactor (A+1) (J-2) (d-1) r*scaleFactor (A+1) (J-2) r
  let f:=readout (A+1+r) (J-2-2*r) (d-1-r) L
  change b*f=t at h
  change b≠0 at hb
  change a*t=b*v at e
  change a*f=v
  apply mul_left_cancel₀ hb
  calc
    b*(a*f)=a*(b*f):=by ring
    _=b*v:=by rw [h,e]

#print axioms exact_shift
end
end AdS4CFT3.MellinOddKKClippedRadialShiftTransport
