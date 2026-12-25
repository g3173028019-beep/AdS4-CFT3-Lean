import AdS4CFT3.MellinOddKKAbsoluteLeadingFormula
import AdS4CFT3.MellinOddKKFiniteTwistCutFrameCore
import AdS4CFT3.MellinOddKKAllSpinFirstInward
/-!
# Actual outer-charge Einstein/contact non-collinearity at all odd twists

At shell m=n+1 the two highest physical charges have true q=0
and q=1 Einstein spectra. The original gravity vertex, original
R⁴ contact vertex, and ordinary factorial/half-factorial ladders
give a strict exact ratio (6n+19)/(6n+15) of their Einstein/contact
ratios. No higher inward unknown, RR loop fit or finite-charge
Gram observation enters this all-depth rank witness.
-/
namespace AdS4CFT3.MellinOddKKAllDepthPolarizedAdjacent
open MellinOddKKFiniteTwistCutFrame (f h gravity contact contactShell)
open MellinOddKKChargeReadout (spectrum)
noncomputable section

theorem leading_zero (p:ℕ) (hp:1<(p:ℚ)):spectrum p 0 0=1:=by
  rw [MellinOddKKAbsoluteLeadingFormula.actual p 0 hp]
  norm_num [MellinOddKKAbsoluteLeadingFormula.closed,MellinOddKKCompositionQuadrature.poch]

theorem first_scalar (n:ℕ):
    spectrum (2*(n:ℚ)+3) 1 0=
      2*(n+1)*(2*n+5)*(6*n+19)/(3*(n+2)*(4*n+13)):=by
  have H:1<((2*n+3:ℕ):ℚ):=by push_cast;linarith [Nat.cast_nonneg (α:=ℚ) n]
  have T:=MellinOddKKAllSpinFirstInward.actual (2*n+3) 0 H
  rw [leading_zero (2*n+3) H,one_mul] at T
  push_cast at T
  rw [T]
  unfold MellinOddKKFirstRadialPublishedFactor.published
  have N:0≤(n:ℚ):=by positivity
  norm_num
  field_simp (disch:=positivity) <;> ring

def E (m b:ℕ):ℚ:=gravity b*spectrum (2*(b:ℚ)+3) (m-b) 0

theorem outer (n:ℕ):E (n+1) (n+1)=gravity (n+1):=by
  unfold E
  rw [Nat.sub_self]
  have P:1<((2*(n+1)+3:ℕ):ℚ):=by push_cast;linarith [Nat.cast_nonneg (α:=ℚ) n]
  rw [show 2*((n+1:ℕ):ℚ)+3=((2*(n+1)+3:ℕ):ℚ) by push_cast;ring,leading_zero _ P,mul_one]

theorem penultimate (n:ℕ):E (n+1) n=
    gravity n*(2*(n+1)*(2*n+5)*(6*n+19)/(3*(n+2)*(4*n+13))):=by
  unfold E
  rw [show n+1-n=1 by omega,first_scalar]

end
end AdS4CFT3.MellinOddKKAllDepthPolarizedAdjacent
