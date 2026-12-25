import AdS4CFT3.MellinOddKKRegularSpinRationalTransfer
import AdS4CFT3.MellinOddRRAllOddAllDepthNormalizedSolve
/-!
# Independent regular-spin rational RR primary function

The actual higher raw Mellin source consists of its original
short reciprocal-pole mixture and normalization, now exposed
as a rational function of the incoming spin. At J≥2r all
true shifted descendants in the RR recurrence are regular.
The literal independent RR solution is therefore one rational
spin function at fixed shell r, without using any CFT tree
coefficient as an input.
-/
namespace AdS4CFT3.MellinOddRRAllOddRegularSpinRationalSolve
open Finset
open MellinOddKKCompositionQuadrature (poch)
open MellinOddKKChargeReadout (a₀)
open MellinOddKKRegularSpinRationalTransfer (wave)
open MellinOddRRAllOddFifthShellData (shapeProduct)
open MellinOddRRAllOddHigherRawSpin (K mix)
open MellinOddRRAllOddAbsoluteNormalization (ddFactor)
noncomputable section

def shift (r:ℕ) (J:ℚ):ℚ:=
  (poch (7/2+J) r/poch (7/2) r)^2*(poch 6 (2*r)/poch (6+2*J) (2*r))

def reciprocal (u k:ℕ) (J:ℚ):ℚ:=
    ((2*u+8-k).factorial:ℚ)/((k.factorial:ℚ)*poch (J+k+1) (2*u+8-k+1-k))

def sum (u:ℕ) (J:ℚ):ℚ:=∑i∈range 4,∑l∈range (u+1),mix u i l*reciprocal u (i+l) J

def higher (u:ℕ) (J:ℚ):ℚ:=
    (2*ddFactor (u+2)*K u/7560)*(J+1)*(J+3)*(J+5)*shift (u+2) J*sum u J

theorem higher_exact (u J:ℕ):
    MellinOddRRAllOddUniversalRawNormalization.ratio u J=higher u J:=by
  unfold MellinOddRRAllOddUniversalRawNormalization.ratio
    MellinOddRRAllOddUniversalRawNormalization.shiftRatio
    MellinOddRRAllOddUniversalShortRawProjector.shortSum higher shift sum
  rw [show ((2*J:ℕ):ℚ)=2*(J:ℚ) by push_cast;ring]
  rfl

def raw :ℕ→ℚ→ℚ
  | 0,_=>1
  | 1,J=>MellinOddRRAllOddLowSpinExact.ratio J
  | u+2,J=>higher u J

theorem raw_exact (r l:ℕ):MellinOddRRAllOddAllDepthNormalizedSolve.rawRatio r l=raw r (2*l:ℕ):=by
  cases r with
  | zero=>rfl
  | succ r=>cases r with
    | zero=>rfl
    | succ u=>exact higher_exact u (2*l)

def coefficient (r:ℕ) (J:ℚ):ℚ:=
    raw r J-∑i:Fin r,∑k∈range (r-i.val+1),
      shapeProduct J k*coefficient i.val (J+2*k)*
        wave (a₀ 3+i.val) (J+2*k) (r-i.val) k
termination_by r
decreasing_by exact i.isLt

theorem actual (r l:ℕ) (H:r≤l):
    MellinOddRRAllOddAllDepthNormalizedSolve.coefficient r l=coefficient r (2*l:ℕ):=by
  induction r using Nat.strong_induction_on generalizing l with
  | ind r IH=>
    rw [MellinOddRRAllOddAllDepthNormalizedSolve.coefficient,coefficient,raw_exact]
    congr 1
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro k hk
    have K:k≤r-i.val:=by have:=mem_range.mp hk;omega
    have R:r-i.val≤l+k:=by omega
    have I:i.val≤l+k:=by omega
    have T:=MellinOddKKRegularSpinRationalTransfer.exact (a₀ 3+i.val) (l+k) (r-i.val) k R K
    rw [show l+k-k=l by omega] at T
    rw [IH i.val i.isLt (l+k) I,T]
    push_cast
    rw [show (2:ℚ)*(l+k)=2*l+2*k by ring]

#print axioms actual
end
end AdS4CFT3.MellinOddRRAllOddRegularSpinRationalSolve
