import AdS4CFT3.MellinOddRRAllOddUniversalShortRawProjector
import AdS4CFT3.MellinOddRRAllOddLowSpinExact
import AdS4CFT3.MellinOddRRAllOddSixthRawCore
/-!
# All higher odd RR raw sources normalized to the actual first shell

No new Taylor jet, fixed spin sample, or primary coefficient enters
the normalization. The entire spin dependence is in short rising
factorial products and the true finite outer angular mixture. The
relative raw source remains distinct from the physical subtracted
optical cut. The theorem applies to every u and even spin.
-/
namespace AdS4CFT3.MellinOddRRAllOddUniversalRawNormalization
open MellinOddKKCompositionQuadrature (poch)
open MellinOddRRAllOddRawSpinParity (rawSpin)
open MellinOddRRAllOddBarnesCrossingKernel (aQ)
open MellinOddRRAllOddReciprocalProjector (B)
open MellinOddRRAllOddHigherRawSpin (K)
open MellinOddRRAllOddAbsoluteNormalization (ddFactor)
open MellinOddRRAllOddUniversalShortRawProjector (angular shortSum source_exact)
open MellinOddRRAllOddSixthRawRatio (shift)
open MellinOddRRAllOddLowSpinExact (raw0)
open MellinOddRROddSevenTreeNormalization (shape)
open MellinOddKKPrimaryAngularNormalization (positive)
noncomputable section

def shiftRatio (r J:ℕ):ℚ:=
  (poch (7/2+(J:ℚ)) r/poch (7/2) r)^2*
    (poch 6 (2*r)/poch (6+((2*J:ℕ):ℚ)) (2*r))

def ratio (u J:ℕ):ℚ:=
  (2*ddFactor (u+2)*K u/7560)*
    ((J:ℚ)+1)*((J:ℚ)+3)*((J:ℚ)+5)*
    shiftRatio (u+2) J*shortSum u J

theorem angular_exact (u J:ℕ):
    angular u J=(poch (7/2) J^2/poch 6 (2*J))*shiftRatio (u+2) J:=by
  have A:aQ (u+2)=7/2+((u+2:ℕ):ℚ):=by unfold aQ;ring
  have C:B (aQ (u+2))=6+((2*(u+2):ℕ):ℚ):=by
    unfold B aQ
    push_cast
    ring
  unfold angular shiftRatio
  rw [C,A,shift (by norm_num:0<(7/2:ℚ)) (u+2) J,
    shift (by norm_num:0<(6:ℚ)) (2*(u+2)) (2*J)]
  have H0:= (positive (by norm_num:0<(6:ℚ)) (2*J)).ne'
  have H1:= (positive (by norm_num:0<(6:ℚ)) (2*(u+2))).ne'
  have H2:= (positive (by positivity:0<(6:ℚ)+((2*J:ℕ):ℚ)) (2*(u+2))).ne'
  have H3:= (positive (by norm_num:0<(7/2:ℚ)) (u+2)).ne'
  field_simp [H0,H1,H2,H3] <;> ring

theorem baseAngular (J:ℕ):
    poch (7/2) J^2/poch 6 (2*J)=shape J*((J:ℚ)+1)*((J:ℚ)+3)*((J:ℚ)+5):=by
  rw [show (6:ℚ)=2*3 by norm_num,MellinOddRROddSevenBarnesCrossing.duplication]
  norm_num only [show (3:ℚ)+1/2=7/2 by norm_num]
  unfold shape
  have H0:= (positive (by norm_num:0<(7/2:ℚ)) J).ne'
  have H1:= (positive (by norm_num:0<(3:ℚ)) J).ne'
  have H2:((J:ℚ)+1)≠0:=by positivity
  have H3:((J:ℚ)+3)≠0:=by positivity
  have H4:((J:ℚ)+5)≠0:=by positivity
  field_simp [H0,H1,H2,H3,H4] <;> ring

theorem exact (u j:ℕ):
    rawSpin (u+2) (2*j)=rawSpin 0 (2*j)*ratio u (2*j):=by
  rw [source_exact,angular_exact,baseAngular,raw0]
  unfold ratio
  ring

#print axioms exact
end
end AdS4CFT3.MellinOddRRAllOddUniversalRawNormalization
