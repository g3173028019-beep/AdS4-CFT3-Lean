import AdS4CFT3.MellinOddRRAllOddHigherRawSpin
import AdS4CFT3.MellinOddRRAllOddIntegerPoleRatio
/-!
# Exact short physical RR outer projector at arbitrary higher shell

At literal Mellin shell r=u+2, the source projector consists
of 4(u+1) actual Barnes outer terms. Each reciprocal mode
has the integer displacement k=i+l. Its spin-length ratio
of two Pochhammer products reduces to one reciprocal product
of length 2u+9−2k independent of the spin. This is a
uniform exact higher-shell source theorem, not a primary
coefficient: lower physical Ward descendants remain to be
subtracted on each shell.
-/
namespace AdS4CFT3.MellinOddRRAllOddUniversalShortRawProjector
open Finset
open MellinOddKKCompositionQuadrature (poch)
open MellinOddRRAllOddResultRational (b)
open MellinOddRRAllOddBarnesCrossingKernel (aQ)
open MellinOddRRAllOddReciprocalProjector (B)
open MellinOddRRAllOddHigherRawSpin (c mix K projectedPole)
open MellinOddRRAllOddRawSpinParity (rawSpin)
open MellinOddRRAllOddAbsoluteNormalization (ddFactor)
noncomputable section

def angular (u J:ℕ):ℚ:=
  poch (aQ (u+2)) J^2/poch (B (aQ (u+2))) (2*J)

def reciprocal (u k J:ℕ):ℚ:=
  ((2*u+8-k).factorial:ℚ)/
    ((k.factorial:ℚ)*poch ((J:ℚ)+k+1) (2*u+8-k+1-k))

def shortSum (u J:ℕ):ℚ:=
  ∑i∈range 4, ∑l∈range (u+1), mix u i l*reciprocal u (i+l) J

theorem labels (u i l:ℕ) (I:i∈range 4) (L:l∈range (u+1)):
    c u i l=((2*u+8-(i+l):ℕ):ℚ)+1 ∧
    B (aQ (u+2))-c u i l=((i+l:ℕ):ℚ)+1:=by
  have I':=mem_range.mp I
  have L':=mem_range.mp L
  have H:i+l≤2*u+8:=by omega
  unfold c b B aQ
  push_cast [Nat.cast_sub H]
  constructor <;> ring

theorem projectedPole_exact (u i l J:ℕ) (I:i∈range 4) (L:l∈range (u+1)):
    projectedPole u i l J=angular u J*reciprocal u (i+l) J:=by
  have I':=mem_range.mp I
  have L':=mem_range.mp L
  have H:i+l≤2*u+8-(i+l)+1:=by omega
  have E:=labels u i l I L
  unfold projectedPole angular reciprocal
  rw [E.2,E.1,MellinOddRRAllOddIntegerPoleRatio.ratio _ _ _ H]

theorem source_exact (u j:ℕ):
    rawSpin (u+2) (2*j)=2*ddFactor (u+2)*K u*angular u (2*j)*shortSum u (2*j):=by
  rw [MellinOddRRAllOddHigherRawSpin.exact]
  have E:(∑i∈range 4,∑l∈range (u+1),mix u i l*projectedPole u i l (2*j))=
      angular u (2*j)*shortSum u (2*j):=by
    unfold shortSum
    rw [mul_sum]
    apply sum_congr rfl
    intro i I
    rw [mul_sum]
    apply sum_congr rfl
    intro l L
    rw [projectedPole_exact u i l (2*j) I L]
    ring
  rw [E]
  ring

#print axioms source_exact
end
end AdS4CFT3.MellinOddRRAllOddUniversalShortRawProjector
