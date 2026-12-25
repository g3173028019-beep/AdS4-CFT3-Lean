import AdS4CFT3.MellinOddKKFifthRadialSignBands
import AdS4CFT3.MellinOddKKFifthAngularSignBands
/-!
# What three independently measurable determinant signs locate on the KK tower

Use the unshifted 3×3 window, the unit radial shift, and the one-even-spin
shift. Each sign is invariant under independent nonzero normalization of
complete rows or columns. A single window cannot tell which of its two
positive bands was sampled; the fused diagnostic resolves five distinct
interior charge regions and leaves only the very low and very high
aligned bands indistinguishable. Two of the eight sign patterns cannot
occur on the entire tower, including the isolated physical p=31.
-/
namespace AdS4CFT3.MellinOddKKWindowSignTomography
open MellinOddKKChargeValuation (oddCharge)
open MellinOddKKChargeReadout (spectrum)
open MellinOddKKThreeChannelDeterminant (discriminant det diag)
inductive Region where | aligned | isolated | early | middle | radialRestored | angularLag deriving DecidableEq

def center (b:ℕ):ℚ:=discriminant (spectrum (oddCharge b))
def radial (b:ℕ):ℚ:=MellinOddKKFifthRadialSignBands.measured (oddCharge b)
def angular (b:ℕ):ℚ:=MellinOddKKFifthAngularSignBands.measured (oddCharge b)
def flags (b:ℕ):Bool×Bool×Bool:=(decide (0<center b),decide (0<radial b),decide (0<angular b))

def decode : Bool×Bool×Bool→Option Region
 | (true,true,true)=>some .aligned
 | (true,false,true)=>some .isolated
 | (false,false,true)=>some .early
 | (false,false,false)=>some .middle
 | (false,true,false)=>some .radialRestored
 | (true,true,false)=>some .angularLag
 | _=>none

def region (b:ℕ):Region:=
 if b≤13 then .aligned else if b≤14 then .isolated else if b≤26 then .early else
 if b≤320 then .middle else if b≤322 then .radialRestored else if b≤1320 then .angularLag else .aligned

theorem central (b:ℕ):center b=discriminant (MellinOddKKFourthTriangle.table (oddCharge b)) :=by
  have val (i j:ℕ) (q:i≤2) (l:j≤2):spectrum (oddCharge b) i j=MellinOddKKFourthTriangle.table (oddCharge b) i j:=
    MellinOddKKFourthUniversalPrimary.complete (MellinOddKKResolvedMixingInvariants.regular b) i j (by omega)
  unfold center discriminant det diag
  simp only [val 0 0 (by decide) (by decide),val 0 1 (by decide) (by decide),val 0 2 (by decide) (by decide),
    val 1 0 (by decide) (by decide),val 1 1 (by decide) (by decide),val 1 2 (by decide) (by decide),
    val 2 0 (by decide) (by decide),val 2 1 (by decide) (by decide),val 2 2 (by decide) (by decide)]

theorem calibrated (b:ℕ):decode (flags b)=some (region b) :=by
  obtain ⟨c₁,c₂,c₃⟩:=MellinOddKKChargeSignBands.physical_regions b
  obtain ⟨r₁,r₂,r₃⟩:=MellinOddKKFifthRadialSignBands.signs b
  obtain ⟨a₁,a₂,a₃⟩:=MellinOddKKFifthAngularSignBands.signs b
  unfold flags radial angular region;rw [central]
  split_ifs with h j k l m n
  · simp [c₁ (by omega),r₁ (by omega),a₁ (by omega),decode]
  · simp [c₁ (by omega),not_lt.mpr (r₂ (by omega) (by omega)).le,a₁ (by omega),decode]
  · simp [not_lt.mpr (c₂ (by omega) (by omega)).le,not_lt.mpr (r₂ (by omega) (by omega)).le,a₁ (by omega),decode]
  · simp [not_lt.mpr (c₂ (by omega) (by omega)).le,not_lt.mpr (r₂ (by omega) (by omega)).le,
      not_lt.mpr (a₂ (by omega) (by omega)).le,decode]
  · simp [not_lt.mpr (c₂ (by omega) (by omega)).le,r₃ (by omega),not_lt.mpr (a₂ (by omega) (by omega)).le,decode]
  · simp [c₃ (by omega),r₃ (by omega),not_lt.mpr (a₂ (by omega) (by omega)).le,decode]
  · simp [c₃ (by omega),r₃ (by omega),a₃ (by omega),decode]

theorem forbidden (b:ℕ):flags b≠(false,true,true) ∧ flags b≠(true,false,false) :=by
  have H:=calibrated b;constructor <;> intro e <;> rw [e] at H <;> cases H

theorem charge_bin (b:ℕ):decode (flags b)=some .aligned ↔ b≤13 ∨ 1321≤b :=by
  rw [calibrated];unfold region;split_ifs <;> simp_all <;> omega

#print axioms calibrated
#print axioms forbidden
end AdS4CFT3.MellinOddKKWindowSignTomography
