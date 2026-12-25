import AdS4CFT3.MellinOddKKSixthPhysicalSlice
import AdS4CFT3.MellinOddKKSixthEdgeForecast
/-!
# Seventh-layer readout at an out-of-sample physical external charge

The sixth diagonal was inferred from small charges; p=47 lies outside
that reconstruction mesh. Each new radial primary is checked directly
against the unmodified physical source, using a common lower triangle.
This supplies a genuine second finite sixth-order edge measurement,
not an interpolation-based declaration of an all-charge row.
-/
namespace AdS4CFT3.MellinOddKKSixthHeldOutCharge
open MellinOddKKSixthTriangle (table)
open MellinOddKKHigherRowCertificate (trial trial_exact)
open MellinOddKKChargeReadout (spectrum)
open MellinOddKKTriangularReplay (cell)
set_option maxHeartbeats 100000000
set_option maxRecDepth 200000

def Point (q l:ℕ):Prop:=trial (table 47) 47 q l=table 47 q l
instance (q l:ℕ):Decidable (Point q l):=inferInstanceAs (Decidable (_=_))
theorem spin12:Point 0 6:=by decide +kernel
theorem spin10:Point 1 5:=by decide +kernel
theorem spin8:Point 2 4:=by decide +kernel
theorem spin6:Point 3 3:=by decide +kernel
theorem spin4:Point 4 2:=by decide +kernel
theorem spin2:Point 5 1:=by decide +kernel
theorem scalar:Point 6 0:=by decide +kernel

theorem checked {q l:ℕ} (h:q+l=6):cell 47 (table 47) q l=table 47 q l :=by
  have E:=trial_exact (table 47) 47 q l
  norm_num only [Nat.cast_ofNat] at E;rw [←E]
  rcases q with _|_|_|_|_|_|_|q
  · obtain rfl:l=6:=by omega
    exact spin12
  · obtain rfl:l=5:=by omega
    exact spin10
  · obtain rfl:l=4:=by omega
    exact spin8
  · obtain rfl:l=3:=by omega
    exact spin6
  · obtain rfl:l=2:=by omega
    exact spin4
  · obtain rfl:l=1:=by omega
    exact spin2
  · obtain rfl:l=0:=by omega
    exact scalar
  · omega

theorem higher (lower:∀i j,i+j≤5→cell 47 (MellinOddKKFifthTriangle.table 47) i j=MellinOddKKFifthTriangle.table 47 i j)
    (q l:ℕ) (small:q+l≤6):spectrum 47 q l=table 47 q l :=
  MellinOddKKHigherRowCertificate.advance 47 5 _ _ lower (MellinOddKKSixthTriangle.lower 47)
    (fun _ _ h=>checked h) q l small

#print axioms checked
end AdS4CFT3.MellinOddKKSixthHeldOutCharge
