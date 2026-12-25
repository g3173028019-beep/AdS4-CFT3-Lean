import AdS4CFT3.MellinOddKKFifthTriangle
import AdS4CFT3.MellinOddKKFourthUniversalPrimary
/-!
# Lowest physical odd charge: exact fifth radial primary, spin through ten

The full triangular Barnes/Mack source, including all descendants up
to spin ten, is evaluated at the first physical odd charge p=3. This
proves the candidate row at *that charge* without deducing a universal
fifth coefficient from the fit. The p-variable problem is separate.
-/
namespace AdS4CFT3.MellinOddKKFifthPhysicalSlice
open MellinOddKKFifthTriangle (table)
open MellinOddKKHigherRowCertificate (trial trial_exact)
open MellinOddKKChargeReadout (spectrum)
open MellinOddKKTriangularReplay (cell)
set_option maxHeartbeats 20000000
set_option maxRecDepth 100000

def Point (q l:ℕ):Prop:=trial (table 3) 3 q l=table 3 q l
instance (q l:ℕ):Decidable (Point q l):=inferInstanceAs (Decidable (_=_))
theorem spin10:Point 0 5:=by decide +kernel
theorem spin8:Point 1 4:=by decide +kernel
theorem spin6:Point 2 3:=by decide +kernel
theorem spin4:Point 3 2:=by decide +kernel
theorem spin2:Point 4 1:=by decide +kernel
theorem scalar:Point 5 0:=by decide +kernel

theorem edge {q l:ℕ} (e:q+l=5):cell 3 (table 3) q l=table 3 q l := by
  have E:=trial_exact (table 3) 3 q l
  norm_num only [Nat.cast_ofNat] at E
  rw [←E]
  rcases q with _|_|_|_|_|_|q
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

theorem complete (q l:ℕ) (e:q+l≤5):spectrum 3 q l=table 3 q l := by
  apply MellinOddKKHigherRowCertificate.advance 3 4 (MellinOddKKFourthTriangle.table 3) (table 3) _ 
    (MellinOddKKFifthTriangle.lower 3) (fun _ _ h=>edge h) q l e
  intro i j d
  rcases lt_or_eq_of_le d with less|equal
  · have h:i+j≤3:=by omega
    rw [MellinOddKKHigherRowCertificate.hereditary (b:=MellinOddKKTriangularReplay.proposed 3)
       (fun a b ab=>MellinOddKKFourthTriangle.lower 3 a b (ab.trans h)),
      MellinOddKKThirdUniversalPrimary.individual i j h (by norm_num),MellinOddKKFourthTriangle.lower 3 i j h]
  · exact MellinOddKKFourthUniversalPrimary.edge (by norm_num) i j equal

theorem scalar_weight:spectrum 3 5 0=55486018/2971485:=by
  rw [complete 5 0 (by decide)];norm_num [table,MellinOddKKFifthTriangle.scalar]

#print axioms complete
#print axioms scalar_weight
end AdS4CFT3.MellinOddKKFifthPhysicalSlice
