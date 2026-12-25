import AdS4CFT3.MellinOddKKSixthTriangle
import AdS4CFT3.MellinOddKKFifthPhysicalSlice
import AdS4CFT3.MellinOddKKFifthPrefixGeometry
/-! # Actual twenty-eight primary weights at the first physical charge p=3

The exposed spin-twelve diagonal is checked on the specified four-leg
tree equation. The certified fifth triangle at p=3 handles every lower
ancestor. No assumption about universal fifth or sixth scalar weights
is required. -/
namespace AdS4CFT3.MellinOddKKSixthPhysicalSlice
open MellinOddKKSixthTriangle (table)
open MellinOddKKHigherRowCertificate (trial trial_exact)
open MellinOddKKChargeReadout (spectrum)
open MellinOddKKTriangularReplay (cell)
set_option maxHeartbeats 90000000
set_option maxRecDepth 180000

def Point (i j:ℕ):Prop:=trial (table 3) 3 i j=table 3 i j
instance (i j:ℕ):Decidable (Point i j):=inferInstanceAs (Decidable (_=_))
theorem spin12:Point 0 6:=by decide +kernel
theorem spin10:Point 1 5:=by decide +kernel
theorem spin8:Point 2 4:=by decide +kernel
theorem spin6:Point 3 3:=by decide +kernel
theorem spin4:Point 4 2:=by decide +kernel
theorem spin2:Point 5 1:=by decide +kernel
theorem scalar:Point 6 0:=by decide +kernel

theorem edge {q l:ℕ} (e:q+l=6):cell 3 (table 3) q l=table 3 q l :=by
  have E:=trial_exact (table 3) 3 q l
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
theorem complete (q l:ℕ) (small:q+l≤6):spectrum 3 q l=table 3 q l :=by
  apply MellinOddKKHigherRowCertificate.advance 3 5 _ _ _ (MellinOddKKSixthTriangle.lower 3)
    (fun _ _ e=>edge e) q l small
  intro i j d
  rcases lt_or_eq_of_le d with low|E
  · have h:i+j≤4:=by omega
    rw [MellinOddKKHigherRowCertificate.hereditary (b:=MellinOddKKFourthTriangle.table 3)
      (fun a b ab=>MellinOddKKFifthTriangle.lower _ _ _ (ab.trans h)),MellinOddKKFifthPrefixGeometry.old (by norm_num) h,
      MellinOddKKFifthTriangle.lower _ _ _ h]
  · exact MellinOddKKFifthPhysicalSlice.edge E

theorem scalar_weight:spectrum 3 6 0=2223964748/84984471 :=by
  rw [complete 6 0 (by decide)];norm_num [table,MellinOddKKSixthTriangle.scalar]

#print axioms complete
#print axioms scalar_weight
end AdS4CFT3.MellinOddKKSixthPhysicalSlice
