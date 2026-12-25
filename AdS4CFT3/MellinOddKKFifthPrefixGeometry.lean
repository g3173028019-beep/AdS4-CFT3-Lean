import AdS4CFT3.MellinOddKKFifthTriangle
import AdS4CFT3.MellinOddKKFourthUniversalPrimary
import AdS4CFT3.MellinOddKKCertifiedRowPrefix
/-!
# Inheriting the full lower triangle while resolving a fifth-row prefix

The fourth universal primary result establishes the lower source
equations at every rational regular charge. New finite certificates
therefore need address only the exposed spin-ten diagonal; once its
first R+1 entries are checked, all primary weights up to that radial
level are actual Mellin/Barnes outputs, not candidate formulas.
-/
namespace AdS4CFT3.MellinOddKKFifthPrefixGeometry
open MellinOddKKTriangularReplay (cell proposed)
open MellinOddKKHigherRowCertificate (eqn Replays)
open MellinOddKKFifthTriangle (table model)
open MellinOddKKChargeReadout (spectrum)

def cap:ℕ→ℕ|0=>53|1=>66|2=>70|3=>69|4=>68|5=>67|_=>0
def Ledger (q l:ℕ):Prop:=(eqn model q l).cap=cap q ∧ MellinChargeRayCertificate.boundary (eqn model q l)≤1
instance (q l:ℕ):Decidable (Ledger q l):=inferInstanceAs (Decidable (_∧_))

theorem local_equation {q l:ℕ} (d:Ledger q l) (r:Replays table q l (cap q+1)) {p:ℚ} (hp:1<p):
    cell p (table p) q l=table p q l :=
  MellinOddKKHigherRowCertificate.on_ray model table MellinOddKKFifthTriangle.valuation q l (cap q+1)
    d.2 (d.1.trans_lt (Nat.lt_succ_self _)) r hp

theorem old {p:ℚ} (hp:1<p) {q l:ℕ} (u:q+l≤4):
    cell p (MellinOddKKFourthTriangle.table p) q l=MellinOddKKFourthTriangle.table p q l := by
  rcases lt_or_eq_of_le u with d|d
  · have H:q+l≤3:=by omega
    rw [MellinOddKKHigherRowCertificate.hereditary (b:=proposed p)
      (fun a b ab=>MellinOddKKFourthTriangle.lower p a b (ab.trans H)),
      MellinOddKKThirdUniversalPrimary.individual q l H hp,MellinOddKKFourthTriangle.lower p q l H]
  · exact MellinOddKKFourthUniversalPrimary.edge hp q l d

theorem realized {p:ℚ} (hp:1<p) {R:ℕ}
    (edges:∀q l,q+l=5→q≤R→cell p (table p) q l=table p q l)
    {q l:ℕ} (global:q+l≤5) (radial:q≤R):spectrum p q l=table p q l :=
  MellinOddKKCertifiedRowPrefix.step p 4 R (MellinOddKKFourthTriangle.table p) (table p)
    (fun _ _ d=>old hp d) (MellinOddKKFifthTriangle.lower p) edges q l global radial
end AdS4CFT3.MellinOddKKFifthPrefixGeometry
