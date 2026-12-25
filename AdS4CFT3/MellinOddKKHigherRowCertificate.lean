import AdS4CFT3.MellinOddKKRayTriangle
import AdS4CFT3.MellinOddKKIntegerReplay
/-!
# Extensible local certificates for higher charge-resolved descendant rows

The symbolic degree calculation is parameterized by an independently
proposed triangular table. Only the newly exposed diagonal needs fresh
certificates: the lower triangle is transported from a previous proof.
A theorem about these replay equations is deliberately stronger than a
finite set of rational samples or an asymptotic fit.
-/
namespace AdS4CFT3.MellinOddKKHigherRowCertificate
open Finset
open MellinChargeFactoredPoles (Sheet)
open MellinChargeRayCertificate (times minus boundary)
open MellinOddKKTriangularReplay (cell addTerms)
open MellinOddKKChargeReadout (head₀ source₀ spectrum)
open MellinOddKKIntegerReplay (block block_exact)
open MellinChargeGermCertificate (Entry)
local notation "Σₛ" => MellinChargeRayCertificate.sum

def eqn (g:ℕ→ℕ→Sheet) (q l:ℕ):Sheet:=
  let rad:=Σₛ (fun i=>Σₛ (fun j=>times (g i j) (MellinOddKKRayMack.block i (2*j) (q-i) (2*l)))
    (l+(q-i)+1)) q
  let ang:=Σₛ (fun j=>times (g q j) (MellinOddKKRayMack.block q (2*j) 0 (2*l))) l
  minus (((minus (minus (MellinOddKKRayBarnes.source q (2*l)) rad) ang)).weight
    (MellinOddKKRayBarnes.head q (2*l)).inv) (g q l)

def evalTable (g:ℕ→ℕ→Sheet) (p:ℚ) (q l:ℕ):ℚ:=(g q l).value p

theorem pointwise (g:ℕ→ℕ→Sheet) (p:ℚ) (q l:ℕ) :
    (eqn g q l).value p=cell p (evalTable g p) q l-evalTable g p q l := by
  simp only [eqn,evalTable,cell,MellinChargeRayCertificate.minus_val,MellinChargeFactoredPoles.weight_val,
    MellinChargeRayCertificate.times_val,MellinChargeRayCertificate.sum_value,MellinOddKKRayMack.block_val,
    MellinOddKKRayBarnes.source_val,MellinOddKKRayBarnes.head_val,MellinChargeFactoredPoles.Mono.inv_at,
    MellinOddKKRayTriangle.addTerms_range,MellinOddKKChargeReadout.source_read,MellinOddKKChargeReadout.head_read,
    MellinOddKKChargeReadout.block_read,Entry.lit_val,div_eq_mul_inv]

def trial (g:ℕ→ℕ→ℚ) (p q l:ℕ):ℚ:=
  (source₀ p q (2*l)-
    addTerms (fun i=>addTerms (fun j=>g i j*block p i (2*j) (q-i) (2*l)) (l+(q-i)+1)) q-
    addTerms (fun j=>g q j*block p q (2*j) 0 (2*l)) l)/head₀ p q (2*l)

theorem trial_exact (g:ℕ→ℕ→ℚ) (p q l:ℕ):trial g p q l=cell p g q l := by
  simp only [trial,cell,MellinOddKKChargeReadout.source_read,MellinOddKKChargeReadout.head_read,
    MellinOddKKChargeReadout.block_read,Entry.lit_val,block_exact]

/-- Only this finite predicate involves any substantial integer evaluation. -/
def Replays (g:ℚ→ℕ→ℕ→ℚ) (q l n:ℕ):Prop:=
  ∀i:Fin n,trial (g (i.val+2)) (i.val+2) q l=g (i.val+2) q l
instance (g:ℚ→ℕ→ℕ→ℚ) (q l n:ℕ):Decidable (Replays g q l n):=inferInstanceAs (Decidable (∀_i:Fin n,_))

theorem on_ray (G:ℕ→ℕ→Sheet) (g:ℚ→ℕ→ℕ→ℚ) (equal:∀p,evalTable G p=g p)
    (q l n:ℕ) (reg:boundary (eqn G q l)≤1) (bound:(eqn G q l).cap<n)
    (checked:Replays g q l n) {p:ℚ} (hp:1<p) : cell p (g p) q l=g p q l := by
  have H:=MellinChargeRayCertificate.certify (eqn G q l) reg n bound
    (fun i=>by
      rw [pointwise,equal]
      have E:=checked i
      rw [trial_exact] at E
      push_cast at E
      exact sub_eq_zero.mpr E) p hp
  rw [pointwise,equal] at H
  exact sub_eq_zero.mp H

theorem addTerms_congr (f g:ℕ→ℚ) (n:ℕ) (e:∀i,i<n→f i=g i):addTerms f n=addTerms g n:=by
  simp only [MellinOddKKRayTriangle.addTerms_range]
  apply sum_congr rfl;intro i hi;exact e i (mem_range.mp hi)

theorem hereditary {p:ℚ} {a b:ℕ→ℕ→ℚ} {q l:ℕ}
    (same:∀i j,i+j≤q+l→a i j=b i j):cell p a q l=cell p b q l:=by
  unfold cell;dsimp only;congr 2
  · congr 1
    apply addTerms_congr;intro i hi
    apply addTerms_congr;intro j hj
    rw [same i j (by omega)]
  · apply addTerms_congr;intro j hj
    rw [same q j (by omega)]

theorem advance (p:ℚ) (D:ℕ) (old next:ℕ→ℕ→ℚ)
    (oldOK:∀q l,q+l≤D→cell p old q l=old q l)
    (agreement:∀q l,q+l≤D→next q l=old q l)
    (edge:∀q l,q+l=D+1→cell p next q l=next q l) :
    ∀q l,q+l≤D+1→spectrum p q l=next q l := by
  apply MellinOddKKTriangularReplay.replay
  intro q l ql
  rcases lt_or_eq_of_le ql with lt|e
  · have h:q+l≤D:=by omega
    rw [hereditary (b:=old) (fun i j ij=>agreement i j (ij.trans h)),oldOK q l h,agreement q l h]
  · exact edge q l e

#print axioms on_ray
#print axioms advance
end AdS4CFT3.MellinOddKKHigherRowCertificate
