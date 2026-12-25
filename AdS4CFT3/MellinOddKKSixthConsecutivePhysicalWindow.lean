import AdS4CFT3.MellinOddKKSixthR3Charges4
import AdS4CFT3.MellinOddKKSixthR4Charges4
import AdS4CFT3.MellinOddKKSixthR5Charges4
import AdS4CFT3.MellinOddKKSixthR6Charges4
import AdS4CFT3.MellinOddKKSeventhNeighborContract
import AdS4CFT3.MellinOddKKSixthJoinedPrefix3
import AdS4CFT3.MellinOddKKSixthRawLimit
/-!
# Source-complete sixth triangle at four regular charges and two physical bins

The q=6 cached trace provides four new ordinary regular points. Join its
actual four-leg equation with the previously retained q=3,4,5 points
and archived ancestors. Two of the four charges, p=7 and p=9, are on
the original odd KK tower. They give two adjacent measured optical
stencils without assuming the still unfinished all-charge scalar ray.
The other two charges are analytic continuation, not even-KK measurements.
-/
namespace AdS4CFT3.MellinOddKKSixthConsecutivePhysicalWindow
open MellinOddKKSixthTriangle (table)
open MellinOddKKChargeReadout (spectrum)
open MellinOddKKChargeValuation (oddCharge)
open MellinOddKKSixthFiniteSource (Archive)
open MellinOddKKSixthSevenRawBins (calibrated measured at_charge)
def height (k:Fin 4):ℕ:=4+k.val+2
theorem complete (k:Fin 4) (H:Archive (height k)) (q l:ℕ) (d:q+l≤6):
    spectrum (height k) q l=table (height k) q l:=by
  have reg:1<(height k:ℚ):=by unfold height;exact_mod_cast (show 1<4+k.val+2 by omega)
  apply MellinOddKKSeventhNeighborContract.neighbor (idx:=4+k.val) (n:=height k) rfl _ _
    (MellinOddKKSixthR3Charges4.checked (H.three 3 3 (by decide)) (H.fortySeven 3 3 (by decide)) k)
    (MellinOddKKSixthR4Charges4.checked (H.three 4 2 (by decide)) (H.fortySeven 4 2 (by decide)) k)
    (MellinOddKKSixthR5Charges4.checked (H.three 5 1 (by decide)) (H.fortySeven 5 1 (by decide)) k)
    (MellinOddKKSixthR6Charges4.checked (H.three 6 0 (by decide)) (H.fortySeven 6 0 (by decide)) k)
    q l d
  · intro i j low;rw [MellinOddKKSixthTriangle.lower _ _ _ low];exact H.lower i j low
  · intro i j deg below;exact MellinOddKKSixthJoinedPrefix3.rows reg H (by omega) (by omega)

theorem seven (H:Archive 7):spectrum 7 6 0=1053995340/1148147:=by
  have E:=complete (⟨1,by decide⟩:Fin 4) H 6 0 (by decide)
  norm_num [height] at E
  exact E.trans (by decide +kernel)
theorem nine (H:Archive 9):spectrum 9 6 0=967018259768/324876825:=by
  have E:=complete (⟨3,by decide⟩:Fin 4) H 6 0 (by decide)
  norm_num [height] at E
  exact E.trans (by decide +kernel)

/-- Only the seven stencil charges in these two readouts, not the
whole rational continuation, enter the lower-shell premise. -/
theorem stencil (b:ℕ) (k:Fin 4) (odd:(height k:ℚ)=oddCharge b)
    (parents:∀j:ℕ,j≤6→ Archive (oddCharge (b+(6-j)))):measured b=calibrated b:=by
  apply MellinOddKKSeventhStaggeredReadout.locality
  intro j hj
  by_cases isSix:j=6
  · subst j;simp only [Nat.sub_self,Nat.add_zero]
    have H:Archive (height k):=by rw [odd];simpa using parents 6 (by decide)
    rw [←odd,complete k H 6 0 (by decide)]
  · have bound:j≤5:=by omega
    rw [(parents j hj).lower j 0 (by omega),MellinOddKKSixthTriangle.lower _ _ _ (by omega)]

theorem bin_two (parents:∀j:ℕ,j≤6→ Archive (oddCharge (2+(6-j)))):
    measured 2=53748736000000/44801898141:=by
  rw [stencil 2 ⟨1,by decide⟩ (by decide +kernel) parents,MellinOddKKSixthRawLimit.raw_formula]
  decide +kernel
theorem bin_three (parents:∀j:ℕ,j≤6→ Archive (oddCharge (3+(6-j)))):
    measured 3=49890621000704/54428752287:=by
  rw [stencil 3 ⟨3,by decide⟩ (by decide +kernel) parents,MellinOddKKSixthRawLimit.raw_formula]
  decide +kernel
#print axioms complete
#print axioms bin_three
end AdS4CFT3.MellinOddKKSixthConsecutivePhysicalWindow
