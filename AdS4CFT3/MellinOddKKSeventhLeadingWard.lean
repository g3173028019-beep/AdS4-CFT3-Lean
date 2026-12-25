import AdS4CFT3.MellinOddKKSixthSharedDenominator
import AdS4CFT3.MellinOddKKSeventhSpinCandidates
/-!
# The complete original Ward residual for the next leading spin J=14

The crossed contour supplies the target rational function. The Mack
source below retains the seven lower angular waves, the known physical
head, and no radial or speculative seventh inward data. The shared
denominator criterion is separated from its future per-spin receipts:
two verified finite charges are not a whole ray.
-/
namespace AdS4CFT3.MellinOddKKSeventhLeadingWard
open Finset
open MellinChargeFactoredPoles (Mono Sheet Roots last pure)
open MellinChargeRayCertificate (c z const factor minus)
open MellinOddKKRayBarnes (head)
open MellinOddKKSixthNewtonBudget (ancestor)
open MellinOddKKSixthSharedDenominator (Fits Layer Good lift sums layer sub)
open MellinOddKKSplitWardPrimary (split)
open MellinOddKKSeventhSpinCandidates (candidate lead)
open MellinOddKKSixthTriangle (table model valuation)
open MellinOddKKTriangularReplay (cell)
open MellinOddKKChargeReadout (spectrum head₀)
noncomputable section

def tower:ℕ→Mono
  | 0=>const 1
  | j+1=>tower j*const ((2*(j:ℚ)+2)/(2*(j:ℚ)+1))*
    (factor (z+c (2*(j:ℚ)))/factor (z+c (2*(j:ℚ))+c 1))
theorem tower_at (p:ℚ) (j:ℕ):(tower j).at p=lead p j:=by
  induction j with
  | zero=>simp [tower,lead]
  | succ j ih=>
    simp only [tower,lead,MellinChargeRayCertificate.mono_mul,MellinChargeRayCertificate.mono_div,
      MellinChargeRayCertificate.const_at,MellinChargeRayCertificate.factor_at,MellinChargeRayCertificate.add_at,
      MellinChargeRayCertificate.c_at,MellinChargeRayCertificate.z_at,ih]

def cutHead:Sheet:=pure (tower 14*head 0 14)
def score:Sheet:=minus (minus (MellinOddKKRayBarnes.source 0 14)
  (MellinChargeRayCertificate.sum (fun j=>ancestor (split 0 j) 0 (2*j) 0 14) 7)) cutHead

theorem local_cell (p:ℚ):cell p (table p) 0 7=cell p (candidate p) 0 7:=by
  have H (j:Fin 7):candidate p 0 j=table p 0 j:=MellinOddKKSeventhSpinCandidates.inherited p (by have:=j.isLt;omega)
  simp only [cell,MellinOddKKTriangularReplay.addTerms_fin,H]
  simp

theorem difference {p:ℚ} (hp:1<p):
    score.value p=(cell p (candidate p) 0 7-candidate p 0 7)*head₀ p 0 14:=by
  have A:=MellinOddKKSixthNewtonBudget.raw 0 7 p
  rw [MellinOddKKUndividedWardScore.numerator model table valuation hp] at A
  have Z:table p 0 7=0:=rfl
  have old:((split 0 7).bare.weight ((split 0 7).leg*head 0 14)).value p=0:=by
    rw [MellinChargeFactoredPoles.weight_val];change (0:ℚ)*_=0;ring
  have HH:cutHead.value p=lead p 14*head₀ p 0 14:=by
    simp only [cutHead,MellinChargeFactoredPoles.pure_val,MellinChargeRayCertificate.mono_mul,
      tower_at,MellinOddKKRayBarnes.head_val]
  have E:score.value p=(MellinOddKKSixthNewtonBudget.score 0 7).value p-cutHead.value p:=by
    simp only [score,MellinOddKKSixthNewtonBudget.score,MellinChargeRayCertificate.minus_val,
      MellinChargeRayCertificate.sum_value,old]
    simp
  rw [E,A,Z,sub_zero,local_cell,HH]
  change _=(cell p (candidate p) 0 7-lead p 14)*head₀ p 0 14
  ring

structure Envelope (D:Roots) (C:ℕ):Prop where
  regular:last D≤1
  bare:Fits D C (MellinOddKKRayBarnes.source 0 14)
  current:Fits D C cutHead
  angular:∀j:Fin 7,Layer D C 0 j 0 14

theorem numerator {D:Roots} {C:ℕ} (H:Envelope D C):Good D C score.value:=by
  change Good D C (fun p=>score.value p)
  simp only [score,MellinChargeRayCertificate.minus_val,MellinChargeRayCertificate.sum_value]
  apply sub _ (lift H.current);apply sub (lift H.bare)
  apply sums;intro j;exact layer (H.angular j)

theorem certify {D:Roots} {C n:ℕ} (H:Envelope D C) (more:C<n)
    (receipts:MellinOddKKHigherRowCertificate.Replays candidate 0 7 n) {p:ℚ} (reg:1<p):
    cell p (candidate p) 0 7=lead p 14:=by
  let T:Sheet:=⟨D,C,1,score.value,numerator H⟩
  have node (i:Fin n):T.value ((i.val:ℚ)+2)=0:=by
    change score.value _=0
    rw [difference (by linarith [Nat.cast_nonneg (α:=ℚ) i.val])]
    have E:=receipts i
    rw [MellinOddKKHigherRowCertificate.trial_exact] at E;push_cast at E
    rw [E,sub_self,zero_mul]
  have E:=MellinChargeRayCertificate.certify T (max_le le_rfl H.regular) n more node p reg
  change score.value p=0 at E
  rw [difference reg] at E
  exact sub_eq_zero.mp ((mul_eq_zero.mp E).resolve_right (MellinOddKKUndividedWardScore.no_head_zero reg 0 14))
/-- At radial depth zero no lower-shell scalar or inward coefficient
is needed: only the seven already measured leading angular weights. -/
theorem measured {p:ℚ} (earlier:∀j:Fin 7,spectrum p 0 j=table p 0 j)
    (actual:cell p (candidate p) 0 7=lead p 14):spectrum p 0 7=lead p 14:=by
  have H (j:Fin 7):spectrum p 0 j=candidate p 0 j:=(earlier j).trans
    (MellinOddKKSeventhSpinCandidates.inherited p (by have:=j.isLt;omega)).symm
  rw [←actual,MellinOddKKChargeReadout.spectrum,cell]
  simp only [MellinOddKKChargeReadout.source_read,MellinOddKKChargeReadout.block_read,
    MellinOddKKChargeReadout.head_read,MellinChargeGermCertificate.Entry.lit_val,
    MellinOddKKTriangularReplay.addTerms_fin,H]
  simp
#print axioms measured
#print axioms certify
end
end AdS4CFT3.MellinOddKKSeventhLeadingWard
