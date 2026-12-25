import AdS4CFT3.MellinOddKKSixthNewtonBudget
/-!
# One analytic denominator for the complete sixth Ward equation

Instead of constructing repeated least common denominators in a large
nested trace, embed every surviving physical angular term directly
in the common meromorphic envelope of its sixth-shell channel.
Containment, multiplicity, threshold and numerator degree are exact
local checks. No product of candidate primary answers is assumed zero.
-/
namespace AdS4CFT3.MellinOddKKSixthSharedDenominator
open Finset Polynomial
open MellinChargeFactoredPoles (Sheet Roots on factors last)
open MellinOddKKSixthNewtonBudget (atom ancestor score)
open MellinOddKKSplitWardPrimary (split)
open MellinOddKKSixthTriangle (table model valuation)
open MellinOddKKRayBarnes (head)
noncomputable section

def Fits (D:Roots) (C:ℕ) (s:Sheet):Prop:=
  s.threshold≤1 ∧ s.den≤D ∧ s.cap+(D-s.den).card≤C
instance (D:Roots) (C:ℕ) (s:Sheet):Decidable (Fits D C s):=inferInstanceAs (Decidable (_ ∧ _ ∧ _))

def Good (D:Roots) (C:ℕ) (f:ℚ→ℚ):Prop:=
  ∃P:ℚ[X],P.natDegree≤C ∧ ∀p,1<p→P.eval p=f p*on D p

theorem lift {D:Roots} {C:ℕ} {s:Sheet} (fit:Fits D C s):Good D C s.value:=by
  obtain ⟨wall,inc,cap⟩:=fit
  obtain ⟨P,B,E⟩:=s.witness
  refine ⟨P*factors (D-s.den),(natDegree_mul_le ..).trans
    ((Nat.add_le_add B (MellinChargeFactoredPoles.degree _)).trans cap),?_⟩
  intro p hp
  rw [eval_mul,E _ (wall.trans_lt hp),MellinChargeFactoredPoles.evaluate,mul_assoc,
    ←MellinChargeFactoredPoles.on_add,add_comm s.den,tsub_add_cancel_of_le inc]

theorem plus {D:Roots} {C:ℕ} {f g:ℚ→ℚ} (x:Good D C f) (y:Good D C g):
    Good D C (fun p=>f p+g p):=by
  obtain ⟨P,B,E⟩:=x;obtain ⟨Q,F,G⟩:=y
  exact ⟨P+Q,(natDegree_add_le ..).trans (max_le B F),fun p hp=>by rw [eval_add,E _ hp,G _ hp,add_mul]⟩
theorem sub {D:Roots} {C:ℕ} {f g:ℚ→ℚ} (x:Good D C f) (y:Good D C g):
    Good D C (fun p=>f p-g p):=by
  obtain ⟨P,B,E⟩:=x;obtain ⟨Q,F,G⟩:=y
  exact ⟨P-Q,(natDegree_sub_le ..).trans (max_le B F),fun p hp=>by rw [eval_sub,E _ hp,G _ hp,sub_mul]⟩
theorem sums {D:Roots} {C:ℕ} (n:ℕ) (f:ℕ→ℚ→ℚ) (H:∀i:Fin n,Good D C (f i)):
    Good D C (fun p=>∑i ∈ range n,f i p):=by
  induction n with
  | zero=>refine ⟨0,by simp,by simp⟩
  | succ n ih=>
    simp_rw [sum_range_succ]
    exact plus (ih (fun i=>H i.castSucc)) (H (Fin.last n))

def Layer (D:Roots) (C i j d n:ℕ):Prop:=
  ∀k:Fin (2*j+1),∀r:Fin (min d (2*j/2)+1),Fits D C (atom (split i j) i (2*j) d n k r)
instance (D:Roots) (C i j d n:ℕ):Decidable (Layer D C i j d n):=
  inferInstanceAs (Decidable (∀_k:Fin _,∀_r:Fin _,Fits _ _ _))
theorem layer {D:Roots} {C i j d n:ℕ} (H:Layer D C i j d n):
    Good D C (ancestor (split i j) i (2*j) d n).value:=by
  change Good D C (fun p=>(ancestor (split i j) i (2*j) d n).value p)
  simp only [ancestor,MellinChargeRayCertificate.sum_value]
  apply sums;intro k;apply sums;intro r;exact lift (H k r)

structure Envelope (D:Roots) (C q l:ℕ):Prop where
  regular:last D≤1
  boundaryFits:Fits D C (MellinOddKKRayBarnes.source q (2*l))
  headFits:Fits D C ((split q l).bare.weight ((split q l).leg*head q (2*l)))
  radial:∀i:Fin q,∀j:Fin (l+(q-i.val)+1),Layer D C i j (q-i) (2*l)
  angular:∀j:Fin l,Layer D C q j 0 (2*l)

theorem numerator {D:Roots} {C q l:ℕ} (E:Envelope D C q l):Good D C (score q l).value:=by
  change Good D C (fun p=>(score q l).value p)
  simp only [score,MellinChargeRayCertificate.minus_val,MellinChargeRayCertificate.sum_value]
  apply sub _ (lift E.headFits);apply sub
  · apply sub (lift E.boundaryFits)
    apply sums;intro i;apply sums;intro j;exact layer (E.radial i j)
  · apply sums;intro j;exact layer (E.angular j)

theorem certify {D:Roots} {C q l n:ℕ} (E:Envelope D C q l) (enough:C<n)
    (data:MellinOddKKHigherRowCertificate.Replays table q l n) {p:ℚ} (hp:1<p):
    MellinOddKKTriangularReplay.cell p (table p) q l=table p q l:=by
  let T:Sheet:=⟨D,C,1,(score q l).value,numerator E⟩
  have equation (x:ℚ) (hx:1<x):T.value x=
      (MellinOddKKTriangularReplay.cell x (table x) q l-table x q l)*MellinOddKKChargeReadout.head₀ x q (2*l):=by
    change (score q l).value x=_
    rw [MellinOddKKSixthNewtonBudget.raw,MellinOddKKUndividedWardScore.numerator model table valuation hx]
  have ev (i:Fin n):T.value ((i.val:ℚ)+2)=0:=by
    rw [equation _ (by linarith [Nat.cast_nonneg (α:=ℚ) i.val])]
    have H:=data i
    rw [MellinOddKKHigherRowCertificate.trial_exact] at H;push_cast at H
    rw [H,sub_self,zero_mul]
  have B:MellinChargeRayCertificate.boundary T≤1:=max_le le_rfl E.regular
  have Z:=MellinChargeRayCertificate.certify T B n enough ev p hp
  rw [equation p hp] at Z
  exact sub_eq_zero.mp ((mul_eq_zero.mp Z).resolve_right (MellinOddKKUndividedWardScore.no_head_zero hp q (2*l)))
#print axioms certify
end
end AdS4CFT3.MellinOddKKSixthSharedDenominator
