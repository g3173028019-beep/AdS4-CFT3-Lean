import AdS4CFT3.MellinOddKKFactoredWardCharge
import AdS4CFT3.MellinOddKKSplitWardPrimary
/-!
# Production charge budget for the remaining sixth-diagonal cells
Combine all known linear factors, including the primaries' own zeros,
before assigning any pole multiplicity. The degree certificate below
takes the original physical node propositions; already checked points
survive unchanged under the improved interpolation bound.
-/
namespace AdS4CFT3.MellinOddKKSixthPoleBudget
open Finset
open MellinChargeFactoredPoles (Sheet)
open MellinChargeRayCertificate (times minus c boundary)
open MellinOddKKRayBarnes (A head mag moment fac)
open MellinOddKKRayMack (radial)
open MellinOddKKAngularFactorExtraction (common)
open MellinOddKKFactoredWardCharge (sample)
open MellinOddKKSplitWardPrimary (Primary split)
open MellinOddKKSixthTriangle (model table valuation)
local notation "Σₛ" => MellinChargeRayCertificate.sum
noncomputable section

def ancestor (g:Primary) (i J d n:ℕ):Sheet:=
  let a:=A i
  Σₛ (fun k=>Σₛ (fun r=>(times g.bare (sample a J d k r)).weight
    (head i J*mag a J d*radial a J d r*moment (a+c d) n k*(fac k).inv*common a J*g.leg))
    (min d (J/2)+1)) (J+1)

theorem ancestor_at (g:Primary) (p:ℚ) (i J d n:ℕ):
    (ancestor g i J d n).value p=g.sheet.value p*(MellinOddKKRayMack.block i J d n).value p:=by
  rw [←MellinOddKKFusedWardSource.ancestor_at,←MellinOddKKFactoredWardCharge.ancestor_val]
  simp only [ancestor,MellinOddKKFactoredWardCharge.ancestor,MellinChargeRayCertificate.sum_value,
    MellinChargeFactoredPoles.weight_val,MellinChargeRayCertificate.times_val,MellinChargeRayCertificate.mono_mul,
    Primary.sheet]
  apply sum_congr rfl;intro k _
  apply sum_congr rfl;intro r _
  ring

def score (q l:ℕ):Sheet:=
  let R:=Σₛ (fun i=>Σₛ (fun j=>ancestor (split i j) i (2*j) (q-i) (2*l)) (l+(q-i)+1)) q
  let S:=Σₛ (fun j=>ancestor (split q j) q (2*j) 0 (2*l)) l
  let g:=split q l
  minus (minus (minus (MellinOddKKRayBarnes.source q (2*l)) R) S) (g.bare.weight (g.leg*head q (2*l)))

theorem original (q l:ℕ) (p:ℚ):(score q l).value p=(MellinOddKKUndividedWardScore.score model q l).value p :=by
  simp only [score,MellinOddKKUndividedWardScore.score,MellinChargeRayCertificate.minus_val,
    MellinChargeRayCertificate.sum_value,ancestor_at,MellinOddKKUndividedWardScore.ancestor_value,
    MellinOddKKSplitWardPrimary.model_value,MellinChargeFactoredPoles.weight_val,MellinChargeRayCertificate.mono_mul]
  rw [←MellinOddKKSplitWardPrimary.model_value p q l]
  simp only [Primary.sheet,MellinChargeFactoredPoles.weight_val];ring

theorem certify (q l n:ℕ) (wall:boundary (score q l)≤1) (cap:(score q l).cap<n)
    (samples:MellinOddKKHigherRowCertificate.Replays table q l n) {p:ℚ} (hp:1<p):
    MellinOddKKTriangularReplay.cell p (table p) q l=table p q l :=by
  have eval (x:ℚ) (regular:1<x):(score q l).value x=
      (MellinOddKKTriangularReplay.cell x (table x) q l-table x q l)*MellinOddKKChargeReadout.head₀ x q (2*l):=by
    rw [original,MellinOddKKUndividedWardScore.numerator model table valuation regular]
  have roots (i:Fin n):(score q l).value ((i.val:ℚ)+2)=0 :=by
    rw [eval _ (by linarith [Nat.cast_nonneg (α:=ℚ) i.val])]
    have H:=samples i
    rw [MellinOddKKHigherRowCertificate.trial_exact] at H
    push_cast at H
    rw [H,sub_self,zero_mul]
  have E:=MellinChargeRayCertificate.certify (score q l) wall n cap roots p hp
  rw [eval p hp] at E
  exact sub_eq_zero.mp ((mul_eq_zero.mp E).resolve_right (MellinOddKKUndividedWardScore.no_head_zero hp q (2*l)))
#print axioms certify
end
end AdS4CFT3.MellinOddKKSixthPoleBudget
