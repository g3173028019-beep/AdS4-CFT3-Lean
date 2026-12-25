import AdS4CFT3.MellinOddKKNewtonPhysicalAngular
import AdS4CFT3.MellinOddKKSixthPoleBudget
/-!
# Exact Newton support cutoff for the remaining sixth Ward rows
Filter the physical four-leg source by joint external-charge/node degree
before enclosing its charge poles. An out-of-band Newton moment is
dropped with proof, while an in-band moment spends k units of external
degree. The unmodified original node statements are sufficient to
certify every ensuing variable-charge equality.
-/
namespace AdS4CFT3.MellinOddKKSixthNewtonBudget
open Finset Polynomial
open MellinChargeFactoredPoles (Sheet)
open MellinChargeRayCertificate (Affine times minus c boundary)
open MellinOddKKRayBarnes (A head mag moment fac)
open MellinOddKKRayMack (radial)
open MellinOddKKAngularFactorExtraction (common row)
open MellinOddKKFactoredWardCharge (diff sample)
open MellinOddKKSplitWardPrimary (Primary split)
open MellinOddKKSixthTriangle (model table valuation)
open MellinOddKKNewtonPhysicalAngular (wave)
local notation "Σₛ" => MellinChargeRayCertificate.sum
noncomputable section

def pack (a:Affine) (J d k r:ℕ) (hr:2*r≤J):Sheet where
  den:=0
  cap:=3*J-2*r-2*(J/2)-k
  threshold:=1
  value:=fun p=>(diff a J d k r).eval p
  witness:=by
    obtain ⟨P,B,V⟩:=MellinOddKKNewtonChargeFilter.clear (wave a J d r hr) k
    refine ⟨P,B,fun p _=>?_⟩
    simpa [diff,eval_finsetSum] using V p

theorem kept (a:Affine) (p:ℚ) (J d k r:ℕ) (hr:2*r≤J):
    (pack a J d k r hr).value p=(sample a J d k r).value p:=by
  simp only [pack,sample,dif_pos hr,MellinOddKKFactoredWardCharge.pack]
theorem gone (a:Affine) (p:ℚ) (J d k r:ℕ) (hr:2*r≤J) (high:J-2*r<k):
    (sample a J d k r).value p=0:=by
  have Z:=MellinOddKKNewtonChargeFilter.disappears (wave a J d r hr) high p
  simpa [sample,hr,MellinOddKKFactoredWardCharge.pack,diff,eval_finsetSum] using Z

def atom (g:Primary) (i J d n k r:ℕ):Sheet:=
  if H:2*r≤J ∧ k≤J-2*r then
    (times g.bare (pack (A i) J d k r H.1)).weight
      (head i J*mag (A i) J d*radial (A i) J d r*moment (A i+c d) n k*(fac k).inv*common (A i) J*g.leg)
  else MellinChargeFactoredPoles.scalar 0
def ancestor (g:Primary) (i J d n:ℕ):Sheet:=
  Σₛ (fun k=>Σₛ (fun r=>atom g i J d n k r) (min d (J/2)+1)) (J+1)
theorem ancestor_at (g:Primary) (p:ℚ) (i J d n:ℕ):
    (ancestor g i J d n).value p=(MellinOddKKSixthPoleBudget.ancestor g i J d n).value p:=by
  simp only [ancestor,MellinOddKKSixthPoleBudget.ancestor,MellinChargeRayCertificate.sum_value]
  apply sum_congr rfl;intro k _
  apply sum_congr rfl;intro r hr
  have H:2*r≤J:=by have:=mem_range.mp hr;omega
  by_cases e:k≤J-2*r
  · simp only [atom,dif_pos (And.intro H e),MellinChargeFactoredPoles.weight_val,
      MellinChargeRayCertificate.times_val,kept]
  · have Z := gone (A i) p J d k r H (by omega)
    simp [atom,H,e,MellinChargeFactoredPoles.scalar,Z]

def score (q l:ℕ):Sheet:=
  let R:=Σₛ (fun i=>Σₛ (fun j=>ancestor (split i j) i (2*j) (q-i) (2*l)) (l+(q-i)+1)) q
  let S:=Σₛ (fun j=>ancestor (split q j) q (2*j) 0 (2*l)) l
  let g:=split q l
  minus (minus (minus (MellinOddKKRayBarnes.source q (2*l)) R) S) (g.bare.weight (g.leg*head q (2*l)))
theorem raw (q l:ℕ) (p:ℚ):(score q l).value p=(MellinOddKKUndividedWardScore.score model q l).value p:=by
  rw [←MellinOddKKSixthPoleBudget.original]
  simp only [score,MellinOddKKSixthPoleBudget.score,MellinChargeRayCertificate.minus_val,
    MellinChargeRayCertificate.sum_value,ancestor_at]

theorem certify (q l n:ℕ) (wall:boundary (score q l)≤1) (cap:(score q l).cap<n)
    (samples:MellinOddKKHigherRowCertificate.Replays table q l n) {p:ℚ} (hp:1<p):
    MellinOddKKTriangularReplay.cell p (table p) q l=table p q l :=by
  have eval (x:ℚ) (regular:1<x):(score q l).value x=
      (MellinOddKKTriangularReplay.cell x (table x) q l-table x q l)*MellinOddKKChargeReadout.head₀ x q (2*l):=by
    rw [raw,MellinOddKKUndividedWardScore.numerator model table valuation regular]
  have roots (i:Fin n):(score q l).value ((i.val:ℚ)+2)=0 :=by
    rw [eval _ (by linarith [Nat.cast_nonneg (α:=ℚ) i.val])]
    have H:=samples i
    rw [MellinOddKKHigherRowCertificate.trial_exact] at H;push_cast at H
    rw [H,sub_self,zero_mul]
  have E:=MellinChargeRayCertificate.certify (score q l) wall n cap roots p hp
  rw [eval p hp] at E
  exact sub_eq_zero.mp ((mul_eq_zero.mp E).resolve_right (MellinOddKKUndividedWardScore.no_head_zero hp q (2*l)))
#print axioms certify
end
end AdS4CFT3.MellinOddKKSixthNewtonBudget
