import AdS4CFT3.MellinOddKKAngularFactorExtraction
/-!
# Low-degree interpolation of the physical, fully fused four-leg equation

The two angular strings common to all Newton abscissas are applied
at the same time as the propagator denominators. The remaining angular
sheet has a certified lower degree; no division by the common factor
occurs in reconstructing the original Ward equation.
-/
namespace AdS4CFT3.MellinOddKKFactoredWardCharge
open Finset Polynomial
open MellinChargeFactoredPoles (Sheet)
open MellinChargeRayCertificate (Affine c times minus)
open MellinOddKKRayBarnes (A head mag moment fac)
open MellinOddKKRayMack (radial)
open MellinOddKKAngularFactorExtraction (row common multiplicity row_degree common_value)
open MellinOddKKFusedWardSource (sign)
local notation "Σₛ" => MellinChargeRayCertificate.sum
noncomputable section

def diff (a:Affine) (J d k r:ℕ):ℚ[X]:=∑m ∈ range (k+1),C (sign k m)*row a J d m r
def pack (a:Affine) (J d k r:ℕ) (hr:2*r≤J):Sheet where
  den:=0
  cap:=3*J-2*r-2*(J/2)
  threshold:=1
  value:=fun p=>(diff a J d k r).eval p
  witness:=by
    refine ⟨diff a J d k r,?_,by intro p _;simp⟩
    apply natDegree_sum_le_of_forall_le;intro m _
    exact (natDegree_C_mul_le ..).trans (row_degree a J d m r hr)

def sample (a:Affine) (J d k r:ℕ):Sheet:=
  if h:2*r≤J then pack a J d k r h else MellinChargeFactoredPoles.scalar 0
theorem reconstruct (a:Affine) (p:ℚ) (J d k r:ℕ) (hr:2*r≤J):
    (MellinOddKKFusedWardSource.sample a J d k r).value p=
    (sample a J d k r).value p*(common a J).at p :=by
  rw [MellinOddKKFusedWardSource.sample_at _ _ _ _ _ _ hr]
  simp only [sample,dif_pos hr,pack,diff,eval_finsetSum,eval_mul,eval_C,Finset.sum_mul]
  apply sum_congr rfl;intro m _
  rw [←MellinOddKKPolynomialAngularShell.evaluated,multiplicity _ _ _ _ _ hr,
    eval_mul,common_value];ring

def ancestor (g:Sheet) (i J d n:ℕ):Sheet:=
  let a:=A i
  Σₛ (fun k=>Σₛ (fun r=>(times g (sample a J d k r)).weight
    (head i J*mag a J d*radial a J d r*moment (a+c d) n k*(fac k).inv*common a J))
    (min d (J/2)+1)) (J+1)
theorem ancestor_val (g:Sheet) (p:ℚ) (i J d n:ℕ):
    (ancestor g i J d n).value p=(MellinOddKKFusedWardSource.ancestor g i J d n).value p:=by
  simp only [ancestor,MellinOddKKFusedWardSource.ancestor,MellinChargeRayCertificate.sum_value,
    MellinChargeFactoredPoles.weight_val,MellinChargeRayCertificate.times_val,MellinChargeRayCertificate.mono_mul]
  apply sum_congr rfl;intro k _
  apply sum_congr rfl;intro r hr
  rw [reconstruct _ _ _ _ _ _ (by have:=mem_range.mp hr;omega)]
  ring

def score (g:ℕ→ℕ→Sheet) (q l:ℕ):Sheet:=
  let R:=Σₛ (fun i=>Σₛ (fun j=>ancestor (g i j) i (2*j) (q-i) (2*l)) (l+(q-i)+1)) q
  let S:=Σₛ (fun j=>ancestor (g q j) q (2*j) 0 (2*l)) l
  minus (minus (minus (MellinOddKKRayBarnes.source q (2*l)) R) S) ((g q l).weight (head q (2*l)))
theorem original (g:ℕ→ℕ→Sheet) (p:ℚ) (q l:ℕ):
    (score g q l).value p=(MellinOddKKUndividedWardScore.score g q l).value p :=by
  rw [←MellinOddKKFusedWardSource.original]
  simp only [score,MellinOddKKFusedWardSource.score,MellinChargeRayCertificate.minus_val,
    MellinChargeRayCertificate.sum_value,ancestor_val]

theorem certify (G:ℕ→ℕ→Sheet) (g:ℚ→ℕ→ℕ→ℚ)
    (eq:∀p,MellinOddKKHigherRowCertificate.evalTable G p=g p) (q l n:ℕ)
    (wall:MellinChargeRayCertificate.boundary (score G q l)≤1) (deg:(score G q l).cap<n)
    (samples:MellinOddKKHigherRowCertificate.Replays g q l n) {p:ℚ} (hp:1<p):
    MellinOddKKTriangularReplay.cell p (g p) q l=g p q l :=by
  have atNode (i:Fin n):(score G q l).value ((i.val:ℚ)+2)=0 := by
    have regular:1<(i.val:ℚ)+2:=by linarith [Nat.cast_nonneg (α:=ℚ) i.val]
    rw [original,MellinOddKKUndividedWardScore.numerator G g eq regular]
    have A:=samples i
    rw [MellinOddKKHigherRowCertificate.trial_exact] at A
    push_cast at A
    rw [A,sub_self,zero_mul]
  have Q:=MellinChargeRayCertificate.certify (score G q l) wall n deg atNode p hp
  rw [original,MellinOddKKUndividedWardScore.numerator G g eq hp] at Q
  exact sub_eq_zero.mp ((mul_eq_zero.mp Q).resolve_right (MellinOddKKUndividedWardScore.no_head_zero hp q (2*l)))

#print axioms certify
end
end AdS4CFT3.MellinOddKKFactoredWardCharge
