import AdS4CFT3.MellinOddKKUndividedWardScore
/-!
# Fusing the exact KK factors before certifying a physical Ward row

At fixed Newton order k and Mack trace number r, the radial,
Barnes-moment, leading-head and propagator factors are all independent
of the Newton abscissa m. Combine them *before* computing the pole
multiplicities of an ancestor. This retains cancellations between
factors that used to lie on opposite sides of a projection sum. The
source is still the full four-leg charge polynomial.
-/
namespace AdS4CFT3.MellinOddKKFusedWardSource
open Finset Polynomial
open MellinChargeFactoredPoles (Sheet)
open MellinChargeRayCertificate (Affine c times minus)
open MellinOddKKRayBarnes (A head mag moment fac)
open MellinOddKKRayMack (angularSum radial)
open MellinOddKKPolynomialAngularShell (poly evaluated degree)
local notation "Σₛ" => MellinChargeRayCertificate.sum
noncomputable section

def sign (k m:ℕ):ℚ:=(-1:ℚ)^m*(k.choose m:ℚ)
def slice (a:Affine) (J d k r:ℕ) (hr:2*r≤J):Sheet where
  den:=0
  cap:=3*J-2*r
  threshold:=1
  value:=fun p=>∑m ∈ range (k+1),sign k m*(angularSum a J d m r).value p
  witness:=by
    refine ⟨∑m ∈ range (k+1),C (sign k m)*poly a J d m r,?_,?_⟩
    · apply natDegree_sum_le_of_forall_le;intro i _
      exact (natDegree_C_mul_le ..).trans (degree a J d i r hr)
    · intro p _;simp [eval_finsetSum,evaluated]

def sample (a:Affine) (J d k r:ℕ):Sheet:=
  if h:2*r≤J then slice a J d k r h else MellinChargeFactoredPoles.scalar 0

theorem sample_at (a:Affine) (p:ℚ) (J d k r:ℕ) (hr:2*r≤J):
    (sample a J d k r).value p=∑m ∈ range (k+1),sign k m*(angularSum a J d m r).value p :=by
  simp only [sample,dif_pos hr,slice]

theorem differences (a:Affine) (p:ℚ) (J d k:ℕ):
    (MellinOddKKRayMack.diff a J d k).value p=
    (∑r ∈ range (min d (J/2)+1),(sample a J d k r).value p*(radial a J d r).at p)*(fac k).inv.at p :=by
  simp only [MellinOddKKRayMack.diff,MellinOddKKRayMack.node,MellinChargeFactoredPoles.weight_val,
    MellinChargeRayCertificate.sum_value,MellinChargeRayCertificate.const_at]
  congr 1
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply sum_congr rfl;intro r hr
  rw [sample_at _ _ _ _ _ _ (by have:=mem_range.mp hr;omega),Finset.sum_mul]
  apply sum_congr rfl;intro m _
  unfold sign;ring

def ancestor (g:Sheet) (i J d n:ℕ):Sheet:=
  let a:=A i
  Σₛ (fun k=>Σₛ (fun r=>(times g (sample a J d k r)).weight
    (head i J*mag a J d*radial a J d r*moment (a+c d) n k*(fac k).inv))
    (min d (J/2)+1)) (J+1)

theorem ancestor_at (g:Sheet) (p:ℚ) (i J d n:ℕ):
    (ancestor g i J d n).value p=g.value p*(MellinOddKKRayMack.block i J d n).value p :=by
  simp only [ancestor,MellinOddKKRayMack.block,MellinChargeRayCertificate.sum_value,
    MellinChargeFactoredPoles.weight_val,MellinChargeRayCertificate.times_val,
    MellinChargeRayCertificate.mono_mul,differences]
  simp_rw [Finset.sum_mul,Finset.mul_sum]
  apply sum_congr rfl;intro k _
  apply sum_congr rfl;intro r _
  ring

def score (g:ℕ→ℕ→Sheet) (q l:ℕ):Sheet:=
  let R:=Σₛ (fun i=>Σₛ (fun j=>ancestor (g i j) i (2*j) (q-i) (2*l)) (l+(q-i)+1)) q
  let S:=Σₛ (fun j=>ancestor (g q j) q (2*j) 0 (2*l)) l
  minus (minus (minus (MellinOddKKRayBarnes.source q (2*l)) R) S) ((g q l).weight (head q (2*l)))

theorem original (g:ℕ→ℕ→Sheet) (p:ℚ) (q l:ℕ):
    (score g q l).value p=(MellinOddKKUndividedWardScore.score g q l).value p :=by
  simp only [score,MellinOddKKUndividedWardScore.score,MellinChargeRayCertificate.minus_val,
    MellinChargeRayCertificate.sum_value,ancestor_at,MellinOddKKUndividedWardScore.ancestor_value]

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
end AdS4CFT3.MellinOddKKFusedWardSource
