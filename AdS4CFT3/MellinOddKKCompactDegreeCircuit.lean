import AdS4CFT3.MellinOddKKPolynomialAngularShell
import AdS4CFT3.MellinOddKKFifthPrefixGeometry
/-!
# Angular-independent degree pass for the full higher-twist CFT equation

Use the polynomial-shell theorem only for degree/pole metadata. The
value retained in every block, finite Newton projection and descendant
residual is exactly the original charge-dependent CFT value. This
separates two expensive operations: dimensional bookkeeping does not
enumerate four angular legs, and exact numerical residues still do.
-/
namespace AdS4CFT3.MellinOddKKCompactDegreeCircuit
open Finset
open MellinChargeFactoredPoles (Sheet)
open MellinChargeRayCertificate (Affine c const times minus boundary)
open MellinOddKKRayBarnes (fac head mag moment A)
open MellinOddKKHigherRowCertificate (evalTable Replays eqn)
open MellinOddKKTriangularReplay (cell)
local notation "Σₛ" => MellinChargeRayCertificate.sum
noncomputable section

def shell (a:Affine) (J d m r:ℕ):Sheet:=
  if hr:2*r≤J then MellinOddKKPolynomialAngularShell.sheet a J d m r hr
  else MellinChargeFactoredPoles.scalar 0

theorem shell_value (a:Affine) (J d m r:ℕ) (hr:2*r≤J) (p:ℚ):
    (shell a J d m r).value p=(MellinOddKKRayMack.angularSum a J d m r).value p:=by
  unfold shell;rw [dif_pos hr];rfl

def node (a:Affine) (J d m:ℕ):Sheet:=
  Σₛ (fun r=>(shell a J d m r).weight (MellinOddKKRayMack.radial a J d r)) (min d (J/2)+1)
def diff (a:Affine) (J d k:ℕ):Sheet:=
  (Σₛ (fun m=>(node a J d m).weight (const ((-1:ℚ)^m*(k.choose m:ℚ)))) (k+1)).weight (fac k).inv
def block (i J d n:ℕ):Sheet:=
  let a:=A i
  (Σₛ (fun k=>(diff a J d k).weight (moment (a+c d) n k)) (J+1)).weight (head i J*mag a J d)

theorem node_value (a:Affine) (J d m:ℕ) (p:ℚ):
    (node a J d m).value p=(MellinOddKKRayMack.node a J d m).value p:=by
  simp only [node,MellinOddKKRayMack.node,MellinChargeRayCertificate.sum_value,MellinChargeFactoredPoles.weight_val]
  apply sum_congr rfl;intro r hr
  rw [shell_value a J d m r (by have:=mem_range.mp hr;omega)]

theorem diff_value (a:Affine) (J d k:ℕ) (p:ℚ):
    (diff a J d k).value p=(MellinOddKKRayMack.diff a J d k).value p:=by
  simp only [diff,MellinOddKKRayMack.diff,MellinChargeFactoredPoles.weight_val,MellinChargeRayCertificate.sum_value,node_value]

theorem block_value (i J d n:ℕ) (p:ℚ):
    (block i J d n).value p=(MellinOddKKRayMack.block i J d n).value p:=by
  simp only [block,MellinOddKKRayMack.block,MellinChargeFactoredPoles.weight_val,MellinChargeRayCertificate.sum_value,diff_value]

def residual (g:ℕ→ℕ→Sheet) (q l:ℕ):Sheet:=
  let rad:=Σₛ (fun i=>Σₛ (fun j=>times (g i j) (block i (2*j) (q-i) (2*l)))
    (l+(q-i)+1)) q
  let ang:=Σₛ (fun j=>times (g q j) (block q (2*j) 0 (2*l))) l
  minus (((minus (minus (MellinOddKKRayBarnes.source q (2*l)) rad) ang)).weight (head q (2*l)).inv) (g q l)

theorem residual_value (g:ℕ→ℕ→Sheet) (p:ℚ) (q l:ℕ):
    (residual g q l).value p=(eqn g q l).value p:=by
  simp only [residual,eqn,MellinChargeRayCertificate.minus_val,MellinChargeFactoredPoles.weight_val,
    MellinChargeRayCertificate.times_val,MellinChargeRayCertificate.sum_value,block_value]

theorem certified (G:ℕ→ℕ→Sheet) (g:ℚ→ℕ→ℕ→ℚ) (equal:∀p,evalTable G p=g p)
    (q l n:ℕ) (reg:boundary (residual G q l)≤1) (bound:(residual G q l).cap<n)
    (checked:Replays g q l n) {p:ℚ} (hp:1<p):cell p (g p) q l=g p q l := by
  have point (x:ℚ):(residual G q l).value x=cell x (g x) q l-g x q l:=by
    rw [residual_value,MellinOddKKHigherRowCertificate.pointwise,equal]
  have H:=MellinChargeRayCertificate.certify (residual G q l) reg n bound (fun i=>by
    rw [point];have e:=checked i;rw [MellinOddKKHigherRowCertificate.trial_exact] at e
    push_cast at e;exact sub_eq_zero.mpr e) p hp
  rw [point] at H;exact sub_eq_zero.mp H

#print axioms certified
end
end AdS4CFT3.MellinOddKKCompactDegreeCircuit
