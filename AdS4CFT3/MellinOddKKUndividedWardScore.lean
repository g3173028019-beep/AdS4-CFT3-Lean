import AdS4CFT3.MellinOddKKPolynomialAngularShell
import AdS4CFT3.MellinOddKKHigherRowCertificate
/-!
# An undivided Ward source with primary-weight cancellation

Keep the observed primary on the source side, in its physical
normalization: subtract g[q,J] times the Ward head itself. This avoids
introducing inverse-head poles before charge interpolation. For each
ancestor attach its charge-dependent three-point normalization to the
primary first. Known affine factors then cancel against the primary's
own poles, rather than inflating the degree of a subsequently multiplied
Mack block. Correctness is about the original four-leg source and all
descendant terms, not about the formal rational candidates alone.
-/
namespace AdS4CFT3.MellinOddKKUndividedWardScore
open Finset
open MellinChargeFactoredPoles (Sheet)
open MellinChargeRayCertificate (Affine c const minus times boundary)
open MellinOddKKRayBarnes (A head mag moment fac)
open MellinOddKKHigherRowCertificate (evalTable Replays)
open MellinOddKKTriangularReplay (cell)
open MellinOddKKChargeReadout (source₀ head₀ ward₀ block₀)
local notation "Σₛ" => MellinChargeRayCertificate.sum
noncomputable section

def capped (a:Affine) (J d m r:ℕ) : Sheet :=
  if h : 2*r ≤ J then MellinOddKKPolynomialAngularShell.sheet a J d m r h
  else MellinChargeFactoredPoles.scalar 0

def newtonNode (a:Affine) (J d m:ℕ) : Sheet :=
  Σₛ (fun r=>(capped a J d m r).weight (MellinOddKKRayMack.radial a J d r)) (min d (J/2)+1)
def newtonDiff (a:Affine) (J d k:ℕ) : Sheet :=
  (Σₛ (fun m=>(newtonNode a J d m).weight (const ((-1:ℚ)^m*(k.choose m:ℚ)))) (k+1)).weight (fac k).inv

theorem eval_newton (a:Affine) (J d m:ℕ) (p:ℚ) :
    (newtonNode a J d m).value p = (MellinOddKKRayMack.node a J d m).value p := by
  simp only [newtonNode,MellinOddKKRayMack.node,MellinChargeRayCertificate.sum_value,MellinChargeFactoredPoles.weight_val]
  apply sum_congr rfl;intro r hr
  have small:2*r≤J:=by have H:=mem_range.mp hr;omega
  simp only [capped,dif_pos small,MellinOddKKPolynomialAngularShell.sheet]
theorem eval_diff (a:Affine) (J d k:ℕ) (p:ℚ) :
    (newtonDiff a J d k).value p = (MellinOddKKRayMack.diff a J d k).value p := by
  simp only [newtonDiff,MellinOddKKRayMack.diff,MellinChargeFactoredPoles.weight_val,
    MellinChargeRayCertificate.sum_value,eval_newton]

def ancestor (g:Sheet) (i J d n:ℕ) : Sheet :=
  let a:=A i
  let normalized:=g.weight (head i J*mag a J d)
  times normalized (Σₛ (fun k=>(newtonDiff a J d k).weight (moment (a+c d) n k)) (J+1))

theorem ancestor_value (g:Sheet) (i J d n:ℕ) (p:ℚ) :
    (ancestor g i J d n).value p = g.value p * (MellinOddKKRayMack.block i J d n).value p := by
  simp only [ancestor,MellinOddKKRayMack.block,MellinChargeRayCertificate.times_val,
    MellinChargeFactoredPoles.weight_val,MellinChargeRayCertificate.sum_value,eval_diff]
  ring

def score (g:ℕ→ℕ→Sheet) (q l:ℕ) : Sheet :=
  let rad:=Σₛ (fun i=>Σₛ (fun j=>ancestor (g i j) i (2*j) (q-i) (2*l)) (l+(q-i)+1)) q
  let ang:=Σₛ (fun j=>ancestor (g q j) q (2*j) 0 (2*l)) l
  minus (minus (minus (MellinOddKKRayBarnes.source q (2*l)) rad) ang) ((g q l).weight (head q (2*l)))

theorem ward_pos {p : ℚ} (hp : 1 < p) (J : ℕ) : 0 < ward₀ p J := by
  have z:0<p:=by linarith
  unfold ward₀;positivity [sub_pos.mpr hp]
theorem no_head_zero {p : ℚ} (hp : 1 < p) (q J : ℕ) : head₀ p q J ≠ 0 := by
  have poch (n:ℕ) : 0 < MellinOddKKCompositionQuadrature.poch (1/2) n := by
    induction n with
    | zero=>norm_num [MellinOddKKCompositionQuadrature.poch]
    | succ n ih=>simp only [MellinOddKKCompositionQuadrature.poch];positivity
  have z:=ward_pos hp 0
  have v:=ward_pos (p:=p+2*q) (by linarith [(Nat.cast_nonneg q:0≤(q:ℚ))]) J
  have r:=poch J
  unfold head₀
  positivity

theorem valuation (g:ℕ→ℕ→Sheet) (p:ℚ) (hp:1<p) (q l:ℕ) :
    (score g q l).value p = ((MellinOddKKHigherRowCertificate.eqn g q l).value p) * head₀ p q (2*l) := by
  simp only [score,MellinOddKKHigherRowCertificate.eqn,ancestor_value,MellinChargeRayCertificate.minus_val,
    MellinChargeRayCertificate.sum_value,MellinChargeRayCertificate.times_val,
    MellinChargeFactoredPoles.weight_val,MellinChargeFactoredPoles.Mono.inv_at,MellinOddKKRayBarnes.head_val]
  field_simp [no_head_zero hp q (2*l)]

theorem numerator (G:ℕ→ℕ→Sheet) (g:ℚ→ℕ→ℕ→ℚ) (eq:∀p,evalTable G p=g p)
    {p:ℚ} (hp:1<p) (q l:ℕ) :
    (score G q l).value p=(cell p (g p) q l-g p q l)*head₀ p q (2*l) := by
  rw [valuation _ _ hp,MellinOddKKHigherRowCertificate.pointwise,eq]

theorem certify (G:ℕ→ℕ→Sheet) (g:ℚ→ℕ→ℕ→ℚ) (eq:∀p,evalTable G p=g p) (q l n:ℕ)
    (pole:boundary (score G q l)≤1) (deg:(score G q l).cap<n) (source:Replays g q l n)
    {p:ℚ} (hp:1<p) : cell p (g p) q l=g p q l := by
  have atNode (i:Fin n):(score G q l).value ((i.val:ℚ)+2)=0 := by
    have regular:1<(i.val:ℚ)+2:=by linarith [Nat.cast_nonneg (α:=ℚ) i.val]
    rw [numerator G g eq regular]
    have H:=source i
    rw [MellinOddKKHigherRowCertificate.trial_exact] at H
    push_cast at H
    rw [H,sub_self,zero_mul]
  have Z:=MellinChargeRayCertificate.certify (score G q l) pole n deg atNode p hp
  rw [numerator G g eq hp] at Z
  exact sub_eq_zero.mp ((mul_eq_zero.mp Z).resolve_right (no_head_zero hp q (2*l)))

#print axioms certify
end
end AdS4CFT3.MellinOddKKUndividedWardScore
