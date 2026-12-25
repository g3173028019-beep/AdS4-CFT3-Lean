import AdS4CFT3.MellinOddKKResolvedMixingInvariants
/-!
# A physical ninth-entry test of two separated exchange components

Take the first three radial levels and spins J=0,2,4. Divide out the
first row and column, so that both become one. If the weighted
primaries were a sum of two separable radial/spin couplings, the lower
right entry would be forced by the eight others. The actual normalized
Mellin data give an exact nonzero discrepancy with the finite signs
already found. After multiplying it by p² the limit is 8/715.
This is an explicit reconstruction test rather than inferring failure
of a two-component ansatz from an unnormalized small determinant.
-/
namespace AdS4CFT3.MellinOddKKTwoComponentClosure
open Real Filter
open scoped Topology
open MellinOddKKResolvedMixingInvariants (weighted_positive resolved_rectangle regular invariant
  resolved_rank signed_tower mixed_square determinant_limit)
open MellinOddKKPhysicalBlockRecovery (Expansion)
open MellinOddKKLargeChargePlaquette (square corr)
open MellinOddKKLargeChargeObservables (charge charge_positive inverse_charge)
open MellinOddKKChargeValuation (oddCharge)
noncomputable section

def pivot (g:ℕ→ℕ→ℝ) (i j:ℕ):ℝ:=g i j*g 0 0/(g i 0*g 0 j)
def predicted (g:ℕ→ℕ→ℝ):ℝ:=1+(pivot g 2 1-1)*(pivot g 1 2-1)/(pivot g 1 1-1)
def missed (g:ℕ→ℕ→ℝ):ℝ:=pivot g 2 2-predicted g

theorem no_two_components {b:ℕ} {g:ℕ→ℕ→ℝ} (H:Expansion (oddCharge b) g)
    (A:Matrix (Fin 3) (Fin 2) ℝ) (B:Matrix (Fin 2) (Fin 3) ℝ):
    MellinOddKKThirdRankLimit.block g≠A*B := by
  intro e
  have r:=resolved_rank b H
  rw [e] at r
  have bound: (A*B).rank≤2:=(Matrix.rank_mul_le_left A B).trans (by
    simpa only [Fintype.card_fin] using Matrix.rank_le_card_width A)
  omega

theorem pivot_pos {p:ℚ} (hp:1<p) {g:ℕ→ℕ→ℝ} (H:Expansion p g) {i j:ℕ} (inRange:i+j≤4):
    0<pivot g i j:=by
  unfold pivot;exact div_pos (mul_pos (weighted_positive hp H inRange) (weighted_positive hp H (by decide)))
    (mul_pos (weighted_positive hp H (by omega)) (weighted_positive hp H (by omega)))

theorem pivot_strict {p:ℚ} (hp:1<p) {g:ℕ→ℕ→ℝ} (H:Expansion p g):1<pivot g 1 1:=by
  have e:=resolved_rectangle hp H (show 0<1 by decide) (show 0<1 by decide) (by decide)
  apply (one_lt_div (mul_pos (weighted_positive hp H (by decide)) (weighted_positive hp H (by decide)))).2
  linarith only [e]

theorem determinant_identity {p:ℚ} (hp:1<p) {g:ℕ→ℕ→ℝ} (H:Expansion p g) :
    invariant g*pivot g 1 1*pivot g 2 2=
      (pivot g 1 1-1)*(pivot g 2 2-1)-(pivot g 2 1-1)*(pivot g 1 2-1) := by
  have z (i j:ℕ) (d:i+j≤4):g i j≠0:=(weighted_positive hp H d).ne'
  unfold invariant MellinOddKKThirdRankLimit.realDet
  rw [Matrix.det_fin_three];unfold MellinOddKKThirdRankLimit.block pivot
  norm_num only [Fin.val_zero,Fin.val_one,show ((2:Fin 3):ℕ)=2 by decide] 
  field_simp [z 0 0 (by decide),z 1 0 (by decide),z 2 0 (by decide),z 0 1 (by decide),
    z 0 2 (by decide),z 1 1 (by decide),z 2 2 (by decide)]
  ring

theorem measured_miss {p:ℚ} (hp:1<p) {g:ℕ→ℕ→ℝ} (H:Expansion p g):
    missed g=invariant g*pivot g 1 1*pivot g 2 2/(pivot g 1 1-1) := by
  have nz:0<pivot g 1 1-1:=sub_pos.mpr (pivot_strict hp H)
  rw [determinant_identity hp H]
  unfold missed predicted;field_simp [nz.ne'];ring

theorem factor_positive {p:ℚ} (hp:1<p) {g:ℕ→ℕ→ℝ} (H:Expansion p g):
    0<pivot g 1 1*pivot g 2 2/(pivot g 1 1-1) :=
  div_pos (mul_pos (pivot_pos hp H (by decide)) (pivot_pos hp H (by decide))) (sub_pos.mpr (pivot_strict hp H))

theorem signs (b:ℕ) {g:ℕ→ℕ→ℝ} (H:Expansion (oddCharge b) g):
    (b≤14→0<missed g) ∧ (15≤b→b≤322→missed g<0) ∧ (323≤b→0<missed g) := by
  have e:missed g=invariant g*(pivot g 1 1*pivot g 2 2/(pivot g 1 1-1)):=by rw [measured_miss (regular b) H];ring
  obtain ⟨l,m,h⟩:=signed_tower b H
  have p:=factor_positive (regular b) H
  rw [e];exact ⟨fun u=>mul_pos (l u) p,fun a u=>mul_neg_of_neg_of_pos (m a u) p,fun a=>mul_pos (h a) p⟩

theorem telescope {p:ℚ} (hp:1<p) {g:ℕ→ℕ→ℝ} (H:Expansion p g):
    pivot g 2 2=square g 0 0*square g 0 1*square g 1 0*square g 1 1 := by
  have z (i j:ℕ) (d:i+j≤4):g i j≠0:=(weighted_positive hp H d).ne'
  norm_num [pivot,square]
  field_simp [z 0 1 (by decide),z 0 2 (by decide),z 1 0 (by decide),z 2 0 (by decide),
    z 1 1 (by decide),z 2 1 (by decide),z 1 2 (by decide)]
  <;> ring

theorem square_limit {q l:ℕ} (d:q+l≤2) {G:ℕ→ℕ→ℕ→ℝ} (H:∀b,Expansion (oddCharge b) (G b)):
    Tendsto (fun b=>square (G b) q l) atTop (𝓝 1) := by
  have small:=(inverse_charge.mono_right nhdsWithin_le_nhds).mul (mixed_square d H)
  have e (b:ℕ):(charge b)⁻¹*(charge b*(square (G b) q l-1))=square (G b) q l-1:=by
    rw [←mul_assoc,inv_mul_cancel₀ (charge_positive b).ne',one_mul]
  have t:Tendsto (fun b=>square (G b) q l-1) atTop (𝓝 0):=by simpa only [e,zero_mul] using small
  simpa only [sub_add_cancel,zero_add] using t.add_const (1:ℝ)

theorem second_order {G:ℕ→ℕ→ℕ→ℝ} (H:∀b,Expansion (oddCharge b) (G b)):
    Tendsto (fun b=>charge b^2*missed (G b)) atTop (𝓝 (8/715)) := by
  have A:Tendsto (fun b=>pivot (G b) 1 1) atTop (𝓝 1):=square_limit (q:=0) (l:=0) (by decide) H
  have D:Tendsto (fun b=>pivot (G b) 2 2) atTop (𝓝 1):=by
    have T:=((square_limit (q:=0) (l:=0) (by decide) H).mul (square_limit (q:=0) (l:=1) (by decide) H)).mul
      (square_limit (q:=1) (l:=0) (by decide) H)
    have t:=T.mul (square_limit (q:=1) (l:=1) (by decide) H)
    simpa only [telescope (regular _) (H _),one_mul] using t
  have L:Tendsto (fun b=>charge b*(pivot (G b) 1 1-1)) atTop (𝓝 (2/21)):=by
    simpa only [square,pivot,Nat.zero_add,show corr 0=2/21 by norm_num [corr]] using mixed_square (q:=0) (l:=0) (by decide) H
  have c:=(((determinant_limit H).mul A).mul D).div L (by norm_num)
  have e (b:ℕ):charge b^2*missed (G b)=
      ((charge b^3*invariant (G b))*pivot (G b) 1 1*pivot (G b) 2 2)/(charge b*(pivot (G b) 1 1-1)):=by
    rw [measured_miss (regular b) (H b)];field_simp [(charge_positive b).ne']
  rw [show (8/715:ℝ)=((16/15015)*1*1)/(2/21) by norm_num]
  exact c.congr' (.of_forall (fun b=>(e b).symm))

#print axioms second_order
#print axioms no_two_components
end
end AdS4CFT3.MellinOddKKTwoComponentClosure
