import AdS4CFT3.MellinOddKKIntegratedMackParity
import AdS4CFT3.MellinOddKKRegularDescendantBand
import AdS4CFT3.MellinOddKKAllSpinPhysicalLeadingColumn
import AdS4CFT3.MellinOddKKFiniteHeightPhysicalInverse
/-!
# The complete crossing-symmetric physical Ward window

For a fixed radial order q and maximum even Taylor order 2l, the
current Ward source only needs ancestors i≤q, j≤l+q−i. This exact
finite window includes the current primary on its diagonal. At
every smaller *even* order the larger window reduces to the
original recursion, using the proved spin-band zero; crossing
then fixes all intervening odd Taylor orders. No extra odd-spin
CFT data or finite-angular approximation is imposed.
-/
namespace AdS4CFT3.MellinOddKKFiniteWardWindow
open Finset
open MellinOddKKChargeReadout (spectrum a₀ head₀ ward₀ block₀ source₀)
open MellinOddKKRegularDescendantBand (absent)
open MellinOddKKPrimaryAngularNormalization (positive)
open MellinOddKKLeadingBarnesSource (reflect)
open MellinOddKKIntegratedMackParity (ancestor scalar_reflect)
open MellinOddKKIntegerReplay (block_exact)
open MellinOddKKCompositionQuadrature (prune)
noncomputable section

def window (p:ℚ) (q l n:ℕ):ℚ:=
  ∑i∈range (q+1),∑j∈range (l+(q-i)+1),
    spectrum p i j*block₀ p i (2*j) (q-i) n

theorem ward_pos {p:ℚ} (hp:1<p) (j:ℕ):0<ward₀ p j:=by
  unfold ward₀;positivity [sub_pos.mpr hp,show 0<p by linarith]

theorem head_pos {p:ℚ} (hp:1<p) (q j:ℕ):0<head₀ p q j:=by
  have H:1<p+2*(q:ℚ):=by linarith [Nat.cast_nonneg (α:=ℚ) q]
  unfold head₀
  exact div_pos (mul_pos (positive (by norm_num) j) (ward_pos H j))
    (by positivity [ward_pos hp 0])

theorem leading (p i J n:ℕ):
    block₀ p i J 0 n=head₀ p i J*MellinOddKKPhysicalCollinearKernel.kernel (a₀ p+i) J n:=by
  rw [←block_exact]
  have H:=MellinOddKKAllSpinPhysicalLeadingColumn.physical p i J n
  dsimp only at H
  have A:(((p:ℤ)+4+2*i:ℤ):ℚ)/2=a₀ p+i:=by unfold a₀;push_cast;ring
  rw [A] at H;exact H

theorem diagonal (p i J:ℕ):block₀ p i J 0 J=head₀ p i J:=by
  rw [leading];simp [MellinOddKKPhysicalCollinearKernel.kernel,MellinOddKKCompositionQuadrature.poch]

theorem even_clip {p:ℚ} (hp:1<p) (q l l' i:ℕ) (L:l'≤l):
    ∑j∈range (l+(q-i)+1),spectrum p i j*block₀ p i (2*j) (q-i) (2*l')=
      ∑j∈range (l'+(q-i)+1),spectrum p i j*block₀ p i (2*j) (q-i) (2*l'):=by
  apply prune _ (by omega)
  intro j hj _
  rw [absent hp i (2*j) (q-i) (2*l') (by omega),mul_zero]

theorem same_window {p:ℚ} (hp:1<p) (q l l':ℕ) (HL:l'≤l):
    window p q l (2*l')=window p q l' (2*l'):=by
  unfold window;apply sum_congr rfl;intro i hi
  exact even_clip hp q l l' i HL

theorem measured (p q l:ℕ) (hp:1<(p:ℚ)):window p q l (2*l)=source₀ p q (2*l):=by
  let f:=fun i j=>spectrum p i j*block₀ p i (2*j) (q-i) (2*l)
  let g:=fun j=>spectrum p q j*block₀ p q (2*j) 0 (2*l)
  let h:=head₀ p q (2*l)
  have Q:h≠0:=(head_pos hp q (2*l)).ne'
  have S:spectrum p q l*h=source₀ p q (2*l)-
      (∑i∈range q,∑j∈range (l+(q-i)+1),f i j)-(∑j∈range l,g j):=by
    conv_lhs=>rw [MellinOddKKChargeReadout.spectrum]
    change ((source₀ p q (2*l)-(∑i:Fin q,∑j:Fin (l+(q-i.val)+1),f i j)-
      (∑j:Fin l,g j))/h)*h=_
    rw [div_mul_cancel₀ _ Q,MellinOddKKFiniteHeightPhysicalInverse.range2 f,Fin.sum_univ_eq_sum_range g]
  unfold window
  rw [sum_range_succ];simp only [Nat.sub_self,add_zero]
  rw [sum_range_succ,diagonal]
  change (∑i∈range q,∑j∈range (l+(q-i)+1),f i j)+
    ((∑j∈range l,g j)+spectrum p q l*h)=_
  rw [S];ring

theorem reflect_sum {I:Type*} (A:ℚ) (s:Finset I) (f:I→ℕ→ℚ) (n:ℕ):
    reflect A (fun k=>∑i∈s,f i k) n=∑i∈s,reflect A (f i) n:=by
  unfold reflect;simp only [mul_sum];rw [sum_comm]

theorem fixed {p:ℚ} (hp:1<p) (q l n:ℕ):
    reflect (a₀ p+q) (window p q l) n=window p q l n:=by
  unfold window
  rw [reflect_sum];apply sum_congr rfl;intro i hi
  rw [reflect_sum];apply sum_congr rfl;intro j hj
  rw [scalar_reflect,ancestor hp q i j n (by have:=mem_range.mp hi;omega)]

theorem all (p q l n:ℕ) (hp:1<(p:ℚ)) (N:n≤2*l):
    window p q l n=source₀ p q n:=by
  apply MellinOddKKAllRadialWardParity.physical_window p q (2*l) (window p q l)
  · intro j _;exact fixed hp q l _
  · intro j J;rw [same_window hp q l j (by omega),measured p q j hp]
  · exact N

#print axioms all
end
end AdS4CFT3.MellinOddKKFiniteWardWindow
