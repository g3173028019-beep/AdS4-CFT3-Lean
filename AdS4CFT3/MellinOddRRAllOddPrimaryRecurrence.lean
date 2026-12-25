import AdS4CFT3.MellinOddRRAllOddRawSpinParity
import AdS4CFT3.MellinOddKKProjectedRadialRecursion
/-!
# True sparse radial descendant subtraction for the pure Einstein odd loop

The independently computed raw RR Taylor jets are
projected with the exact current physical collinear inverse.
The actual [0040] Ward blocks, including their radial
descendants, contribute only spins 2l through 2(l+r-i)
at earlier shell i. Thus the all-odd pure RR primary
coefficient is reconstructed by a finite width-limited
recurrence, not identified with the raw shell spin.
The standard physical [0040] Ward expansion is stated
explicitly as the conformal-block input.
-/
namespace AdS4CFT3.MellinOddRRAllOddPrimaryRecurrence
open Finset
open MellinOddRRAllOddBarnesCrossingKernel (aQ)
open MellinOddRRAllOddRawSpinParity (rawSpin)
open MellinOddRRAllOddSourceContour (physicalRow)
open MellinOddKKChargeReadout (ward₀ head₀ block₀ a₀)
open MellinOddKKRationalPhysicalProjection (transfer)
open MellinOddKKRationalDescendantCollinearExpansion (base)
open MellinOddKKClosedCollinearProjection (project finite_congr finite_sum linear)
noncomputable section

def norm :ℚ:=ward₀ 3 0/4^7
def absHead (i J:ℕ):ℚ:=norm*head₀ 3 i J
def absBlock (i J d n:ℕ):ℚ:=norm*block₀ 3 i J d n
def absTransfer (i J d L:ℕ):ℚ:=norm*transfer 3 i J d L

theorem head_pos (i J:ℕ):0<absHead i J:=by
  unfold absHead norm
  have H:=MellinOddKKFiniteWardWindow.head_pos (p:=3) (by norm_num) i J
  have K:=MellinOddKKFiniteWardWindow.ward_pos (p:=3) (by norm_num) 0
  positivity

def solve (r l:ℕ):ℚ:=
  (rawSpin r (2*l)-
    ∑i:Fin r,∑k∈range (r-i.val+1),solve i.val (l+k)*absTransfer i.val (2*(l+k)) (r-i.val) (2*l))/
      absHead r (2*l)
termination_by r
decreasing_by exact i.isLt

/-- The usual full physical Ward Taylor window at the
original [0040] charge p=3; no specific coefficient value
or finite numerical OPE table is used as input. -/
def Expansion (g:ℕ→ℕ→ℚ):Prop:=∀r l n:ℕ,n≤2*l→
    physicalRow r n=∑i∈range (r+1),∑j∈range (l+r-i+1),g i j*absBlock i (2*j) (r-i) n

theorem projection (r l i j:ℕ) (I:i≤r):
    project (aQ r) (absBlock i (2*j) (r-i)) (2*l)=absTransfer i (2*j) (r-i) (2*l):=by
  have E:base (3:ℚ) i (r-i)=aQ r:=by unfold base a₀ aQ;rw [Nat.cast_sub I];ring
  unfold absBlock absTransfer
  change project (aQ r) (fun n=>norm*block₀ 3 i (2*j) (r-i) n) (2*l)=_
  rw [linear,←E,MellinOddKKRationalPhysicalProjection.actual (by norm_num:1<(3:ℚ))]

theorem leading (r l j:ℕ):absTransfer r (2*j) 0 (2*l)=if j=l then absHead r (2*l) else 0:=by
  unfold absTransfer absHead
  have H:=MellinOddKKProjectedRadialRecursion.leading_transfer 3 r l j (by norm_num)
  norm_num only [Nat.cast_ofNat] at H
  rw [H]
  by_cases E:j=l
  · subst j;simp
  · rw [if_neg E,if_neg E,mul_zero]

theorem smaller (r l i j:ℕ) (I:i≤r) (H:j<l):absTransfer i (2*j) (r-i) (2*l)=0:=by
  unfold absTransfer
  rw [←MellinOddKKRationalPhysicalProjection.actual (by norm_num:1<(3:ℚ))]
  rw [MellinOddKKRationalPhysicalProjection.high (by norm_num:1<(3:ℚ)) _ _ _ _ (by omega),mul_zero]

theorem projected_window (g:ℕ→ℕ→ℚ) (E:Expansion g) (r l:ℕ):
    rawSpin r (2*l)=∑i∈range (r+1),∑j∈range (l+r-i+1),g i j*absTransfer i (2*j) (r-i) (2*l):=by
  unfold rawSpin
  rw [finite_congr _ _ (fun n=>∑i∈range (r+1),∑j∈range (l+r-i+1),
      g i j*absBlock i (2*j) (r-i) n) _ (fun n N=>E r l n N),finite_sum]
  apply sum_congr rfl
  intro i hi
  rw [finite_sum]
  apply sum_congr rfl
  intro j hj
  rw [linear,projection r l i j (by have:=mem_range.mp hi;omega)]

theorem narrowed (g:ℕ→ℕ→ℚ) (r l i:ℕ) (I:i≤r):
    ∑j∈range (l+r-i+1),g i j*absTransfer i (2*j) (r-i) (2*l)=
      ∑k∈range (r-i+1),g i (l+k)*absTransfer i (2*(l+k)) (r-i) (2*l):=by
  rw [show l+r-i+1=l+(r-i+1) by omega,sum_range_add,sum_eq_zero,zero_add]
  intro j hj
  rw [smaller r l i j I (mem_range.mp hj),mul_zero]

theorem same_shell (g:ℕ→ℕ→ℚ) (r l:ℕ):
    ∑j∈range (l+r-r+1),g r j*absTransfer r (2*j) (r-r) (2*l)=g r l*absHead r (2*l):=by
  rw [narrowed g r l r (by omega)]
  simp only [Nat.sub_self,zero_add,range_one,sum_singleton,Nat.add_zero,leading,ite_true]

theorem projected (g:ℕ→ℕ→ℚ) (E:Expansion g) (r l:ℕ):
    rawSpin r (2*l)=
      (∑i∈range r,∑k∈range (r-i+1),g i (l+k)*absTransfer i (2*(l+k)) (r-i) (2*l))+
      g r l*absHead r (2*l):=by
  rw [projected_window g E,sum_range_succ,same_shell]
  congr 1
  apply sum_congr rfl
  intro i hi
  exact narrowed g r l i (by have:=mem_range.mp hi;omega)

theorem inferred (g:ℕ→ℕ→ℚ) (E:Expansion g) (r l:ℕ):g r l=solve r l:=by
  induction r using Nat.strong_induction_on generalizing l with
  | ind r ih=>
    have H:=projected g E r l
    rw [solve]
    rw [←Fin.sum_univ_eq_sum_range (fun i:ℕ=>∑k∈range (r-i+1),
        g i (l+k)*absTransfer i (2*(l+k)) (r-i) (2*l))] at H
    have I:(∑i:Fin r,∑k∈range (r-i.val+1),g i.val (l+k)*
        absTransfer i.val (2*(l+k)) (r-i.val) (2*l))=
      ∑i:Fin r,∑k∈range (r-i.val+1),solve i.val (l+k)*absTransfer i.val (2*(l+k)) (r-i.val) (2*l):=by
      apply sum_congr rfl
      intro i hi
      simp_rw [ih i.val i.isLt]
    rw [I] at H
    apply (eq_div_iff (head_pos r (2*l)).ne').2
    linear_combination -H

#print axioms inferred
end
end AdS4CFT3.MellinOddRRAllOddPrimaryRecurrence
