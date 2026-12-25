import AdS4CFT3.M2RankTwoGaugeWordContraction
import Mathlib.Logic.Equiv.Fin.Basic
/-! # Multiplication of genuine closed color tensors is disjoint union
The equality is before averaging: there is no assertion of factorization
of integrated correlators. Reindexing slots changes neither a trace word
nor its polynomial. This permits multiplying representatives of two
protected graded spaces while retaining their actual permutation shape. -/
noncomputable section
open scoped Classical
namespace AdS4CFT3.M2GaugeClosedTrace
open Finset Matrix
variable {I J R:Type*}[Fintype I][Fintype J][CommRing R]

def recolor (e:I≃J):(J→Bool)≃(I→Bool) where
  toFun x:=fun i=>x (e i)
  invFun x:=fun j=>x (e.symm j)
  left_inv x:=by funext j;exact congrArg x (e.apply_symm_apply j)
  right_inv x:=by funext i;exact congrArg x (e.symm_apply_apply i)

def permuteSlots (e:I≃J)(s:Equiv.Perm I):Equiv.Perm J:=e.symm.trans (s.trans e)

theorem invariant_reindex (e:I≃J)(s:Equiv.Perm I)(A:ColorMatrix R):
    tensor (permuteSlots e s) A=tensor s A:=by
  unfold tensor
  have cycle(x:J→Bool): (∏j:J,A (x j) (x (permuteSlots e s j)))=
      ∏i:I,A (recolor e x i) (recolor e x (s i)):=by
    rw [←Equiv.prod_comp e (fun j:J=>A (x j) (x (permuteSlots e s j)))]
    apply Finset.prod_congr rfl;intro i _
    simp [permuteSlots,recolor]
  simp_rw [cycle]
  exact Equiv.sum_comp (recolor e) (fun y:I→Bool=>∏i:I,A (y i) (y (s i)))

theorem disjoint_blocks (s:Equiv.Perm I)(t:Equiv.Perm J)(A:ColorMatrix R):
    tensor (Equiv.sumCongr s t) A=tensor s A*tensor t A:=by
  letI :DecidableEq (I⊕J):=fun a b=>Classical.propDecidable (a=b)
  let e:=Equiv.sumArrowEquivProdArrow I J Bool
  let core (z:(I→Bool)×(J→Bool)):= (∏ i:I,A (z.1 i) (z.1 (s i)))*(∏j:J,A (z.2 j) (z.2 (t j)))
  have separate(x:I⊕J→Bool):(∏k:I⊕J,A (x k) (x (Equiv.sumCongr s t k)))=core (e x):=by
    rw [Fintype.prod_sum_type];rfl
  unfold tensor;simp_rw [separate]
  calc _=∑z:(I→Bool)×(J→Bool),core z:=Equiv.sum_comp e core
       _=_:=by rw [Fintype.sum_prod_type,Fintype.sum_mul_sum] <;>rfl

def blockPermutation {a b:ℕ}(s:Equiv.Perm (Fin a))(t:Equiv.Perm (Fin b)):Equiv.Perm (Fin (a+b)):=
  permuteSlots finSumFinEquiv (Equiv.sumCongr s t)

theorem brane_product {a b:ℕ}(s:Equiv.Perm (Fin a))(t:Equiv.Perm (Fin b))(A:ColorMatrix R):
    tensor (blockPermutation s t) A=tensor s A*tensor t A:=
  (invariant_reindex finSumFinEquiv _ A).trans (disjoint_blocks s t A)

#print axioms brane_product
end AdS4CFT3.M2GaugeClosedTrace
