import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Basic

/-! # Finite true column-Gram pairing identity for Hilbert-valued components

A finite matrix with genuine Hermitian column Gram identity
preserves the direct-sum Hilbert pairing on actual component
fields. Expand the original finite sum, use sesquilinearity,
and contract the literal matrix coefficient Gram. This lemma
will be applied to the actual geometric real tensor rotation
matrices after true scalar Haar pullback, not to an abstract
weight-counting space.
-/
noncomputable section
namespace AdS4CFT3.D4FluxActualCartanFiniteMatrixPair
open scoped InnerProductSpace
variable {ι:Type*} [Fintype ι] [DecidableEq ι]
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 120000

def matrixAct (M:ι→ι→ℂ) (u:ι→E):ι→E:=fun i=>∑j:ι,M i j • u j

theorem matrix_pair_preserved (M:ι→ι→ℂ)
    (G:∀j k:ι,(∑i:ι,star (M i j)*M i k)=if j=k then 1 else 0)
    (u v:ι→E):
    (∑i:ι,inner ℂ (matrixAct M u i) (matrixAct M v i))=∑i:ι,inner ℂ (u i) (v i):=by
  classical
  simp only [matrixAct,sum_inner,inner_sum,inner_smul_left,inner_smul_right,Finset.mul_sum]
  calc
    _=∑i:ι,∑k:ι,∑j:ι,star (M i j)*M i k*inner ℂ (u j) (v k):=by
      apply Finset.sum_congr rfl;intro i _
      apply Finset.sum_congr rfl;intro k _
      apply Finset.sum_congr rfl;intro j _
      change M i k*(star (M i j)*inner ℂ (u j) (v k))=_
      ring
    _=∑i:ι,∑j:ι,∑k:ι,star (M i j)*M i k*inner ℂ (u j) (v k):=by
      apply Finset.sum_congr rfl;intro i _
      rw [Finset.sum_comm]
    _=∑j:ι,∑i:ι,∑k:ι,star (M i j)*M i k*inner ℂ (u j) (v k):=by
      rw [Finset.sum_comm]
    _=∑j:ι,∑k:ι,∑i:ι,star (M i j)*M i k*inner ℂ (u j) (v k):=by
      apply Finset.sum_congr rfl
      intro j _
      rw [Finset.sum_comm]
    _=∑j:ι,∑k:ι,(if j=k then 1 else 0)*inner ℂ (u j) (v k):=by
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro k _
      rw [←Finset.sum_mul,G]
    _=_:=by
      apply Finset.sum_congr rfl
      intro j _
      rw [Finset.sum_eq_single j]
      · simp
      · intro k _ h;simp [Ne.symm h]
      · simp

end D4FluxActualCartanFiniteMatrixPair
#print axioms AdS4CFT3.D4FluxActualCartanFiniteMatrixPair.matrix_pair_preserved
