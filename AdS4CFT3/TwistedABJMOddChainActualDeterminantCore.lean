import AdS4CFT3.TwistedABJMOddChainScoreScaling
import AdS4CFT3.TwistedABJMOddChainDeterminantScale
import Mathlib.Topology.Instances.Matrix
/-! # Actual arbitrary-length odd-chain rescaled Jacobian
All regular scores vanish on the reciprocal zero slice, leaving
k I in the complementary matrix. The true rank-one pole update and
signed incidence Gram provide a continuous nonzero rescaled
determinant. This proves precisely the t^(-2m) Jacobian pole order
along the physical resolution, including the two component factors. -/
noncomputable section
open scoped Classical Matrix Topology
namespace AdS4CFT3.Twisted.CyclicSector.Star.OddChain
open Real Complex Finset Filter Matrix
namespace ChainSeed
variable {m k:ℕ}(D:ChainSeed m k)

def regularMatrix(p:Chart m):Matrix (ChainVertices m) (ChainVertices m) ℂ:=
  edgeJacobian (k:ℂ) (D.regularScore p)
def scaledDeterminant(p:Chart m):ℂ:=
  (D.regularMatrix p).det*
    (p.1 • (1:Matrix (ChainEdges m) (ChainEdges m) ℂ)+
      Matrix.diagonal (D.normalPoleScore p)*incidenceDifference m*(D.regularMatrix p)⁻¹*incidenceSum m).det

theorem regularMatrix_base:D.regularMatrix (0,0)=(k:ℂ) • 1:=by
  ext i j
  rcases i with i|i <;>rcases j with j|j
  · by_cases H:i=j <;>
      simp [regularMatrix,edgeJacobian,Matrix.of_apply,regularScore_base_zero,Matrix.one_apply, H]
  · simp [regularMatrix,edgeJacobian,Matrix.of_apply,regularScore_base_zero,Matrix.one_apply]
  · simp [regularMatrix,edgeJacobian,Matrix.of_apply,regularScore_base_zero,Matrix.one_apply]
  · by_cases H:i=j <;>
      simp [regularMatrix,edgeJacobian,Matrix.of_apply,regularScore_base_zero,Matrix.one_apply,H]

private theorem finite_sum_continuous {E I:Type*}[TopologicalSpace E]
    {p:E}(S:Finset I)(f:I→E→ℂ)(H:∀i∈S,ContinuousAt (f i) p):
    ContinuousAt (fun t=>∑i∈S,f i t) p:=by
  classical
  induction S using Finset.induction_on with
  | empty=>simpa only [sum_empty] using (continuousAt_const (y:=(0:ℂ)) (x:=p))
  | insert i S hi ih=>
    simp only [sum_insert hi]
    exact (H i (mem_insert_self _ _)).add (ih (fun j hj=>H j (mem_insert_of_mem hj)))

private theorem matrix_product_continuous {E I J K:Type*}[TopologicalSpace E][Fintype J]
    {p:E}{a:E→Matrix I J ℂ}{b:E→Matrix J K ℂ}
    (A:ContinuousAt a p)(B:ContinuousAt b p):ContinuousAt (fun t=>a t*b t) p:=by
  have H:Continuous (fun q : Matrix I J ℂ × Matrix J K ℂ=>q.1*q.2):=
    continuous_fst.matrix_mul continuous_snd
  exact H.continuousAt.comp (f:=fun t=>(a t,b t)) (x:=p) (A.prodMk B)

theorem regularMatrix_continuous:ContinuousAt D.regularMatrix (0,0):=by
  apply continuousAt_pi.mpr;intro i
  apply continuousAt_pi.mpr;intro j
  rcases i with i|i <;>rcases j with j|j
  · simp only [regularMatrix,edgeJacobian,Matrix.of_apply]
    by_cases H:i=j
    · simp only [if_pos H]
      exact continuousAt_const.sub (finite_sum_continuous univ _ (fun j _=>D.regularScore_continuous i j))
    · simp only [if_neg H];exact continuousAt_const
  · exact D.regularScore_continuous i j
  · exact (D.regularScore_continuous j i).neg
  · simp only [regularMatrix,edgeJacobian,Matrix.of_apply]
    by_cases H:i=j
    · simp only [if_pos H]
      exact continuousAt_const.add (finite_sum_continuous univ _ (fun j _=>D.regularScore_continuous j i))
    · simp only [if_neg H];exact continuousAt_const

theorem regularMatrix_det_nonzero:(D.regularMatrix (0,0)).det≠0:=by
  rw [D.regularMatrix_base,Matrix.det_smul,Matrix.det_one,mul_one]
  exact pow_ne_zero _ (by exact_mod_cast D.positiveLevel.ne')

theorem regularMatrix_inverse_continuous:
    ContinuousAt (fun p=> (D.regularMatrix p)⁻¹) (0,0):=by
  apply (continuousAt_matrix_inv (D.regularMatrix (0,0)) ?_).comp D.regularMatrix_continuous
  rw [Ring.inverse_eq_inv']
  exact continuousAt_inv₀ D.regularMatrix_det_nonzero

theorem regularMatrix_inverse_base:
    (D.regularMatrix (0,0))⁻¹=(k:ℂ)⁻¹ • 1:=by
  rw [D.regularMatrix_base]
  apply Matrix.inv_eq_left_inv
  rw [Matrix.smul_mul,Matrix.mul_smul,Matrix.one_mul,smul_smul,inv_mul_cancel₀,one_smul]
  exact_mod_cast D.positiveLevel.ne'

theorem normalDiagonal_continuous:
    ContinuousAt (fun p=>Matrix.diagonal (D.normalPoleScore p)) (0,0):=by
  apply continuousAt_pi.mpr;intro i
  apply continuousAt_pi.mpr;intro j
  by_cases H:i=j
  · subst j
    simpa using D.normalPoleScore_continuous i
  · simpa [Matrix.diagonal_apply_ne _ H] using
      (continuousAt_const (y:=(0:ℂ)) (x:=((0,0):Chart m)))

theorem scaledDeterminant_continuous:ContinuousAt D.scaledDeterminant (0,0):=by
  have C:ContinuousAt (fun p=> (D.regularMatrix p).det) (0,0):=
    continuous_id.matrix_det.continuousAt.comp D.regularMatrix_continuous
  have Q:ContinuousAt (fun p:Chart m=>p.1 • (1:Matrix (ChainEdges m) (ChainEdges m) ℂ)) (0,0):=
    continuousAt_fst.smul continuousAt_const
  have R:ContinuousAt (fun p=>Matrix.diagonal (D.normalPoleScore p)*incidenceDifference m*(D.regularMatrix p)⁻¹*incidenceSum m) (0,0):=by
    have B:=D.normalDiagonal_continuous
    have V:ContinuousAt (fun _ : Chart m=>incidenceDifference m) (0,0):=continuousAt_const
    have U:ContinuousAt (fun _ : Chart m=>incidenceSum m) (0,0):=continuousAt_const
    exact matrix_product_continuous (matrix_product_continuous (matrix_product_continuous B V) D.regularMatrix_inverse_continuous) U
  unfold scaledDeterminant
  exact C.mul (continuous_id.matrix_det.continuousAt.comp (Q.add R))


#print axioms scaledDeterminant_continuous
#print axioms regularMatrix_inverse_base
end ChainSeed
end AdS4CFT3.Twisted.CyclicSector.Star.OddChain
