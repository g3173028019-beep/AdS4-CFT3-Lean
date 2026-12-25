import AdS4CFT3.TwistedABJMForestQuartetScale
import AdS4CFT3.TwistedABJMOddChainDeterminantScale
import Mathlib.Topology.Instances.Matrix
/-! # True finite-rank forest Jacobian pole order and surviving coefficient
Let r be the actual number of collision edges and c the number
of connected components. The regular matrix tends to k I on
the full lower-plus-upper vertex space, of size r+c. The signed
rank-one edge updates and the finite edge determinant lemma give
t^r times the original log Jacobian determinant. Its boundary
coefficient is k^c times the product of all normal scores times
the true signed forest Gram determinant. In particular it is
nonzero, not just a determinant upper bound. -/
noncomputable section
open scoped Classical Matrix Topology
namespace AdS4CFT3.Twisted.CyclicSector.Star.Forest
open Finset Complex Filter Matrix
namespace ForestSeed
variable {N k:ℕ}{C:Type*}[Fintype C]{P:Parameters N k}{S:Shape C}(D:ForestSeed P S)

def regularMatrix(p:Chart S):Matrix S.Vertices S.Vertices ℂ:=
  bipartiteJacobian (k:ℂ) (D.regularScore p)

def scaledDeterminant(p:Chart S):ℂ:=
  (D.regularMatrix p).det*
    (p.1 • (1:Matrix S.EdgeVertices S.EdgeVertices ℂ)+
      Matrix.diagonal (D.normalPoleScore p)*S.incidenceDifference*(D.regularMatrix p)⁻¹*S.incidenceSum).det

include D in
theorem forest_vertex_count:
    Fintype.card S.Vertices=Fintype.card S.EdgeVertices+Fintype.card C:=by
  rw [Fintype.card_sum,S.lower_vertex_card,S.upper_vertex_card,S.edge_vertex_card,S.vertex_count_minus_edges]

theorem regularMatrix_base:D.regularMatrix (0,0)=(k:ℂ) • 1:=by
  ext i j
  rcases i with i|i <;>rcases j with j|j
  · by_cases H:i=j <;>simp [regularMatrix,bipartiteJacobian,Matrix.of_apply,regularScore_base_zero,Matrix.one_apply,H]
  · simp [regularMatrix,bipartiteJacobian,Matrix.of_apply,regularScore_base_zero,Matrix.one_apply]
  · simp [regularMatrix,bipartiteJacobian,Matrix.of_apply,regularScore_base_zero,Matrix.one_apply]
  · by_cases H:i=j <;>simp [regularMatrix,bipartiteJacobian,Matrix.of_apply,regularScore_base_zero,Matrix.one_apply,H]

private theorem finite_sum_continuous {E I:Type*}[TopologicalSpace E]
    {p:E}(T:Finset I)(f:I→E→ℂ)(H:∀i∈T,ContinuousAt (f i) p):
    ContinuousAt (fun t=>∑i∈T,f i t) p:=by
  classical
  induction T using Finset.induction_on with
  | empty=>simpa only [sum_empty] using (continuousAt_const (y:=(0:ℂ)) (x:=p))
  | insert i T hi ih=>
    simp only [sum_insert hi]
    exact (H i (mem_insert_self _ _)).add (ih (fun j hj=>H j (mem_insert_of_mem hj)))

private theorem matrix_product_continuous {E I J K:Type*}[TopologicalSpace E][Fintype J]
    {p:E}{a:E→Matrix I J ℂ}{b:E→Matrix J K ℂ}
    (A:ContinuousAt a p)(B:ContinuousAt b p):ContinuousAt (fun t=>a t*b t) p:=by
  have H:Continuous (fun q:Matrix I J ℂ × Matrix J K ℂ=>q.1*q.2):=
    continuous_fst.matrix_mul continuous_snd
  exact H.continuousAt.comp (f:=fun t=>(a t,b t)) (x:=p) (A.prodMk B)

theorem regularMatrix_continuous:ContinuousAt D.regularMatrix (0,0):=by
  apply continuousAt_pi.mpr;intro i
  apply continuousAt_pi.mpr;intro j
  rcases i with i|i <;>rcases j with j|j
  · simp only [regularMatrix,bipartiteJacobian,Matrix.of_apply]
    by_cases H:i=j
    · simp only [if_pos H]
      exact continuousAt_const.sub (finite_sum_continuous univ _ (fun j _=>D.regularScore_continuous i j))
    · simp only [if_neg H];exact continuousAt_const
  · exact D.regularScore_continuous i j
  · exact (D.regularScore_continuous j i).neg
  · simp only [regularMatrix,bipartiteJacobian,Matrix.of_apply]
    by_cases H:i=j
    · simp only [if_pos H]
      exact continuousAt_const.add (finite_sum_continuous univ _ (fun j _=>D.regularScore_continuous j i))
    · simp only [if_neg H];exact continuousAt_const

theorem regularMatrix_det_nonzero:(D.regularMatrix (0,0)).det≠0:=by
  rw [D.regularMatrix_base,Matrix.det_smul,Matrix.det_one,mul_one]
  exact pow_ne_zero _ (by exact_mod_cast P.level.ne')

theorem regularMatrix_inverse_continuous:
    ContinuousAt (fun p=>(D.regularMatrix p)⁻¹) (0,0):=by
  apply (continuousAt_matrix_inv (D.regularMatrix (0,0)) ?_).comp D.regularMatrix_continuous
  rw [Ring.inverse_eq_inv']
  exact continuousAt_inv₀ D.regularMatrix_det_nonzero

theorem regularMatrix_inverse_base:
    (D.regularMatrix (0,0))⁻¹=(k:ℂ)⁻¹ • 1:=by
  rw [D.regularMatrix_base]
  apply Matrix.inv_eq_left_inv
  rw [Matrix.smul_mul,Matrix.mul_smul,Matrix.one_mul,smul_smul,inv_mul_cancel₀,one_smul]
  exact_mod_cast P.level.ne'

theorem normalDiagonal_continuous:
    ContinuousAt (fun p=>Matrix.diagonal (D.normalPoleScore p)) (0,0):=by
  apply continuousAt_pi.mpr;intro i
  apply continuousAt_pi.mpr;intro j
  by_cases H:i=j
  · subst j
    simpa using D.normalPoleScore_continuous i
  · simpa [Matrix.diagonal_apply_ne _ H] using
      (continuousAt_const (y:=(0:ℂ)) (x:=((0,0):Chart S)))

theorem scaledDeterminant_continuous:ContinuousAt D.scaledDeterminant (0,0):=by
  have C:ContinuousAt (fun p=>(D.regularMatrix p).det) (0,0):=
    continuous_id.matrix_det.continuousAt.comp D.regularMatrix_continuous
  have Q:ContinuousAt (fun p:Chart S=>p.1 • (1:Matrix S.EdgeVertices S.EdgeVertices ℂ)) (0,0):=
    continuousAt_fst.smul continuousAt_const
  have R:ContinuousAt (fun p=>Matrix.diagonal (D.normalPoleScore p)*S.incidenceDifference*(D.regularMatrix p)⁻¹*S.incidenceSum) (0,0):=by
    have B:=D.normalDiagonal_continuous
    have V:ContinuousAt (fun _:Chart S=>S.incidenceDifference) (0,0):=continuousAt_const
    have U:ContinuousAt (fun _:Chart S=>S.incidenceSum) (0,0):=continuousAt_const
    exact matrix_product_continuous (matrix_product_continuous (matrix_product_continuous B V) D.regularMatrix_inverse_continuous) U
  unfold scaledDeterminant
  exact C.mul (continuous_id.matrix_det.continuousAt.comp (Q.add R))

theorem scaledDeterminant_boundary:
    D.scaledDeterminant (0,0)=
      (k:ℂ)^(Fintype.card C)*(∏e:S.EdgeVertices,D.normalPoleScore (0,0) e)*S.signedGram.det:=by
  unfold scaledDeterminant
  rw [D.regularMatrix_inverse_base,D.regularMatrix_base]
  simp only [zero_smul,zero_add,Matrix.det_smul,Matrix.det_one,mul_one,Matrix.mul_smul,Matrix.mul_one,Matrix.smul_mul]
  rw [Matrix.mul_assoc,Matrix.det_mul,Matrix.det_diagonal,D.forest_vertex_count,pow_add]
  have K:(k:ℂ)≠0:=by exact_mod_cast P.level.ne'
  have H:(k:ℂ)^(Fintype.card S.EdgeVertices)*((k:ℂ)⁻¹)^(Fintype.card S.EdgeVertices)=1:=by
    rw [←mul_pow,mul_inv_cancel₀ K,one_pow]
  unfold Shape.signedGram
  calc
    _=(k:ℂ)^(Fintype.card C)*((k:ℂ)^(Fintype.card S.EdgeVertices)*((k:ℂ)⁻¹)^(Fintype.card S.EdgeVertices))*
        (∏e:S.EdgeVertices,D.normalPoleScore (0,0) e)*(S.incidenceDifference*S.incidenceSum).det:=by ring
    _=_:=by rw [H,mul_one]

theorem scaledDeterminant_nonzero:D.scaledDeterminant (0,0)≠0:=by
  rw [D.scaledDeterminant_boundary]
  exact mul_ne_zero
    (mul_ne_zero (pow_ne_zero _ (by exact_mod_cast P.level.ne'))
      (prod_ne_zero_iff.mpr (fun e _=>D.normalPoleScore_nonzero e))) S.signedGram_nonzero

theorem actual_forest_logJacobian_update(p:Chart S)(T:p.1≠0)
    (L:∀(c:C)(q:Fin (S.halfLength c)),D.primaryAt c q.val p≠0)
    (NA:∀c q,D.aNormal c q p.2≠0)(NB:∀c q,D.bNormal c q p.2≠0)
    (A:∀c q,D.aRatio c q p≠0)(B:∀c q,D.bRatio c q p≠0)
    (R:forestRegular (pairedMass P.a P.b p.1) (D.actualLower p) (D.actualUpper p)):
    bipartiteJacobian (k:ℂ) (fun i j=>tangentEdge (pairedMass P.a P.b p.1) (D.pairRatio i j p))=
      D.regularMatrix p+S.incidenceSum*Matrix.diagonal (fun e=>p.1⁻¹*D.normalPoleScore p e)*S.incidenceDifference:=by
  unfold regularMatrix
  simp_rw [D.exact_scaled_forest_score _ _ p T L NA NB A B R]
  exact S.full_forest_logJacobian_split _ _ _

private theorem determinant_update_scaling (Am:Matrix S.Vertices S.Vertices ℂ)(d:S.EdgeVertices→ℂ)
    (W:IsUnit Am.det)(t:ℂ)(T:t≠0):
    t^(Fintype.card S.EdgeVertices)*(Am+S.incidenceSum*Matrix.diagonal (fun e=>t⁻¹*d e)*S.incidenceDifference).det=
      Am.det*(t • (1:Matrix S.EdgeVertices S.EdgeVertices ℂ)+
        Matrix.diagonal d*S.incidenceDifference*Am⁻¹*S.incidenceSum).det:=by
  have E:Matrix.diagonal (fun e=>t⁻¹*d e)=t⁻¹ • Matrix.diagonal d:=by
    ext i j;by_cases Z:i=j <;>simp [Z]
  rw [E,Matrix.mul_assoc]
  have H:(Am+S.incidenceSum*(t⁻¹ • Matrix.diagonal d*S.incidenceDifference)).det=
      Am.det*(1+(t⁻¹ • Matrix.diagonal d*S.incidenceDifference)*Am⁻¹*S.incidenceSum).det:=
    Matrix.det_add_mul S.incidenceSum (t⁻¹ • Matrix.diagonal d*S.incidenceDifference) W
  rw [H]
  have Q:(t • (1:Matrix S.EdgeVertices S.EdgeVertices ℂ)+Matrix.diagonal d*S.incidenceDifference*Am⁻¹*S.incidenceSum)=
      t • (1+(t⁻¹ • Matrix.diagonal d*S.incidenceDifference)*Am⁻¹*S.incidenceSum):=by
    simp only [smul_add,Matrix.smul_mul,smul_smul,mul_inv_cancel₀ T,one_smul]
  rw [Q,Matrix.det_smul]
  ring

theorem exact_original_forest_logdet(p:Chart S)(T:p.1≠0)
    (L:∀(c:C)(q:Fin (S.halfLength c)),D.primaryAt c q.val p≠0)
    (NA:∀c q,D.aNormal c q p.2≠0)(NB:∀c q,D.bNormal c q p.2≠0)
    (A:∀c q,D.aRatio c q p≠0)(B:∀c q,D.bRatio c q p≠0)
    (R:forestRegular (pairedMass P.a P.b p.1) (D.actualLower p) (D.actualUpper p))
    (W:IsUnit (D.regularMatrix p).det):
    p.1^(Fintype.card S.EdgeVertices)*(originalLogJacobian (k:ℂ) (pairedMass P.a P.b p.1)
      (D.actualLower p∘S.lowerColorEquiv D.lowerRank) (D.actualUpper p∘S.upperColorEquiv D.upperRank)).det=
      D.scaledDeterminant p:=by
  rw [bipartite_original_det (S.lowerColorEquiv D.lowerRank) (S.upperColorEquiv D.upperRank) (k:ℂ)
      (pairedMass P.a P.b p.1) (D.actualLower p) (D.actualUpper p),show (fun i j=>tangentEdge (pairedMass P.a P.b p.1) (D.actualUpper p j/D.actualLower p i))=
      (fun i j=>tangentEdge (pairedMass P.a P.b p.1) (D.pairRatio i j p)) from rfl,
      D.actual_forest_logJacobian_update p T L NA NB A B R]
  exact determinant_update_scaling (D.regularMatrix p) (D.normalPoleScore p) W p.1 T

#print axioms scaledDeterminant_boundary
#print axioms exact_original_forest_logdet
end ForestSeed
end AdS4CFT3.Twisted.CyclicSector.Star.Forest

