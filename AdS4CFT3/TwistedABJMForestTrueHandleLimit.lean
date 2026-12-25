import AdS4CFT3.TwistedABJMForestDeterminantLimit
import AdS4CFT3.TwistedABJMOddChainFullRankMeasure
/-! # The true universal genus-three handle survives every admissible forest
The determinant has r pole powers, whereas the complete chiral
quartet product has 2r zeros. Their exact cancellation leaves a
continuous nonzero finite coefficient, with the original
(-1)^(N²) phase and both actual Weyl factors. This is the finite
boundary weight for a selected regular distinct-root forest
branch; it is not a theorem about the entire physical index,
which may involve other repeated-root or noncompact branches. -/
noncomputable section
open scoped Classical Matrix Topology
namespace AdS4CFT3.Twisted.CyclicSector.Star.Forest
open Finset Filter Complex Matrix

theorem vectorWeyl_relabel_forest {J I:Type*}[Fintype J][Fintype I][DecidableEq J][DecidableEq I]
    (e:J≃I)(x:I→ℂ):
    vectorWeyl (x∘e)=vectorWeyl x:=by
  have E(i j:J):vectorEntry (x∘e) i j=vectorEntry x (e i) (e j):=by
    unfold vectorEntry
    simp only [Function.comp_apply,e.injective.eq_iff]
  unfold vectorWeyl
  simp_rw [E]
  have H(i:J):(∏j:J,vectorEntry x (e i) (e j))=∏j:I,vectorEntry x (e i) j:=
    Equiv.prod_comp e (fun j:I=>vectorEntry x (e i) j)
  simp_rw [H]
  exact Equiv.prod_comp e (fun i:I=>∏j:I,vectorEntry x i j)

private theorem finite_product_continuous {E I:Type*}[TopologicalSpace E]
    {p:E}(T:Finset I)(f:I→E→ℂ)(H:∀i∈T,ContinuousAt (f i) p):
    ContinuousAt (fun x=>∏i∈T,f i x) p:=by
  classical
  induction T using Finset.induction_on with
  | empty=>simpa only [prod_empty] using (continuousAt_const (y:=(1:ℂ)) (x:=p))
  | insert i T h ih=>
    simp only [prod_insert h]
    exact (H i (mem_insert_self _ _)).mul (ih (fun j hj=>H j (mem_insert_of_mem hj)))

theorem vectorWeyl_continuous_at_nonzero {E I:Type*}[TopologicalSpace E][Fintype I][DecidableEq I]
    (x:E→I→ℂ)(p:E)(H:∀i,ContinuousAt (fun t=>x t i) p)(N:∀i,x p i≠0):
    ContinuousAt (fun t=>vectorWeyl (x t)) p:=by
  unfold vectorWeyl
  apply finite_product_continuous univ
  intro i hi
  apply finite_product_continuous univ
  intro j hj
  unfold vectorEntry
  by_cases E:j=i
  · simp only [if_pos E];exact continuousAt_const
  · simp only [if_neg E]
    exact continuousAt_const.sub ((H j).div (H i) (N i))

namespace ForestSeed
variable {N k:ℕ}{C:Type*}[Fintype C]{P:Parameters N k}{S:Shape C}(D:ForestSeed P S)

def extendedForestHandle(p:Chart S):ℂ:=
  (-1:ℂ)^(N^2)*(D.scaledDeterminant p)^2*D.scaledAllQuartets p/
    (vectorWeyl (D.actualLower p)*vectorWeyl (D.actualUpper p))^2

theorem initial_forest_weyl_nonzero:
    vectorWeyl (D.actualLower (0,0))*vectorWeyl (D.actualUpper (0,0))≠0:=
  mul_ne_zero (OddChain.vector_weyl_nonzero_of_distinct _ D.actualLower_base_injective D.actualLower_base_nonzero)
    (OddChain.vector_weyl_nonzero_of_distinct _ D.actualUpper_base_injective D.actualUpper_base_nonzero)

theorem extendedForestHandle_continuous:ContinuousAt D.extendedForestHandle (0,0):=by
  have L:=vectorWeyl_continuous_at_nonzero D.actualLower (0,0)
    (fun i=>(D.actualLower_analytic i).continuousAt) D.actualLower_base_nonzero
  have U:=vectorWeyl_continuous_at_nonzero D.actualUpper (0,0)
    (fun j=>(D.actualUpper_analytic j).continuousAt) D.actualUpper_base_nonzero
  unfold extendedForestHandle
  exact ((continuousAt_const.mul (D.scaledDeterminant_continuous.pow 2)).mul
    D.scaledAllQuartets_continuous).div ((L.mul U).pow 2) (pow_ne_zero _ D.initial_forest_weyl_nonzero)

theorem extendedForestHandle_nonzero:D.extendedForestHandle (0,0)≠0:=by
  unfold extendedForestHandle
  exact div_ne_zero
    (mul_ne_zero (mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
      (pow_ne_zero _ D.scaledDeterminant_nonzero)) D.scaledAllQuartets_nonzero)
    (pow_ne_zero _ D.initial_forest_weyl_nonzero)

theorem quartet_relabel_all(p:Chart S):
    (∏i:Fin N,∏j:Fin N,relativeChiral P.a P.b p.1
      ((D.actualUpper p∘S.upperColorEquiv D.upperRank) j/(D.actualLower p∘S.lowerColorEquiv D.lowerRank) i))=
      ∏i:S.LowerVertices,∏j:S.UpperVertices,relativeChiral P.a P.b p.1 (D.pairRatio i j p):=by
  simp only [Function.comp_apply]
  have E(i:Fin N):(∏j:Fin N,relativeChiral P.a P.b p.1
      (D.actualUpper p (S.upperColorEquiv D.upperRank j)/D.actualLower p (S.lowerColorEquiv D.lowerRank i)))=
      ∏j:S.UpperVertices,relativeChiral P.a P.b p.1 (D.pairRatio (S.lowerColorEquiv D.lowerRank i) j p):=
    Equiv.prod_comp (S.upperColorEquiv D.upperRank) (fun j:S.UpperVertices=>relativeChiral P.a P.b p.1
      (D.pairRatio (S.lowerColorEquiv D.lowerRank i) j p))
  simp_rw [E]
  exact Equiv.prod_comp (S.lowerColorEquiv D.lowerRank) (fun i:S.LowerVertices=>∏j:S.UpperVertices,relativeChiral P.a P.b p.1 (D.pairRatio i j p))

theorem exact_original_forest_handle(p:Chart S)(T:p.1≠0)
    (L:∀(c:C)(q:Fin (S.halfLength c)),D.primaryAt c q.val p≠0)
    (NA:∀c q,D.aNormal c q p.2≠0)(NB:∀c q,D.bNormal c q p.2≠0)
    (A:∀c q,D.aRatio c q p≠0)(B:∀c q,D.bRatio c q p≠0)
    (R:forestRegular (pairedMass P.a P.b p.1) (D.actualLower p) (D.actualUpper p))
    (Q:forestSolutions k P.τ (pairedMass P.a P.b p.1) (D.actualLower p) (D.actualUpper p))
    (W:IsUnit (D.regularMatrix p).det):
    handleElement k P.τ (pairedMass P.a P.b p.1)
      (D.actualLower p∘S.lowerColorEquiv D.lowerRank) (D.actualUpper p∘S.upperColorEquiv D.upperRank)=
      D.extendedForestHandle p:=by
  let x:=D.actualLower p∘S.lowerColorEquiv D.lowerRank
  let y:=D.actualUpper p∘S.upperColorEquiv D.upperRank
  have E:solutions k P.τ (pairedMass P.a P.b p.1) x y∧configurationRegular (pairedMass P.a P.b p.1) x y:=
    (S.actual_balanced_forest_is_original D.lowerRank D.upperRank k P.τ _ _ _).mpr ⟨Q,R⟩
  have J:=D.exact_original_forest_logdet p T L NA NB A B R W
  have M:=D.exact_all_forest_quartets p L NA NB A B
  rw [OddChain.arbitrary_rank_original_handle x y E.2.1 E.2.2.1 E.1,Fintype.card_fin]
  unfold x y
  rw [D.quartet_relabel_all,M,vectorWeyl_relabel_forest,vectorWeyl_relabel_forest,extendedForestHandle,←J]
  simp only [mul_pow,←pow_mul]
  rw [Nat.mul_comm (Fintype.card S.EdgeVertices) 2]
  ring

theorem actual_forest_handle_limit {G:ℂ→Normals S.halfLength}(Germ:D.GenuineForestGerm G):
    Tendsto (fun t=>handleElement k P.τ (pairedMass P.a P.b t)
      (D.actualLower (t,G t)∘S.lowerColorEquiv D.lowerRank)
      (D.actualUpper (t,G t)∘S.upperColorEquiv D.upperRank))
      (𝓝[≠](0:ℂ)) (𝓝 (D.extendedForestHandle (0,0))):=by
  let p(t:ℂ):Chart S:=(t,G t)
  have p0:p 0=(0,0):=by simp [p,Germ.1]
  have C:ContinuousAt p 0:=(analyticAt_id.prod Germ.2.1).continuousAt
  have T:Tendsto p (𝓝[≠](0:ℂ)) (𝓝 (0,0)):=by
    have H:=C.tendsto
    rw [p0] at H
    exact H.mono_left nhdsWithin_le_nhds
  have M:ContinuousAt (fun p=>(D.regularMatrix p).det) (0,0):=
    continuous_id.matrix_det.continuousAt.comp D.regularMatrix_continuous
  have W:∀ᶠt:ℂ in 𝓝[≠](0:ℂ),IsUnit (D.regularMatrix (p t)).det:=
    (T.eventually (M.eventually_ne D.regularMatrix_det_nonzero)).mono (fun _ h=>isUnit_iff_ne_zero.mpr h)
  have H:=(D.extendedForestHandle_continuous.tendsto.comp T)
  apply H.congr'
  have punct:∀ᶠt:ℂ in 𝓝[≠](0:ℂ),t≠0:=self_mem_nhdsWithin
  filter_upwards [punct,T.eventually D.chart_all_regular_near_zero,W,Germ.2.2] with t t0 Z W R
  obtain ⟨l,na,nb,a,b,_,_,_,_,_⟩:=Z
  exact (D.exact_original_forest_handle (p t) t0 l na nb a b R.2.1 R.1 W).symm

theorem actual_every_admissible_forest_has_nonzero_weight:
    ∃G:ℂ→Normals S.halfLength,D.GenuineForestGerm G∧D.extendedForestHandle (0,0)≠0∧
      Tendsto (fun t=>handleElement k P.τ (pairedMass P.a P.b t)
        (D.actualLower (t,G t)∘S.lowerColorEquiv D.lowerRank)
        (D.actualUpper (t,G t)∘S.upperColorEquiv D.upperRank))
        (𝓝[≠](0:ℂ)) (𝓝 (D.extendedForestHandle (0,0))):=by
  obtain ⟨G,H⟩:=D.genuine_forest_germ_exists
  exact ⟨G,H,D.extendedForestHandle_nonzero,D.actual_forest_handle_limit H⟩

#print axioms actual_every_admissible_forest_has_nonzero_weight
end ForestSeed
end AdS4CFT3.Twisted.CyclicSector.Star.Forest

