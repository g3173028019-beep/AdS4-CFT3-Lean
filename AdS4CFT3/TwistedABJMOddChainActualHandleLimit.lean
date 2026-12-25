import AdS4CFT3.TwistedABJMOddChainGenuineBetheBranch
import AdS4CFT3.TwistedABJMOddChainActualDeterminantLimit
import AdS4CFT3.TwistedABJMOddChainFullRankMeasure
/-! # The original universal genus-three handle of every odd-chain branch
The exact t^(4m) quartet factor cancels the square of the actual
signed t^(-2m) Jacobian. Cartan monomials cancel, the Weyl denominator
remains nonzero at the distinct limiting roots, and the true
(-1)^(N²) phase is retained. The resulting finite nonzero orbital
weight concerns this collision partition, not an assertion about the
complete Bethe sum, its absence of cancellations, or large-N dominance. -/
noncomputable section
open scoped Classical Matrix Topology
namespace AdS4CFT3.Twisted.CyclicSector.Star.OddChain
open Finset Complex Filter Matrix
namespace ChainSeed
variable {m k:ℕ}(D:ChainSeed m k)

def extendedOddHandle(p:Chart m):ℂ:=
  (-1:ℂ)^((m+1)^2)*(D.scaledDeterminant p)^2*D.scaledAllQuartets p/
    (vectorWeyl (D.actualLow p)*vectorWeyl (D.actualHigh p))^2

theorem initial_odd_weyl_nonzero:
    vectorWeyl (D.actualLow (0,0))*vectorWeyl (D.actualHigh (0,0))≠0:=
  mul_ne_zero (vector_weyl_nonzero_of_distinct _ D.lower_seed_injective D.actualLow_base_nz)
    (vector_weyl_nonzero_of_distinct _ D.upper_seed_injective D.actualHigh_base_nz)

private theorem finite_prod_continuous {E I:Type*}[TopologicalSpace E]
    {p:E}(S:Finset I)(f:I→E→ℂ)(H:∀i∈S,ContinuousAt (f i) p):
    ContinuousAt (fun t=>∏i∈S,f i t) p:=by
  classical
  induction S using Finset.induction_on with
  | empty=>simpa only [prod_empty] using (continuousAt_const (y:=(1:ℂ)) (x:=p))
  | insert i S hi ih=>
    simp only [prod_insert hi]
    exact (H i (mem_insert_self _ _)).mul (ih (fun j hj=>H j (mem_insert_of_mem hj)))

theorem vectorWeyl_chart_continuous (x:Chart m→Fin (m+1)→ℂ)
    (C:∀i,ContinuousAt (fun p=>x p i) (0,0))(N:∀i,x (0,0) i≠0):
    ContinuousAt (fun p=>vectorWeyl (x p)) (0,0):=by
  unfold vectorWeyl
  apply finite_prod_continuous univ
  intro i hi
  apply finite_prod_continuous univ
  intro j hj
  unfold vectorEntry
  by_cases E:j=i
  · simp only [if_pos E];exact continuousAt_const
  · simp only [if_neg E]
    exact continuousAt_const.sub ((C j).div (C i) (N i))

theorem extendedOddHandle_continuous:ContinuousAt D.extendedOddHandle (0,0):=by
  have L:=vectorWeyl_chart_continuous D.actualLow
    (fun i=>(D.actualLow_analytic i).continuousAt) D.actualLow_base_nz
  have U:=vectorWeyl_chart_continuous D.actualHigh
    (fun j=>(D.actualHigh_analytic j).continuousAt) D.actualHigh_base_nz
  unfold extendedOddHandle
  exact ((continuousAt_const.mul (D.scaledDeterminant_continuous.pow 2)).mul
    D.scaledAllQuartets_continuous).div ((L.mul U).pow 2) (pow_ne_zero _ D.initial_odd_weyl_nonzero)

theorem extendedOddHandle_nonzero:D.extendedOddHandle (0,0)≠0:=by
  unfold extendedOddHandle
  exact div_ne_zero
    (mul_ne_zero (mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
      (pow_ne_zero _ D.scaledDeterminant_nonzero)) D.scaledAllQuartets_nonzero)
    (pow_ne_zero _ D.initial_odd_weyl_nonzero)

theorem exact_original_odd_handle(p:Chart m)(T:p.1≠0)
    (A:∀j,D.aNormal j p.2≠0)(B:∀j,D.bNormal j p.2≠0)
    (RA:∀j,D.aRatio j p≠0)(RB:∀j,D.bRatio j p≠0)
    (R:configurationRegular (pairedMass D.a D.b p.1) (D.actualLow p) (D.actualHigh p))
    (S:solutions k D.τ (pairedMass D.a D.b p.1) (D.actualLow p) (D.actualHigh p))
    (W:IsUnit (D.regularMatrix p).det):
    handleElement k D.τ (pairedMass D.a D.b p.1) (D.actualLow p) (D.actualHigh p)=
      D.extendedOddHandle p:=by
  have Q:=D.actual_all_quartet_scaling p A B R.1 RA RB
  have J:=D.actual_original_logdet_scaling p T A B R.1 RA RB R W
  rw [arbitrary_rank_original_handle _ _ R.1 R.2.1 S,Fintype.card_fin]
  change (-1:ℂ)^((m+1)^2)*
    (originalLogJacobian (k:ℂ) (pairedMass D.a D.b p.1) (D.actualLow p) (D.actualHigh p)).det^2*
    (∏i:Fin (m+1),∏j:Fin (m+1),relativeChiral D.a D.b p.1 (D.offRatio i j p))/
      (vectorWeyl (D.actualLow p)*vectorWeyl (D.actualHigh p))^2=_
  rw [Q,extendedOddHandle,←J]
  simp only [mul_pow,←pow_mul]
  have E:2*m*2=4*m:=by ring
  rw [E]
  ring

theorem chart_normal_regular_near_zero:
    ∀ᶠp:Chart m in 𝓝 (0,0),
      (∀j,D.aNormal j p.2≠0)∧(∀j,D.bNormal j p.2≠0)∧
      (∀j,D.aRatio j p≠0)∧(∀j,D.bRatio j p≠0)∧IsUnit (D.regularMatrix p).det:=by
  have A(j:Fin m):ContinuousAt (fun p:Chart m=>D.aNormal j p.2) (0,0):=
    (D.aNormal_analytic j).continuousAt.comp_of_eq continuousAt_snd rfl
  have B(j:Fin m):ContinuousAt (fun p:Chart m=>D.bNormal j p.2) (0,0):=
    (D.bNormal_analytic j).continuousAt.comp_of_eq continuousAt_snd rfl
  have C:ContinuousAt (fun p=>(D.regularMatrix p).det) (0,0):=
    continuous_id.matrix_det.continuousAt.comp D.regularMatrix_continuous
  filter_upwards [eventually_all.mpr (fun j=>(A j).eventually_ne (D.aNormal_zero_ne j)),
    eventually_all.mpr (fun j=>(B j).eventually_ne (D.bNormal_zero_ne j)),
    eventually_all.mpr (fun j=>(D.aRatio_analytic j).continuousAt.eventually_ne (by rw [D.aRatio_zero_slice];exact D.na)),
    eventually_all.mpr (fun j=>(D.bRatio_analytic j).continuousAt.eventually_ne (by rw [D.bRatio_zero_slice];exact D.nb)),
    C.eventually_ne D.regularMatrix_det_nonzero] with p a b c d e
  exact ⟨a,b,c,d,isUnit_iff_ne_zero.mpr e⟩

theorem actual_odd_chain_handle_limit {G:ℂ→Normals m}(Germ:D.GenuineOddChainGerm G):
    Tendsto (fun t=>handleElement k D.τ (pairedMass D.a D.b t) (D.actualLow (t,G t)) (D.actualHigh (t,G t)))
      (𝓝[≠](0:ℂ)) (𝓝 (D.extendedOddHandle (0,0))):=by
  let P(t:ℂ):Chart m:=(t,G t)
  have P0:P 0=(0,0):=by simp [P,Germ.1]
  have PC:ContinuousAt P 0:=(analyticAt_id.prod Germ.2.1).continuousAt
  have PT:Tendsto P (𝓝[≠](0:ℂ)) (𝓝 (0,0)):=by
    have C:=PC.tendsto
    rw [P0] at C
    exact C.mono_left nhdsWithin_le_nhds
  have ev:∀ᶠt:ℂ in 𝓝[≠](0:ℂ),
      (∀j,D.aNormal j (P t).2≠0)∧(∀j,D.bNormal j (P t).2≠0)∧
      (∀j,D.aRatio j (P t)≠0)∧(∀j,D.bRatio j (P t)≠0)∧IsUnit (D.regularMatrix (P t)).det:=
    PT.eventually D.chart_normal_regular_near_zero
  have Punc:∀ᶠt:ℂ in 𝓝[≠](0:ℂ),t≠0:=self_mem_nhdsWithin
  have E:(fun t=>D.extendedOddHandle (P t))=ᶠ[𝓝[≠](0:ℂ)]
      (fun t=>handleElement k D.τ (pairedMass D.a D.b t) (D.actualLow (P t)) (D.actualHigh (P t))):=by
    filter_upwards [ev,Germ.2.2,Punc] with t A B T
    exact (D.exact_original_odd_handle (P t) T A.1 A.2.1 A.2.2.1 A.2.2.2.1 B.2.1 B.1 A.2.2.2.2).symm
  exact (D.extendedOddHandle_continuous.tendsto.comp PT).congr' E

theorem every_admissible_odd_chain_has_surviving_orbital_weight:
    ∃G:ℂ→Normals m,D.GenuineOddChainGerm G∧D.extendedOddHandle (0,0)≠0∧
      Tendsto (fun t=>handleElement k D.τ (pairedMass D.a D.b t) (D.actualLow (t,G t)) (D.actualHigh (t,G t)))
        (𝓝[≠](0:ℂ)) (𝓝 (D.extendedOddHandle (0,0))):=by
  obtain ⟨G,H⟩:=D.genuine_odd_chain_germ_exists
  exact ⟨G,H,D.extendedOddHandle_nonzero,D.actual_odd_chain_handle_limit H⟩

#print axioms every_admissible_odd_chain_has_surviving_orbital_weight
end ChainSeed
end AdS4CFT3.Twisted.CyclicSector.Star.OddChain

