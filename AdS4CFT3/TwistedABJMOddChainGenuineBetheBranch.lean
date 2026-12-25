import AdS4CFT3.TwistedABJMOddChainPhysicalIFT
/-! # Arbitrary finite odd chain of genuine ABJM Bethe vacua
For N=m+1, the left-excess chain and one upper spectator extend to
analytic roots of every original microscopic Bethe equation for
punctured small balanced mass. The all-pair numerator/denominator
regularity follows from nonvanishing of the regularized matter,
not merely from polynomialized Bethe equations. -/
noncomputable section
open scoped Classical Topology
namespace AdS4CFT3.Twisted.CyclicSector.Star.OddChain
open Finset Complex Filter
namespace ChainSeed
variable {m k:ℕ}(D:ChainSeed m k)

theorem boundaryLink_nonzero (i j:Fin (m+1))(v:Normals m):
    D.boundaryLink i j v≠0:=by
  unfold boundaryLink
  by_cases h:j.val<m
  · simp only [dif_pos h]
    by_cases A:i.val=j.val
    · simp only [if_pos A,edgeAValue]
      exact mul_ne_zero (D.left_boundary_nonzero _) (Complex.exp_ne_zero _)
    · simp only [if_neg A]
      by_cases B:i.val=j.val+1
      · simp only [if_pos B,edgeBValue]
        exact mul_ne_zero (D.right_boundary_nonzero _) (Complex.exp_ne_zero _)
      · simp only [if_neg B];exact one_ne_zero
  · simp only [dif_neg h];exact one_ne_zero

theorem regularizedLink_base_nonzero(i j:Fin (m+1)):
    D.regularizedLink i j (0,0)≠0:=by
  have E: D.regularizedLink i j (0,0)=D.boundaryLink i j 0:=
    (D.regularizedLink_matches_boundary_near_zero i j).eq_of_nhds
  rw [E]
  exact D.boundaryLink_nonzero i j 0

theorem lower_seed_injective:Function.Injective (D.actualLow (0,0)):=by
  intro i j E
  rw [D.actualLow_zero,D.actualLow_zero] at E
  exact Fin.ext (D.seedLow_injective E)

theorem upper_seed_injective:Function.Injective (D.actualHigh (0,0)):=by
  intro i
  refine Fin.lastCases ?_ (fun i'=>?_) i
  · intro j
    refine Fin.lastCases (fun _=>rfl) (fun j'=>?_) j
    intro H
    rw [D.actualHigh_zero_spectator,D.actualHigh_zero_chain] at H
    have R:D.z/D.seedLow j'.val=D.a:=by rw [H,D.seed_edge_A]
    exact False.elim (D.spectator_excludes_A j'.isLt.le R)
  · intro j
    refine Fin.lastCases ?_ (fun j'=>?_) j
    · intro E
      rw [D.actualHigh_zero_chain,D.actualHigh_zero_spectator] at E
      have R:D.z/D.seedLow i'.val=D.a:=by rw [←E,D.seed_edge_A]
      exact False.elim (D.spectator_excludes_A i'.isLt.le R)
    · intro H
      rw [D.actualHigh_zero_chain,D.actualHigh_zero_chain] at H
      exact congrArg Fin.castSucc (Fin.ext (D.seedHigh_injective H))

theorem continuous_finite_separation {I:Type*}[Fintype I]
    (f:ℂ→I→ℂ)(C:∀i,ContinuousAt (fun t=>f t i) 0)
    (B:Function.Injective (f 0)):
    ∀ᶠt:ℂ in 𝓝 0,Function.Injective (f t):=by
  have E(i j:I):∀ᶠt:ℂ in 𝓝 0,f t i=f t j→i=j:=by
    by_cases h:i=j
    · exact .of_forall (fun _ _=>h)
    · filter_upwards [((C i).sub (C j)).eventually_ne (sub_ne_zero.mpr (B.ne h))] with t H e
      exact False.elim (H (sub_eq_zero.mpr e))
  filter_upwards [eventually_all.mpr (fun i=>eventually_all.mpr (E i))] with t H
  exact fun ⦃i j⦄=>H i j

theorem physicalSystem_all_rows {p:Chart m}(E:D.physicalSystem p=0):
    (∀i,D.regularizedLow i p=1)∧(∀j,D.regularizedHigh j p=1):=by
  constructor
  · intro i
    refine Fin.cases ?_ (fun i'=>?_) i
    · exact sub_eq_zero.mp (congrFun E (rootLabel m))
    · exact sub_eq_zero.mp (congrFun E (leftEdge i'))
  · intro j
    refine Fin.lastCases ?_ (fun j'=>?_) j
    · exact sub_eq_zero.mp (congrFun E (spectatorLabel m))
    · exact sub_eq_zero.mp (congrFun E (rightEdge j'))

theorem actual_regularized_rows_solve (p:Chart m)(T:p.1≠0)
    (A:∀j,D.aNormal j p.2≠0)(B:∀j,D.bNormal j p.2≠0)
    (L:∀i,D.actualLow p i≠0)(U:∀j,D.actualHigh p j≠0)
    (RA:∀j,D.aRatio j p≠0)(RB:∀j,D.bRatio j p≠0)
    ( M:∀i j,D.regularizedLink i j p≠0)(E:D.physicalSystem p=0):
    solutions k D.τ (pairedMass D.a D.b p.1) (D.actualLow p) (D.actualHigh p)∧
      configurationRegular (pairedMass D.a D.b p.1) (D.actualLow p) (D.actualHigh p):=by
  have H(i j:Fin (m+1)):matter (pairedMass D.a D.b p.1) (D.actualHigh p j/D.actualLow p i)=
      D.regularizedLink i j p:=D.regularizedLink_matches_physical p T A B L RA RB i j
  obtain ⟨EL,EU⟩:=D.physicalSystem_all_rows E
  constructor
  · constructor
    · intro i
      unfold lowRow
      simp_rw [H]
      exact EL i
    · intro j
      unfold highRow
      simp_rw [H]
      exact EU j
  · refine ⟨L,U,fun i j=>?_⟩
    have R: matter (pairedMass D.a D.b p.1) (D.actualHigh p j/D.actualLow p i)≠0:=by rw [H];exact M i j
    unfold regular
    constructor
    · intro Q
      apply R
      simp [matter,Q]
    · intro Q
      apply R
      simp [matter,Q]

def GenuineOddChainGerm(G:ℂ→Normals m):Prop:=
  G 0=0 ∧ AnalyticAt ℂ G 0 ∧
  ∀ᶠ t:ℂ in 𝓝[≠](0:ℂ),
    let p:Chart m:=(t,G t)
    solutions k D.τ (pairedMass D.a D.b t) (D.actualLow p) (D.actualHigh p)∧
    configurationRegular (pairedMass D.a D.b t) (D.actualLow p) (D.actualHigh p)∧
    Function.Injective (D.actualLow p)∧Function.Injective (D.actualHigh p)

set_option maxHeartbeats 600000 in
theorem genuine_odd_chain_germ_exists:∃G:ℂ→Normals m,D.GenuineOddChainGerm G:=by
  obtain ⟨G,G0,GA,E⟩:=D.actual_odd_chain_analytic_system
  let P(t:ℂ):Chart m:=(t,G t)
  have P0:P 0=(0,0):=by simp [P,G0]
  have C:AnalyticAt ℂ P 0:=analyticAt_id.prod GA
  have L(i:Fin (m+1)):ContinuousAt (fun t=>D.actualLow (P t) i) 0:=
    ((D.actualLow_analytic i).comp_of_eq C P0).continuousAt
  have U(j:Fin (m+1)):ContinuousAt (fun t=>D.actualHigh (P t) j) 0:=
    ((D.actualHigh_analytic j).comp_of_eq C P0).continuousAt
  have A(j:Fin m):ContinuousAt (fun t=>D.aNormal j (G t)) 0:=
    ((D.aNormal_analytic j).comp_of_eq GA G0).continuousAt
  have B(j:Fin m):ContinuousAt (fun t=>D.bNormal j (G t)) 0:=
    ((D.bNormal_analytic j).comp_of_eq GA G0).continuousAt
  have R(j:Fin m):ContinuousAt (fun t=>D.aRatio j (P t)) 0:=
    ((D.aRatio_analytic j).comp_of_eq C P0).continuousAt
  have S(j:Fin m):ContinuousAt (fun t=>D.bRatio j (P t)) 0:=
    ((D.bRatio_analytic j).comp_of_eq C P0).continuousAt
  have M(i j:Fin (m+1)):ContinuousAt (fun t=>D.regularizedLink i j (P t)) 0:=
    ((D.regularizedLink_analytic i j).comp_of_eq C P0).continuousAt
  have AL:∀ᶠt:ℂ in 𝓝 0,∀i,D.actualLow (P t) i≠0:=
    eventually_all.mpr (fun i=>(L i).eventually_ne (by rw [P0];exact D.actualLow_base_nz i))
  have AU:∀ᶠt:ℂ in 𝓝 0,∀j,D.actualHigh (P t) j≠0:=
    eventually_all.mpr (fun j=>(U j).eventually_ne (by rw [P0];exact D.actualHigh_base_nz j))
  have AN:∀ᶠt:ℂ in 𝓝 0,∀j,D.aNormal j (G t)≠0:=
    eventually_all.mpr (fun j=>(A j).eventually_ne (by rw [G0];exact D.aNormal_zero_ne j))
  have BN:∀ᶠt:ℂ in 𝓝 0,∀j,D.bNormal j (G t)≠0:=
    eventually_all.mpr (fun j=>(B j).eventually_ne (by rw [G0];exact D.bNormal_zero_ne j))
  have AR:∀ᶠt:ℂ in 𝓝 0,∀j,D.aRatio j (P t)≠0:=
    eventually_all.mpr (fun j=>(R j).eventually_ne (by rw [P0,D.aRatio_zero_slice];exact D.na))
  have BR:∀ᶠt:ℂ in 𝓝 0,∀j,D.bRatio j (P t)≠0:=
    eventually_all.mpr (fun j=>(S j).eventually_ne (by rw [P0,D.bRatio_zero_slice];exact D.nb))
  have ME:∀ᶠt:ℂ in 𝓝 0,∀i j,D.regularizedLink i j (P t)≠0:=
    eventually_all.mpr (fun i=>eventually_all.mpr
      (fun j=>(M i j).eventually_ne (by rw [P0];exact D.regularizedLink_base_nonzero i j)))
  have IL:∀ᶠt:ℂ in 𝓝 0,Function.Injective (D.actualLow (P t)):=
    continuous_finite_separation _ L (by rw [P0];exact D.lower_seed_injective)
  have IU:∀ᶠt:ℂ in 𝓝 0,Function.Injective (D.actualHigh (P t)):=
    continuous_finite_separation _ U (by rw [P0];exact D.upper_seed_injective)
  have Punc:∀ᶠt:ℂ in 𝓝[≠](0:ℂ),t≠0:=self_mem_nhdsWithin
  refine ⟨G,G0,GA,?_⟩
  filter_upwards [Punc,AL.filter_mono nhdsWithin_le_nhds,AU.filter_mono nhdsWithin_le_nhds,
    AN.filter_mono nhdsWithin_le_nhds,BN.filter_mono nhdsWithin_le_nhds,
    AR.filter_mono nhdsWithin_le_nhds,BR.filter_mono nhdsWithin_le_nhds,
    ME.filter_mono nhdsWithin_le_nhds,IL.filter_mono nhdsWithin_le_nhds,
    IU.filter_mono nhdsWithin_le_nhds,E.filter_mono nhdsWithin_le_nhds] with t T L U A B R S M IL IU H
  obtain ⟨rows,reg⟩:=D.actual_regularized_rows_solve (P t) T A B L U R S M H
  exact ⟨rows,reg,IL,IU⟩

#print axioms genuine_odd_chain_germ_exists
end ChainSeed
end AdS4CFT3.Twisted.CyclicSector.Star.OddChain

