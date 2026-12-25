import AdS4CFT3.TwistedABJMForestTrueBoundarySystem
/-! # Actual analytic regular finite ABJM vacua from any admissible forest
This is the punctured nonlinear solution theorem, not merely
polynomialized equations or a formal boundary configuration.
All original numerator and denominator factors are nonzero since
the regularized nonzero matter ratios equal the genuine ratios.
The separately labeled finite colors are transported to Fin N
through exact cardinality equivalences. -/
noncomputable section
open scoped Classical Topology
namespace AdS4CFT3.Twisted.CyclicSector.Star.Forest
open Complex Finset Filter
namespace ForestSeed
variable {N k:ℕ}{C:Type*}[Fintype C]{P:Parameters N k}{S:Shape C}(D:ForestSeed P S)

theorem physicalSystem_primary_rows {p:Chart S}(H:D.physicalSystem p=0)(c:C)(i:Fin (S.halfLength c+1)):
    D.primaryRegularized c i p=1:=by
  refine Fin.cases ?_ (fun j=>?_) i
  · exact sub_eq_zero.mp (congrFun H ⟨c,rootLabel (S.halfLength c)⟩)
  · exact sub_eq_zero.mp (congrFun H ⟨c,leftLabel j⟩)

theorem physicalSystem_secondary_rows {p:Chart S}(H:D.physicalSystem p=0)(c:C)(j:Fin (S.halfLength c)):
    D.secondaryRegularized c j p=1:=
  sub_eq_zero.mp (congrFun H ⟨c,rightLabel j⟩)

theorem physicalSystem_all_lower_upper {p:Chart S}(H:D.physicalSystem p=0):
    (∀i,D.lowRegularized i p=1)∧(∀j,D.highRegularized j p=1):=by
  constructor
  · rintro ⟨c,i⟩
    by_cases E:S.excess c=.left
    · have I:i.val<S.halfLength c+1:=by simpa [Shape.lowerSize,E] using i.isLt
      let j:Fin (S.halfLength c+1):=⟨i.val,I⟩
      have Z:=D.physicalSystem_primary_rows H c j
      simp only [primaryRegularized,dif_pos E] at Z
      exact Z
    · have R:S.excess c=.right:=by cases Z:S.excess c <;>simp_all
      have I:i.val<S.halfLength c:=by simpa [Shape.lowerSize,R] using i.isLt
      let j:Fin (S.halfLength c):=⟨i.val,I⟩
      have Z:=D.physicalSystem_secondary_rows H c j
      simp only [secondaryRegularized,dif_neg E] at Z
      exact Z
  · rintro ⟨c,i⟩
    by_cases E:S.excess c=.left
    · have I:i.val<S.halfLength c:=by simpa [Shape.upperSize,E] using i.isLt
      let j:Fin (S.halfLength c):=⟨i.val,I⟩
      have Z:=D.physicalSystem_secondary_rows H c j
      simp only [secondaryRegularized,dif_pos E] at Z
      exact Z
    · have R:S.excess c=.right:=by cases Z:S.excess c <;>simp_all
      have I:i.val<S.halfLength c+1:=by simpa [Shape.upperSize,R] using i.isLt
      let j:Fin (S.halfLength c+1):=⟨i.val,I⟩
      have Z:=D.physicalSystem_primary_rows H c j
      simp only [primaryRegularized,dif_neg E] at Z
      exact Z

theorem actual_original_forest_rows (p:Chart S)(T:p.1≠0)
    (L:∀(c:C)(j:Fin (S.halfLength c)),D.primaryAt c j.val p≠0)
    (NA:∀c j,D.aNormal c j p.2≠0)(NB:∀c j,D.bNormal c j p.2≠0)
    (RA:∀c j,D.aRatio c j p≠0)(RB:∀c j,D.bRatio c j p≠0)
    (X:∀i,D.actualLower p i≠0)(Y:∀j,D.actualUpper p j≠0)
    (M:∀i j,D.regularizedLink i j p≠0)(E:D.physicalSystem p=0):
    forestSolutions k P.τ (pairedMass P.a P.b p.1) (D.actualLower p) (D.actualUpper p)∧
    forestRegular (pairedMass P.a P.b p.1) (D.actualLower p) (D.actualUpper p):=by
  have H(i:S.LowerVertices)(j:S.UpperVertices):
      matter (pairedMass P.a P.b p.1) (D.actualUpper p j/D.actualLower p i)=D.regularizedLink i j p:=
    D.regularizedLink_matches_physical i j p T L NA NB RA RB
  obtain ⟨A,B⟩:=D.physicalSystem_all_lower_upper E
  constructor
  · constructor
    · intro i
      unfold lowForestRow
      simp_rw [H]
      exact A i
    · intro j
      unfold highForestRow
      simp_rw [H]
      exact B j
  · refine ⟨X,Y,fun i j=>?_⟩
    have R:matter (pairedMass P.a P.b p.1) (D.actualUpper p j/D.actualLower p i)≠0:=by
      rw [H];exact M i j
    unfold regular
    constructor
    · intro Z;apply R;simp [matter,Z]
    · intro Z;apply R;simp [matter,Z]

private theorem finite_injectivity_near_origin {E I:Type*}[TopologicalSpace E][Fintype I]
    {p:E}(f:E→I→ℂ)(H:∀i,ContinuousAt (fun t=>f t i) p)(I0:Function.Injective (f p)):
    ∀ᶠt:E in 𝓝 p,Function.Injective (f t):=by
  have E(i j:I):∀ᶠt:E in 𝓝 p,f t i=f t j→i=j:=by
    by_cases h:i=j
    · exact .of_forall (fun _ _=>h)
    · filter_upwards [((H i).sub (H j)).eventually_ne (sub_ne_zero.mpr (I0.ne h))] with t D E
      exact False.elim (D (sub_eq_zero.mpr E))
  filter_upwards [eventually_all.mpr (fun i=>eventually_all.mpr (E i))] with t Ht
  exact fun ⦃i j⦄=>Ht i j

/-- All normal, physical and scattering coordinates remain nonzero
in one common chart neighborhood. This uses finiteness of the
entire forest and no uniformity in N. -/
theorem chart_all_regular_near_zero:
    ∀ᶠp:Chart S in 𝓝 (0,0),
      (∀(c:C)(j:Fin (S.halfLength c)),D.primaryAt c j.val p≠0)∧
      (∀c j,D.aNormal c j p.2≠0)∧(∀c j,D.bNormal c j p.2≠0)∧
      (∀c j,D.aRatio c j p≠0)∧(∀c j,D.bRatio c j p≠0)∧
      (∀i,D.actualLower p i≠0)∧(∀j,D.actualUpper p j≠0)∧
      (∀i j,D.regularizedLink i j p≠0)∧
      Function.Injective (D.actualLower p)∧Function.Injective (D.actualUpper p):=by
  have L:∀ᶠp:Chart S in 𝓝 (0,0),∀(c:C)(j:Fin (S.halfLength c)),D.primaryAt c j.val p≠0:=
    eventually_all.mpr (fun c=>eventually_all.mpr (fun j=>
      (D.primaryAt_analytic c j.val).continuousAt.eventually_ne (by
        rw [D.primaryAt_zero_slice c j.isLt.le];simp [D.primarySeed_nonzero c j.val])))
  have NA:∀ᶠp:Chart S in 𝓝 (0,0),∀c j,D.aNormal c j p.2≠0:=
    eventually_all.mpr (fun c=>eventually_all.mpr (fun j=>
      ((D.aNormal_analytic c j).continuousAt.comp_of_eq continuousAt_snd rfl).eventually_ne (D.aNormal_zero_ne c j)))
  have NB:∀ᶠp:Chart S in 𝓝 (0,0),∀c j,D.bNormal c j p.2≠0:=
    eventually_all.mpr (fun c=>eventually_all.mpr (fun j=>
      ((D.bNormal_analytic c j).continuousAt.comp_of_eq continuousAt_snd rfl).eventually_ne (D.bNormal_zero_ne c j)))
  have RA:∀ᶠp:Chart S in 𝓝 (0,0),∀c j,D.aRatio c j p≠0:=
    eventually_all.mpr (fun c=>eventually_all.mpr (fun j=>
      (D.aRatio_analytic c j).continuousAt.eventually_ne (by rw [D.aRatio_zero_slice];exact P.a_ne)))
  have RB:∀ᶠp:Chart S in 𝓝 (0,0),∀c j,D.bRatio c j p≠0:=
    eventually_all.mpr (fun c=>eventually_all.mpr (fun j=>
      (D.bRatio_analytic c j).continuousAt.eventually_ne (by rw [D.bRatio_zero_slice];exact P.b_ne)))
  have X:∀ᶠp:Chart S in 𝓝 (0,0),∀i,D.actualLower p i≠0:=
    eventually_all.mpr (fun i=>(D.actualLower_analytic i).continuousAt.eventually_ne (D.actualLower_base_nonzero i))
  have Y:∀ᶠp:Chart S in 𝓝 (0,0),∀j,D.actualUpper p j≠0:=
    eventually_all.mpr (fun j=>(D.actualUpper_analytic j).continuousAt.eventually_ne (D.actualUpper_base_nonzero j))
  have M:∀ᶠp:Chart S in 𝓝 (0,0),∀i j,D.regularizedLink i j p≠0:=
    eventually_all.mpr (fun i=>eventually_all.mpr (fun j=>
      (D.regularizedLink_analytic i j).continuousAt.eventually_ne (D.regularizedLink_base_nonzero i j)))
  have IL:=finite_injectivity_near_origin D.actualLower (fun i=>(D.actualLower_analytic i).continuousAt) D.actualLower_base_injective
  have IU:=finite_injectivity_near_origin D.actualUpper (fun j=>(D.actualUpper_analytic j).continuousAt) D.actualUpper_base_injective
  filter_upwards [L,NA,NB,RA,RB,X,Y,M,IL,IU] with p l a b ra rb x y m il iu
  exact ⟨l,a,b,ra,rb,x,y,m,il,iu⟩

def GenuineForestGerm(G:ℂ→Normals S.halfLength):Prop:=
  G 0=0∧AnalyticAt ℂ G 0∧
  ∀ᶠt:ℂ in 𝓝[≠](0:ℂ),
    let p:Chart S:=(t,G t)
    forestSolutions k P.τ (pairedMass P.a P.b t) (D.actualLower p) (D.actualUpper p)∧
    forestRegular (pairedMass P.a P.b t) (D.actualLower p) (D.actualUpper p)∧
    Function.Injective (D.actualLower p)∧Function.Injective (D.actualUpper p)

theorem genuine_forest_germ_exists:∃G:ℂ→Normals S.halfLength,D.GenuineForestGerm G:=by
  obtain ⟨G,G0,GA,E⟩:=D.actual_analytic_forest_system
  let p(t:ℂ):Chart S:=(t,G t)
  have p0:p 0=(0,0):=by simp [p,G0]
  have C:AnalyticAt ℂ p 0:=analyticAt_id.prod GA
  have T:Tendsto p (𝓝[≠](0:ℂ)) (𝓝 (0,0)):=by
    have H:=C.continuousAt.tendsto
    rw [p0] at H
    exact H.mono_left nhdsWithin_le_nhds
  have punct:∀ᶠt:ℂ in 𝓝[≠](0:ℂ),t≠0:=self_mem_nhdsWithin
  refine ⟨G,G0,GA,?_⟩
  filter_upwards [punct,T.eventually D.chart_all_regular_near_zero,E.filter_mono nhdsWithin_le_nhds] with t ht H Eq
  obtain ⟨l,a,b,ra,rb,x,y,m,il,iu⟩:=H
  obtain ⟨rows,regular⟩:=D.actual_original_forest_rows (p t) ht l a b ra rb x y m Eq
  exact ⟨rows,regular,il,iu⟩

theorem actual_rank_N_forest_branch:
    ∃x y:ℂ→Fin N→ℂ,AnalyticAt ℂ x 0∧AnalyticAt ℂ y 0∧
      x 0=D.lowerRoot∘S.lowerColorEquiv D.lowerRank∧
      y 0=D.upperRoot∘S.upperColorEquiv D.upperRank∧
      ∀ᶠt:ℂ in 𝓝[≠](0:ℂ),
        solutions k P.τ (pairedMass P.a P.b t) (x t) (y t)∧
        configurationRegular (pairedMass P.a P.b t) (x t) (y t)∧
        Function.Injective (x t)∧Function.Injective (y t):=by
  obtain ⟨G,G0,GA,H⟩:=D.genuine_forest_germ_exists
  let p(t:ℂ):Chart S:=(t,G t)
  have p0:p 0=(0,0):=by simp [p,G0]
  have C:AnalyticAt ℂ p 0:=analyticAt_id.prod GA
  let x(t:ℂ):Fin N→ℂ:=D.actualLower (p t)∘S.lowerColorEquiv D.lowerRank
  let y(t:ℂ):Fin N→ℂ:=D.actualUpper (p t)∘S.upperColorEquiv D.upperRank
  have X:AnalyticAt ℂ x 0:=by
    apply AnalyticAt.pi;intro i
    exact (D.actualLower_analytic (S.lowerColorEquiv D.lowerRank i)).comp_of_eq C p0
  have Y:AnalyticAt ℂ y 0:=by
    apply AnalyticAt.pi;intro j
    exact (D.actualUpper_analytic (S.upperColorEquiv D.upperRank j)).comp_of_eq C p0
  refine ⟨x,y,X,Y,?_,?_,?_⟩
  · funext i;unfold x;rw [p0];exact D.actualLower_zero _
  · funext j;unfold y;rw [p0];exact D.actualUpper_zero _
  · filter_upwards [H] with t E
    have R:solutions k P.τ (pairedMass P.a P.b t) (x t) (y t)∧
           configurationRegular (pairedMass P.a P.b t) (x t) (y t):=
      (S.actual_balanced_forest_is_original D.lowerRank D.upperRank k P.τ _ _ _).mpr ⟨E.1,E.2.1⟩
    exact ⟨R.1,R.2,E.2.2.1.comp (S.lowerColorEquiv D.lowerRank).injective,
      E.2.2.2.comp (S.upperColorEquiv D.upperRank).injective⟩

#print axioms genuine_forest_germ_exists
#print axioms actual_rank_N_forest_branch
end ForestSeed
end AdS4CFT3.Twisted.CyclicSector.Star.Forest

