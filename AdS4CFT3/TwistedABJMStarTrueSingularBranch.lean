import AdS4CFT3.TwistedABJMStarPhysicalEquations
/-! # Regular original Bethe branches whose endpoint is genuinely singular
The analytic branch produced in the resolved chart gives a regular
rank-two Bethe vacuum for every sufficiently small *nonzero* complex
balanced mass. Its two chiral ratios at t=0 are exactly a and b. Thus
the branch cannot be counted by continuation of the regular reciprocal
occupations. This is a finite-level statement, distinct from assertions
about the summed handle weight or black-hole dominance. -/
noncomputable section
open scoped Classical Topology
namespace AdS4CFT3.Twisted.CyclicSector.Star
open Finset Complex Filter
namespace CollisionData
variable {k:ℕ}(D:CollisionData k)

theorem physical_coordinates_analytic:
    AnalyticAt ℂ D.physicalLow (0,0) ∧ AnalyticAt ℂ D.physicalHigh (0,0):=by
  obtain ⟨cy,cz,nA,nB,rA,rB,sA,sB⟩:=D.all_coordinates_analytic
  constructor
  · apply AnalyticAt.pi;intro i;fin_cases i
    · change AnalyticAt ℂ (fun p=>D.cy p.2/D.rA p) (0,0)
      exact cy.div rA (by simpa only [rA_slice] using D.na)
    · change AnalyticAt ℂ (fun p=>D.cy p.2/D.rB p) (0,0)
      exact cy.div rB (by simpa only [rB_slice] using D.nb)
  · apply AnalyticAt.pi;intro i;fin_cases i
    · exact cy
    · exact cz

private theorem finite_two_distinct (f:Fin 2→ℂ)(H:f 0≠f 1):Function.Injective f:=by
  intro i j e;fin_cases i <;>fin_cases j <;>first | rfl | exact False.elim (H e) | exact False.elim (H e.symm)

def PhysicalResolvedGerm (G:ℂ→NormalSpace):Prop:=
    G 0=0 ∧ AnalyticAt ℂ G 0 ∧
    ∀ᶠt:ℂ in 𝓝[≠] (0:ℂ),let p:CollisionSpace:=(t,G t)
      solutions k D.τ (pairedMass D.a D.b t) (D.physicalLow p) (D.physicalHigh p) ∧
      configurationRegular (pairedMass D.a D.b t) (D.physicalLow p) (D.physicalHigh p) ∧
      Function.Injective (D.physicalLow p) ∧ Function.Injective (D.physicalHigh p)

theorem actual_resolved_physical_germ_exists:∃G:ℂ→NormalSpace,D.PhysicalResolvedGerm G:=by
  obtain ⟨G,G0,GA,GE⟩:=D.actual_analytic_resolution
  let P(t:ℂ):CollisionSpace:=(t,G t)
  have P0:P 0=(0,0):=by simp [P,G0]
  have PA:AnalyticAt ℂ P 0:=analyticAt_id.prod GA
  have L:AnalyticAt ℂ (fun t=>D.physicalLow (P t)) 0:=D.physical_coordinates_analytic.1.comp_of_eq PA P0
  have U:AnalyticAt ℂ (fun t=>D.physicalHigh (P t)) 0:=D.physical_coordinates_analytic.2.comp_of_eq PA P0
  have baseL:(fun t=>D.physicalLow (P t)) 0=![D.y₀/D.a,D.y₀/D.b]:=by
    change D.physicalLow (P 0)=_;rw [P0,D.actual_roots_at_origin.1]
  have baseU:(fun t=>D.physicalHigh (P t)) 0=![D.y₀,D.z₀]:=by
    change D.physicalHigh (P 0)=_;rw [P0,D.actual_roots_at_origin.2]
  obtain ⟨cy,cz,nA,nB,rA,rB,sA,sB⟩:=D.all_coordinates_analytic
  have ca:ContinuousAt (fun t=>D.nA (P t).2) 0:=(nA.comp_of_eq PA P0).continuousAt
  have cb:ContinuousAt (fun t=>D.nB (P t).2) 0:=(nB.comp_of_eq PA P0).continuousAt
  have ra:ContinuousAt (fun t=>D.rA (P t)) 0:=(rA.comp_of_eq PA P0).continuousAt
  have rb:ContinuousAt (fun t=>D.rB (P t)) 0:=(rB.comp_of_eq PA P0).continuousAt
  have sa:ContinuousAt (fun t=>D.sA (P t)) 0:=(sA.comp_of_eq PA P0).continuousAt
  have sb:ContinuousAt (fun t=>D.sB (P t)) 0:=(sB.comp_of_eq PA P0).continuousAt
  have nr:∀ᶠt:ℂ in 𝓝 0,D.nA (P t).2≠0 ∧ D.nB (P t).2≠0 ∧ D.rA (P t)≠0 ∧ D.rB (P t)≠0:=by
    filter_upwards [ca.eventually_ne (by simpa only [P0,nA_zero] using D.normalA),
      cb.eventually_ne (by simpa only [P0,nB_zero] using D.normalB),
      ra.eventually_ne (by simpa only [P0,rA_slice] using D.na),
      rb.eventually_ne (by simpa only [P0,rB_slice] using D.nb)] with t A B C E
    exact ⟨A,B,C,E⟩
  have divs:∀ᶠt:ℂ in 𝓝 0,D.rA (P t)≠D.b ∧ D.rB (P t)≠D.a ∧
      D.sA (P t)≠D.a ∧ D.sA (P t)≠D.b ∧ D.sB (P t)≠D.a ∧ D.sB (P t)≠D.b:=by
    filter_upwards [ra.eventually_ne (by simpa only [P0,rA_slice] using D.distinct),
      rb.eventually_ne (by simpa only [P0,rB_slice] using D.distinct.symm),
      sa.eventually_ne (by simpa only [P0,sA_zero] using D.specAa),
      sa.eventually_ne (by simpa only [P0,sA_zero] using D.specAb),
      sb.eventually_ne (by simpa only [P0,sB_zero] using D.specBa),
      sb.eventually_ne (by simpa only [P0,sB_zero] using D.specBb)] with t A B C E Q W
    exact ⟨A,B,C,E,Q,W⟩
  have Lc(i:Fin 2):ContinuousAt (fun t=>D.physicalLow (P t) i) 0:=(continuous_apply i).continuousAt.comp L.continuousAt
  have Uc(i:Fin 2):ContinuousAt (fun t=>D.physicalHigh (P t) i) 0:=(continuous_apply i).continuousAt.comp U.continuousAt
  have distinct:∀ᶠt:ℂ in 𝓝 0,Function.Injective (D.physicalLow (P t))∧Function.Injective (D.physicalHigh (P t)):=by
    have l0:D.physicalLow (P 0) 0-D.physicalLow (P 0) 1≠0:=by
      rw [P0,D.actual_roots_at_origin.1];exact sub_ne_zero.mpr D.distinct_initial_roots.1
    have u0:D.physicalHigh (P 0) 0-D.physicalHigh (P 0) 1≠0:=by
      rw [P0,D.actual_roots_at_origin.2];exact sub_ne_zero.mpr D.distinct_initial_roots.2
    filter_upwards [((Lc 0).sub (Lc 1)).eventually_ne l0,((Uc 0).sub (Uc 1)).eventually_ne u0] with t A B
    exact ⟨finite_two_distinct _ (sub_ne_zero.mp A),finite_two_distinct _ (sub_ne_zero.mp B)⟩
  have punct:∀ᶠt:ℂ in 𝓝[≠] (0:ℂ),t≠0:=self_mem_nhdsWithin
  have E:∀ᶠt:ℂ in 𝓝 0,D.system (P t)=0:=GE
  refine ⟨G,G0,GA,?_⟩
  filter_upwards [punct,nr.filter_mono nhdsWithin_le_nhds,divs.filter_mono nhdsWithin_le_nhds,
      E.filter_mono nhdsWithin_le_nhds,distinct.filter_mono nhdsWithin_le_nhds] with t T N B H W
  obtain ⟨A₁,B₁,A₂,B₂⟩:=N
  obtain ⟨C₁,C₂,S₁,S₂,S₃,S₄⟩:=B
  exact ⟨D.resolved_system_solves_all_original_rows (P t) T A₁ B₁ A₂ B₂ H,
    D.genuine_collision_solution_regular (P t) T A₁ B₁ A₂ B₂ C₁ C₂ S₁ S₂ S₃ S₄ H,W⟩

theorem rank_two_singular_vacuum_exists:
    ∃L U:ℂ→Fin 2→ℂ,
      AnalyticAt ℂ L 0 ∧ AnalyticAt ℂ U 0 ∧
      L 0=![D.y₀/D.a,D.y₀/D.b] ∧ U 0=![D.y₀,D.z₀] ∧
      ∀ᶠt:ℂ in 𝓝[≠] (0:ℂ),
        solutions k D.τ (pairedMass D.a D.b t) (L t) (U t) ∧
        configurationRegular (pairedMass D.a D.b t) (L t) (U t) ∧
        Function.Injective (L t) ∧ Function.Injective (U t):=by
  obtain ⟨G,G0,GA,GE⟩:=D.actual_resolved_physical_germ_exists
  let P(t:ℂ):CollisionSpace:=(t,G t)
  have P0:P 0=(0,0):=by simp [P,G0]
  have PA:AnalyticAt ℂ P 0:=analyticAt_id.prod GA
  have L:AnalyticAt ℂ (fun t=>D.physicalLow (P t)) 0:=D.physical_coordinates_analytic.1.comp_of_eq PA P0
  have U:AnalyticAt ℂ (fun t=>D.physicalHigh (P t)) 0:=D.physical_coordinates_analytic.2.comp_of_eq PA P0
  refine ⟨_,_,L,U,?_,?_,GE⟩
  · change D.physicalLow (P 0)=_;rw [P0,D.actual_roots_at_origin.1]
  · change D.physicalHigh (P 0)=_;rw [P0,D.actual_roots_at_origin.2]

end CollisionData

/-- Exact finite-regime fixture: at rank two and level one the regular
reciprocal surface has no occupation of both roots. The complex
parameters chosen here obey a genuine V collision and are not on
the spectator divisors. -/
def finiteLevelOneCollision:CollisionData 1 where
  a:=2
  b:=3
  τ:=1
  y₀:=6
  z₀:=1
  pos:=by decide
  na:=by norm_num
  nb:=by norm_num
  nt:=by norm_num
  ny:=by norm_num
  nz:=by norm_num
  distinct:=by norm_num
  yPower:=by norm_num
  zPower:=by norm_num
  normalA:=by norm_num
  normalB:=by norm_num
  specAa:=by norm_num
  specAb:=by norm_num
  specBa:=by norm_num
  specBb:=by norm_num

theorem physical_fixture_new_singular_branch:
    ∃L U:ℂ→Fin 2→ℂ,
      AnalyticAt ℂ L 0 ∧ AnalyticAt ℂ U 0 ∧ L 0=![3,2] ∧ U 0=![6,1] ∧
      ∀ᶠt:ℂ in 𝓝[≠] (0:ℂ),
        solutions 1 1 (pairedMass 2 3 t) (L t) (U t) ∧
        configurationRegular (pairedMass 2 3 t) (L t) (U t) ∧
        Function.Injective (L t) ∧ Function.Injective (U t):=by
  obtain ⟨L,U,H,J,EL,EU,E⟩:=finiteLevelOneCollision.rank_two_singular_vacuum_exists
  refine ⟨L,U,H,J,?_,?_,E⟩
  · rw [EL];funext i;fin_cases i <;>norm_num [finiteLevelOneCollision]
  · exact EU

theorem fixture_surface_has_no_regular_rank_two_vacuum:
    ¬∃x y:Fin 2→ℂ,solutions 1 1 (pairedMass 2 3 0) x y ∧
      configurationRegular (pairedMass 2 3 0) x y ∧ Function.Injective x:=by
  rintro ⟨x,y,H,R,I⟩
  have one(i:Fin 2):x i=1:=by
    have F(j:Fin 2):matter (pairedMass 2 3 0) (y j/x i)=1:=by
      rw [microscopic_ratio_identity (by norm_num) (by norm_num)]
      have nz:((2:ℂ)-y j/x i)*(3-y j/x i)≠0:=(R.2.2 i j).2
      simp only [actualRatio,neg_zero,Complex.exp_zero,one_mul,div_self nz]
    have eq:=H.1 i
    simpa only [lowRow,pow_one,F,prod_const_one,mul_one] using eq
  exact (by decide : (0:Fin 2)≠1) (I ((one 0).trans (one 1).symm))

#print axioms physical_fixture_new_singular_branch
#print axioms fixture_surface_has_no_regular_rank_two_vacuum
end AdS4CFT3.Twisted.CyclicSector.Star

