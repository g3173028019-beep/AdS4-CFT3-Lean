import AdS4CFT3.TwistedABJMMirroredSingularHandleSector
import AdS4CFT3.TwistedABJMVInverseOrbitSeparation
/-! # Positive V sector with its original limiting holonomies retained -/
noncomputable section
open scoped Classical Topology
namespace AdS4CFT3.Twisted.CyclicSector.Star.CollisionData
open Finset Complex Filter
variable {k:ℕ}(D:CollisionData k)
abbrev VLabels (k:ℕ):=Fin k×Fin k

structure PositiveVFamily (ω:ℂ) where
  low:VLabels k→ℂ→Fin 2→ℂ
  high:VLabels k→ℂ→Fin 2→ℂ
  weight:VLabels k→ℝ
  positive:∀q,0<weight q
  analyticLow:∀q,AnalyticAt ℂ (low q) 0
  analyticHigh:∀q,AnalyticAt ℂ (high q) 0
  lowSeed:∀q,low q 0=![D.rotatedY ω q.1/D.a,D.rotatedY ω q.1/D.b]
  highSeed:∀q,high q 0=![D.rotatedY ω q.1,D.rotatedZ ω q.2]
  lowIncident:∀q,everyLowerTouchesPole D.a D.b (low q 0) (high q 0)
  inverseSpectator:∀q s,s≠0→lowerPoleSpectator D.a⁻¹ D.b⁻¹ (mirrorLow s (high q 0)) (mirrorHigh s (low q 0))
  legal:∀ᶠt:ℂ in 𝓝[≠](0:ℂ),∀q,
    solutions k D.τ (pairedMass D.a D.b t) (low q t) (high q t) ∧
      configurationRegular (pairedMass D.a D.b t) (low q t) (high q t) ∧
      Function.Injective (low q t) ∧ Function.Injective (high q t)
  distinct:∀ᶠt:ℂ in 𝓝 0,Function.Injective (fun q=>WilsonPair (low q t) (high q t))
  limitingWeight:∀q,Tendsto (fun t=>handleElement k D.τ (pairedMass D.a D.b t) (low q t) (high q t))
    (𝓝[≠](0:ℂ)) (𝓝 (weight q:ℂ))

theorem exists_positive_v_family {ω:ℂ}(w:IsPrimitiveRoot ω k)(nz:D.a+D.b≠0)
    (aU:‖D.a‖=1)(bU:‖D.b‖=1)(τU:‖D.τ‖=1)
    (A:D.τ*D.b^k≠1)(B:D.τ*D.a^k≠1)
    (C:D.τ^2*(D.a*D.b)^k≠1)(X:D.τ^2*D.a^(2*k)≠1)(Y:D.τ^2*D.b^(2*k)≠1):
    Nonempty (D.PositiveVFamily ω):=by
  have DD(q:VLabels k):∃d:CollisionData k,
      d.a=D.a∧d.b=D.b∧d.τ=D.τ∧d.y₀=D.rotatedY ω q.1∧d.z₀=D.rotatedZ ω q.2:=
    D.rotate_seed_data w A B C X Y q.1 q.2
  choose d da db dt dy dz using DD
  choose G HG using (fun q:VLabels k=>(d q).actual_resolved_physical_germ_exists)
  have cexist(q:VLabels k):∃c:ℝ,0<c∧(d q).extendedHandle (0,0)=(c:ℂ):=
    (d q).compact_star_boundary_handle_one_positive_phase (by rw [da];exact aU)
      (by rw [db];exact bU) (by rw [dt];exact τU)
  choose c cp ch using cexist
  let P q (t:ℂ):CollisionSpace:=(t,G q t)
  let L q t:=(d q).physicalLow (P q t)
  let U q t:=(d q).physicalHigh (P q t)
  have P0(q:VLabels k):P q 0=(0,0):=by simp [P,(HG q).1]
  have PA(q:VLabels k):AnalyticAt ℂ (P q) 0:=analyticAt_id.prod (HG q).2.1
  have LA(q:VLabels k):AnalyticAt ℂ (L q) 0:=((d q).physical_coordinates_analytic.1).comp_of_eq (PA q) (P0 q)
  have UA(q:VLabels k):AnalyticAt ℂ (U q) 0:=((d q).physical_coordinates_analytic.2).comp_of_eq (PA q) (P0 q)
  have L0(q:VLabels k):L q 0=![D.rotatedY ω q.1/D.a,D.rotatedY ω q.1/D.b]:=by
    unfold L;rw [P0,(d q).actual_roots_at_origin.1,da,db,dy]
  have U0(q:VLabels k):U q 0=![D.rotatedY ω q.1,D.rotatedZ ω q.2]:=by
    unfold U;rw [P0,(d q).actual_roots_at_origin.2,dy,dz]
  have legal(q:VLabels k):∀ᶠt:ℂ in 𝓝[≠](0:ℂ),solutions k D.τ (pairedMass D.a D.b t) (L q t) (U q t)∧
      configurationRegular (pairedMass D.a D.b t) (L q t) (U q t)∧
      Function.Injective (L q t)∧Function.Injective (U q t):=by
    simpa only [L,U,P,←da q,←db q,←dt q] using (HG q).2.2
  have lim(q:VLabels k):Tendsto (fun t=>handleElement k D.τ (pairedMass D.a D.b t) (L q t) (U q t))
      (𝓝[≠](0:ℂ)) (𝓝 (c q:ℂ)):=by
    have H:=(d q).actual_orbital_handle_limit (HG q)
    rw [ch q,da q,db q,dt q] at H
    exact H
  let M q t:=WilsonPair (L q t) (U q t)
  have Mc(q:VLabels k):ContinuousAt (M q) 0:=by
    unfold M WilsonPair
    simp only [Fin.sum_univ_two]
    exact (((continuous_apply 0).continuousAt.comp (LA q).continuousAt).add ((continuous_apply 1).continuousAt.comp (LA q).continuousAt)).prodMk
      (((continuous_apply 0).continuousAt.comp (UA q).continuousAt).add ((continuous_apply 1).continuousAt.comp (UA q).continuousAt))
  have inj:Function.Injective (fun q=>M q 0):=by
    have E(q:VLabels k):M q 0=(D.rotatedY ω q.1/D.a+D.rotatedY ω q.1/D.b,
        D.rotatedY ω q.1+D.rotatedZ ω q.2):=by
      unfold M WilsonPair;rw [L0,U0];simp [Fin.sum_univ_two]
    intro p q e
    exact D.distinct_rotated_seed_moments w nz ((E p).symm.trans (e.trans (E q)))
  have distinct:∀ᶠt:ℂ in 𝓝 0,Function.Injective (fun q=>M q t):=by
    have sep(p q:VLabels k):∀ᶠt:ℂ in 𝓝 0,M p t=M q t→p=q:=by
      by_cases h:p=q
      · exact .of_forall (fun _ _=>h)
      · have E:=((Mc p).sub (Mc q)).eventually_ne (sub_ne_zero.mpr (inj.ne h))
        filter_upwards [E] with t Ht;exact fun e=>False.elim (Ht (sub_eq_zero.mpr e))
    filter_upwards [eventually_all.mpr (fun p=>eventually_all.mpr (sep p))] with t E
    exact fun ⦃p q⦄=>E p q
  refine ⟨⟨L,U,c,cp,LA,UA,L0,U0,?_,?_,eventually_all.mpr legal,distinct,lim⟩⟩
  · intro q
    have E:=direct_V_limit_every_lower_touches (d q)
    rw [da,db,dy,dz] at E
    rw [L0,U0];exact E
  · intro q s ns
    have E:=inverse_V_limit_has_lower_spectator (d q) ns
    rw [da,db,dy,dz] at E
    rw [L0,U0]
    have A:mirrorLow s ![D.rotatedY ω q.1,D.rotatedZ ω q.2]=![s*D.rotatedY ω q.1,s*D.rotatedZ ω q.2]:=by
      funext i;fin_cases i <;>rfl
    have B:mirrorHigh s ![D.rotatedY ω q.1/D.a,D.rotatedY ω q.1/D.b]=![s*(D.rotatedY ω q.1/D.a),s*(D.rotatedY ω q.1/D.b)]:=by
      funext i;fin_cases i <;>rfl
    rw [A,B];exact E

theorem positive_v_family_sum {ω:ℂ}(F:D.PositiveVFamily ω):
    0<(∑q:VLabels k,F.weight q) ∧
    Tendsto (fun t=>∑q:VLabels k,handleElement k D.τ (pairedMass D.a D.b t) (F.low q t) (F.high q t))
      (𝓝[≠](0:ℂ)) (𝓝 ((∑q:VLabels k,F.weight q):ℂ)):=by
  constructor
  · apply sum_pos (fun q _=>F.positive q)
    exact ⟨(⟨0,D.pos⟩,⟨0,D.pos⟩),mem_univ _⟩
  · exact_mod_cast tendsto_finsetSum univ (fun q _=>F.limitingWeight q)

#print axioms exists_positive_v_family
end AdS4CFT3.Twisted.CyclicSector.Star.CollisionData

