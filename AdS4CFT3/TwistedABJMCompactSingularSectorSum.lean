import AdS4CFT3.TwistedABJMStarCompactWeightSign
import AdS4CFT3.TwistedABJMStarMultipleCollidingVacua
/-! # Positive limiting sum over the entire selected rotated V sector
All k² rotated V orbits are simultaneously genuine and distinct,
and each limiting weight is real and strictly positive on the
compact reciprocal slice. The finite sum over this designated
competing sector therefore has a finite positive limit. This
identifies a concrete sector that must be included when approaching
the paired surface. It is not a claim about cancellation against
other Bethe sectors in the original full index. -/
noncomputable section
open scoped Classical Matrix Topology
namespace AdS4CFT3.Twisted.CyclicSector.Star
open Finset Complex Filter Matrix
namespace CollisionData
variable {k:ℕ}(D:CollisionData k){ω:ℂ}

private theorem distinct_finite_continuous_family {S:Type*}[Fintype S][DecidableEq S]
    (M:S→ℂ→ℂ × ℂ)(mc:∀P,ContinuousAt (M P) 0)(inj:Function.Injective (fun P=>M P 0)):
    ∀ᶠt:ℂ in 𝓝 0,Function.Injective (fun P=>M P t):=by
  have sep(P Q:S):∀ᶠt:ℂ in 𝓝 0,M P t=M Q t→P=Q:=by
    by_cases h:P=Q
    · exact .of_forall (fun _ _=>h)
    · have E:=((mc P).sub (mc Q)).eventually_ne (sub_ne_zero.mpr (inj.ne h))
      filter_upwards [E] with t e;exact fun eq=>False.elim (e (sub_eq_zero.mpr eq))
  filter_upwards [eventually_all.mpr (fun P=>eventually_all.mpr (sep P))] with t E
  exact fun ⦃P Q⦄=>E P Q

theorem compact_rotated_singular_sector_survives (w:IsPrimitiveRoot ω k)(nz:D.a+D.b≠0)
    (aU:‖D.a‖=1)(bU:‖D.b‖=1)(τU:‖D.τ‖=1)
    (A:D.τ*D.b^k≠1)(B:D.τ*D.a^k≠1)
    (C:D.τ^2*(D.a*D.b)^k≠1)(X:D.τ^2*D.a^(2*k)≠1)(Y:D.τ^2*D.b^(2*k)≠1):
    ∃(L U:(Fin k × Fin k)→ℂ→Fin 2→ℂ)(coefficient:ℝ),
      0<coefficient ∧
      (∀ᶠt:ℂ in 𝓝[≠] (0:ℂ),
        Function.Injective (fun P=>WilsonPair (L P t) (U P t)) ∧
        ∀P,solutions k D.τ (pairedMass D.a D.b t) (L P t) (U P t) ∧
        configurationRegular (pairedMass D.a D.b t) (L P t) (U P t) ∧
          Function.Injective (L P t) ∧ Function.Injective (U P t)) ∧
      Tendsto (fun t=>∑P:Fin k × Fin k,handleElement k D.τ (pairedMass D.a D.b t) (L P t) (U P t))
        (𝓝[≠](0:ℂ)) (𝓝 (coefficient:ℂ)):=by
  have seeds(P:Fin k × Fin k):∃(L U:ℂ→Fin 2→ℂ)(c:ℝ),0<c ∧
      AnalyticAt ℂ L 0 ∧ AnalyticAt ℂ U 0 ∧
      L 0=![D.rotatedY ω P.1/D.a,D.rotatedY ω P.1/D.b] ∧ U 0=![D.rotatedY ω P.1,D.rotatedZ ω P.2] ∧
      (∀ᶠt:ℂ in 𝓝[≠](0:ℂ),solutions k D.τ (pairedMass D.a D.b t) (L t) (U t) ∧
        configurationRegular (pairedMass D.a D.b t) (L t) (U t) ∧ Function.Injective (L t) ∧ Function.Injective (U t)) ∧
      Tendsto (fun t=>handleElement k D.τ (pairedMass D.a D.b t) (L t) (U t))
        (𝓝[≠](0:ℂ)) (𝓝 (c:ℂ)):=by
    obtain ⟨d,da,db,dt,dy,dz⟩:=D.rotate_seed_data w A B C X Y P.1 P.2
    obtain ⟨G,H⟩:=d.actual_resolved_physical_germ_exists
    obtain ⟨c,cp,cH⟩:=d.compact_star_boundary_handle_one_positive_phase (by rw [da];exact aU)
      (by rw [db];exact bU) (by rw [dt];exact τU)
    let map(t:ℂ):CollisionSpace:=(t,G t)
    have M0:map 0=(0,0):=by simp [map,H.1]
    have MA:AnalyticAt ℂ map 0:=analyticAt_id.prod H.2.1
    have LA:AnalyticAt ℂ (fun t=>d.physicalLow (map t)) 0:=
      d.physical_coordinates_analytic.1.comp_of_eq (g:=d.physicalLow) (f:=map) MA M0
    have UA:AnalyticAt ℂ (fun t=>d.physicalHigh (map t)) 0:=
      d.physical_coordinates_analytic.2.comp_of_eq (g:=d.physicalHigh) (f:=map) MA M0
    refine ⟨_,_,c,cp,LA,UA,?_,?_,?_,?_⟩
    · change d.physicalLow (map 0)=_;rw [M0,d.actual_roots_at_origin.1,da,db,dy]
    · change d.physicalHigh (map 0)=_;rw [M0,d.actual_roots_at_origin.2,dy,dz]
    · simpa only [←da,←db,←dt] using H.2.2
    · have Q:=d.actual_orbital_handle_limit H
      rw [cH,da,db,dt] at Q;exact Q
  choose L U c cp LA UA LB UB legal lim using seeds
  let V(P:Fin k × Fin k)(t:ℂ):ℂ × ℂ:=WilsonPair (L P t) (U P t)
  have V0(P:Fin k × Fin k):V P 0=(D.rotatedY ω P.1/D.a+D.rotatedY ω P.1/D.b,
      D.rotatedY ω P.1+D.rotatedZ ω P.2):=by
    change WilsonPair (L P 0) (U P 0)=_;rw [LB,UB];simp [WilsonPair,Fin.sum_univ_two]
  have vc(P:Fin k × Fin k):ContinuousAt (V P) 0:=by
    have l(i:Fin 2):ContinuousAt (fun t=>L P t i) 0:=(continuous_apply i).continuousAt.comp (LA P).continuousAt
    have u(j:Fin 2):ContinuousAt (fun t=>U P t j) 0:=(continuous_apply j).continuousAt.comp (UA P).continuousAt
    unfold V WilsonPair;simp only [Fin.sum_univ_two]
    exact ((l 0).add (l 1)).prodMk ((u 0).add (u 1))
  have iv:Function.Injective (fun P=>V P 0):=by
    intro P Q h;apply D.distinct_rotated_seed_moments w nz;exact (V0 P).symm.trans (h.trans (V0 Q))
  have near:=distinct_finite_continuous_family V vc iv
  have pos:0<∑P:Fin k × Fin k,c P:=by
    apply Finset.sum_pos (fun P _=>cp P)
    exact ⟨(⟨0,D.pos⟩,⟨0,D.pos⟩),mem_univ _⟩
  refine ⟨L,U,∑P:Fin k × Fin k,c P,pos,?_,?_⟩
  · filter_upwards [near.filter_mono nhdsWithin_le_nhds,eventually_all.mpr legal] with t A B
    exact ⟨A,B⟩
  · exact_mod_cast (tendsto_finsetSum univ (fun P _=>lim P))

#print axioms compact_rotated_singular_sector_survives
end CollisionData
end AdS4CFT3.Twisted.CyclicSector.Star

