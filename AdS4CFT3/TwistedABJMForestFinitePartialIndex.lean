import AdS4CFT3.TwistedABJMForestCompactPhase
import AdS4CFT3.TwistedABJMForestOccupationSeparation
import AdS4CFT3.TwistedABJMForestExtremeTwoFamilies
/-! # A common noncanceling partial index over every distinct-root forest occupation
Use the stronger common 2N nonresonance to separate the boundary
spectra of every different balanced species/center occupation.
Choose their actual analytic forest germs and compact handle
limits, then finite continuity separates all Weyl orbits at one
common sufficiently small punctured balanced mass. The finite
partial sum includes every admissible selected forest occupancy,
including the 2k² opposite-long-chain labels when N>1. It has
the original parity phase times a strictly positive limit.
This is a partial physical sum, not a classification of repeated
Weyl-root strata, escaped branches, or asymptotic dominance. -/
noncomputable section
open scoped Classical Topology
namespace AdS4CFT3.Twisted.CyclicSector.Star.Forest
open Finset Filter Complex
variable {N k:ℕ}(P:Parameters (2*N) k)

abbrev SelectedOccupation:=BalancedOccupation N k
abbrev data (O:SelectedOccupation (N:=N) (k:=k)):=O.forestSeed (rankParameters P)

def selectedLow (O:SelectedOccupation (N:=N) (k:=k))(G:ℂ→Normals O.shape.halfLength)(t:ℂ):Fin N→ℂ:=
  (data P O).actualLower (t,G t)∘O.shape.lowerColorEquiv (data P O).lowerRank
def selectedHigh (O:SelectedOccupation (N:=N) (k:=k))(G:ℂ→Normals O.shape.halfLength)(t:ℂ):Fin N→ℂ:=
  (data P O).actualUpper (t,G t)∘O.shape.upperColorEquiv (data P O).upperRank

theorem selectedLow_analytic (O:SelectedOccupation (N:=N) (k:=k))(G:ℂ→Normals O.shape.halfLength)
    (H:(data P O).GenuineForestGerm G):AnalyticAt ℂ (selectedLow P O G) 0:=by
  let p(t:ℂ):Chart O.shape:=(t,G t)
  have p0:p 0=(0,0):=by simp [p,H.1]
  have A:AnalyticAt ℂ p 0:=analyticAt_id.prod H.2.1
  apply AnalyticAt.pi;intro i
  exact ((data P O).actualLower_analytic (O.shape.lowerColorEquiv (data P O).lowerRank i)).comp_of_eq A p0

theorem selectedHigh_analytic (O:SelectedOccupation (N:=N) (k:=k))(G:ℂ→Normals O.shape.halfLength)
    (H:(data P O).GenuineForestGerm G):AnalyticAt ℂ (selectedHigh P O G) 0:=by
  let p(t:ℂ):Chart O.shape:=(t,G t)
  have p0:p 0=(0,0):=by simp [p,H.1]
  have A:AnalyticAt ℂ p 0:=analyticAt_id.prod H.2.1
  apply AnalyticAt.pi;intro i
  exact ((data P O).actualUpper_analytic (O.shape.upperColorEquiv (data P O).upperRank i)).comp_of_eq A p0

theorem selectedLow_zero(O:SelectedOccupation (N:=N) (k:=k))(G:ℂ→Normals O.shape.halfLength)
    (H:(data P O).GenuineForestGerm G):
    selectedLow P O G 0=(data P O).lowerRoot∘O.shape.lowerColorEquiv (data P O).lowerRank:=by
  funext i
  unfold selectedLow
  rw [H.1]
  exact (data P O).actualLower_zero _

theorem selectedHigh_zero(O:SelectedOccupation (N:=N) (k:=k))(G:ℂ→Normals O.shape.halfLength)
    (H:(data P O).GenuineForestGerm G):
    selectedHigh P O G 0=(data P O).upperRoot∘O.shape.upperColorEquiv (data P O).upperRank:=by
  funext i
  unfold selectedHigh
  rw [H.1]
  exact (data P O).actualUpper_zero _

theorem selected_boundary_orbit_injective(O Q:SelectedOccupation (N:=N) (k:=k))
    (G:ℂ→Normals O.shape.halfLength)(J:ℂ→Normals Q.shape.halfLength)
    (H:(data P O).GenuineForestGerm G)(K:(data P Q).GenuineForestGerm J)
    (σ ρ:Equiv.Perm (Fin N))
    (L:selectedLow P O G 0=selectedLow P Q J 0∘σ)
    (U:selectedHigh P O G 0=selectedHigh P Q J 0∘ρ):O=Q:=by
  rw [selectedLow_zero P O G H,selectedLow_zero P Q J K] at L
  rw [selectedHigh_zero P O G H,selectedHigh_zero P Q J K] at U
  let e:=O.shape.lowerColorEquiv (data P O).lowerRank
  let f:=Q.shape.lowerColorEquiv (data P Q).lowerRank
  let g:=O.shape.upperColorEquiv (data P O).upperRank
  let h:=Q.shape.upperColorEquiv (data P Q).upperRank
  let LL:=e.symm.trans (σ.trans f)
  let UU:=g.symm.trans (ρ.trans h)
  have E(i:O.shape.LowerVertices):(data P O).lowerRoot i=(data P Q).lowerRoot (LL i):=by
    have Z:=congrFun L (e.symm i)
    change (data P O).lowerRoot (e (e.symm i))=(data P Q).lowerRoot (f (σ (e.symm i))) at Z
    rw [Equiv.apply_symm_apply] at Z
    exact Z
  have F(j:O.shape.UpperVertices):(data P O).upperRoot j=(data P Q).upperRoot (UU j):=by
    have Z:=congrFun U (g.symm j)
    change (data P O).upperRoot (g (g.symm j))=(data P Q).upperRoot (h (ρ (g.symm j))) at Z
    rw [Equiv.apply_symm_apply] at Z
    exact Z
  exact seed_spectra_eq_forces_same_occupation P O Q LL UU E F

theorem selected_original_legal(O:SelectedOccupation (N:=N) (k:=k))(G:ℂ→Normals O.shape.halfLength)
    (H:(data P O).GenuineForestGerm G):
    ∀ᶠt:ℂ in 𝓝[≠](0:ℂ),
      solutions k P.τ (pairedMass P.a P.b t) (selectedLow P O G t) (selectedHigh P O G t)∧
      configurationRegular (pairedMass P.a P.b t) (selectedLow P O G t) (selectedHigh P O G t)∧
      Function.Injective (selectedLow P O G t)∧Function.Injective (selectedHigh P O G t):=by
  filter_upwards [H.2.2] with t R
  have S:solutions k P.τ (pairedMass P.a P.b t) (selectedLow P O G t) (selectedHigh P O G t)∧
      configurationRegular (pairedMass P.a P.b t) (selectedLow P O G t) (selectedHigh P O G t):=
    (O.shape.actual_balanced_forest_is_original (data P O).lowerRank (data P O).upperRank k P.τ _ _ _).mpr ⟨R.1,R.2.1⟩
  exact ⟨S.1,S.2,R.2.2.1.comp (O.shape.lowerColorEquiv (data P O).lowerRank).injective,
    R.2.2.2.comp (O.shape.upperColorEquiv (data P O).upperRank).injective⟩

theorem finite_forest_partial_index(A:‖P.a‖=1)(B:‖P.b‖=1)(T:‖P.τ‖=1)(hN:0<N):
    ∃x y:SelectedOccupation (N:=N) (k:=k)→ℂ→Fin N→ℂ,∃w:ℝ,0<w∧
      (∀ᶠt:ℂ in 𝓝[≠](0:ℂ),∀O,solutions k P.τ (pairedMass P.a P.b t) (x O t) (y O t)∧
        configurationRegular (pairedMass P.a P.b t) (x O t) (y O t)∧
        Function.Injective (x O t)∧Function.Injective (y O t))∧
      (∀ᶠt:ℂ in 𝓝 0,∀O Q,O≠Q→¬∃σ ρ:Equiv.Perm (Fin N),x O t=x Q t∘σ∧y O t=y Q t∘ρ)∧
      Tendsto (fun t=>∑O:SelectedOccupation (N:=N) (k:=k),handleElement k P.τ (pairedMass P.a P.b t) (x O t) (y O t))
        (𝓝[≠](0:ℂ)) (𝓝 ((-1:ℂ)^(N^2)*(w:ℂ))):=by
  choose G w HG using (fun O:SelectedOccupation (N:=N) (k:=k)=>
    (data P O).genuine_compact_forest_handle A B T)
  let x O t:=selectedLow P O (G O) t
  let y O t:=selectedHigh P O (G O) t
  have X(O:SelectedOccupation (N:=N) (k:=k)):ContinuousAt (x O) 0:=
    (selectedLow_analytic P O (G O) (HG O).2.1).continuousAt
  have Y(O:SelectedOccupation (N:=N) (k:=k)):ContinuousAt (y O) 0:=
    (selectedHigh_analytic P O (G O) (HG O).2.1).continuousAt
  have sep(O Q:SelectedOccupation (N:=N) (k:=k))(σ ρ:Equiv.Perm (Fin N)):
      ∀ᶠt:ℂ in 𝓝 0,O≠Q→(x O t,y O t)≠(x Q t∘σ,y Q t∘ρ):=by
    by_cases E:O=Q
    · exact .of_forall (fun _ h=>False.elim (h E))
    have H:(x O 0,y O 0)≠(x Q 0∘σ,y Q 0∘ρ):=by
      intro Z
      exact E (selected_boundary_orbit_injective P O Q (G O) (G Q) (HG O).2.1 (HG Q).2.1
        σ ρ (congrArg Prod.fst Z) (congrArg Prod.snd Z))
    have F:ContinuousAt (fun t=>(x O t,y O t)) 0:=(X O).prodMk (Y O)
    have Cx:ContinuousAt (fun t=>x Q t∘σ) 0:=continuousAt_pi.mpr
      (fun i=>(continuous_apply (σ i)).continuousAt.comp (X Q))
    have Cy:ContinuousAt (fun t=>y Q t∘ρ) 0:=continuousAt_pi.mpr
      (fun i=>(continuous_apply (ρ i)).continuousAt.comp (Y Q))
    filter_upwards [(F.sub (Cx.prodMk Cy)).eventually_ne (sub_ne_zero.mpr H)] with t R h Z
    exact R (sub_eq_zero.mpr Z)
  have D:∀ᶠt:ℂ in 𝓝 0,∀O Q,O≠Q→¬∃σ ρ:Equiv.Perm (Fin N),x O t=x Q t∘σ∧y O t=y Q t∘ρ:=by
    filter_upwards [eventually_all.mpr (fun O=>eventually_all.mpr (fun Q=>
      eventually_all.mpr (fun σ=>eventually_all.mpr (sep O Q σ))))] with t E
    intro O Q H Z
    obtain ⟨σ,ρ,L,U⟩:=Z
    exact E O Q σ ρ H (Prod.ext L U)
  have Pos:0<∑O:SelectedOccupation (N:=N) (k:=k),w O:=by
    apply sum_pos (fun O _=>(HG O).1)
    exact ⟨leftLongOccupation hN ⟨0,P.level⟩ ⟨0,P.level⟩,mem_univ _⟩
  refine ⟨x,y,∑O,w O,Pos,eventually_all.mpr (fun O=>selected_original_legal P O (G O) (HG O).2.1),D,?_⟩
  have L:=tendsto_finsetSum univ (fun O _=>(HG O).2.2)
  simpa only [←mul_sum,Complex.ofReal_sum,x,y,selectedLow,selectedHigh,rankParameters,Parameters.restrictRank] using L

#print axioms finite_forest_partial_index
end AdS4CFT3.Twisted.CyclicSector.Star.Forest

