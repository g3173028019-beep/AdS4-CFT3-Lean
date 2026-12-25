import AdS4CFT3.TwistedABJMOddChainRotatedSeeds
import AdS4CFT3.TwistedABJMOddChainUniformBranch
import AdS4CFT3.TwistedABJMOddChainCompactHandlePhase
/-! # The compact k² odd-chain orbital sector at arbitrary finite rank
The distinct boundary center choices persist as pairwise different
Weyl orbits at one common sufficiently small punctured mass. All
physical handles have the same exact limiting parity phase, giving
a nonzero partial sum of the genuine original genus-three contributions.
No claim about all Bethe vacuum partitions or asymptotics. -/
noncomputable section
open scoped Classical Topology
namespace AdS4CFT3.Twisted.CyclicSector.Star.OddChain
open Finset Filter Complex
namespace ChainSeed
variable {m k:ℕ}(D:ChainSeed m k)

abbrev RotLabels (k:ℕ):=Fin k×Fin k
theorem actualHigh_base_is_upperSeed (j:Fin (m+1)):
    D.actualHigh (0,0) j=D.upperSeed j:=by
  refine Fin.lastCases ?_ (fun q=>?_) j
  · rw [D.actualHigh_zero_spectator,D.upperSeed_last]
  · rw [D.actualHigh_zero_chain,D.upperSeed_chain]

theorem actual_rotated_base_distinct {ω:ℂ}(W:IsPrimitiveRoot ω k)(p q:RotLabels k)
    (σ ρ:Equiv.Perm (Fin (m+1)))
    (H:(D.rotateSeed ω W p.1 p.2).actualLow (0,0)=
        (D.rotateSeed ω W q.1 q.2).actualLow (0,0)∘σ)
    (K:(D.rotateSeed ω W p.1 p.2).actualHigh (0,0)=
        (D.rotateSeed ω W q.1 q.2).actualHigh (0,0)∘ρ):p=q:=by
  have L(i:Fin (m+1)):=congrFun H i
  have U(j:Fin (m+1)):=congrFun K j
  simp only [Function.comp_apply,actualLow_zero] at L
  simp only [Function.comp_apply,actualHigh_base_is_upperSeed] at U
  obtain ⟨A,B⟩:=D.rotated_full_seed_orbit_distinct W p.1 p.2 q.1 q.2 σ ρ L U
  exact Prod.ext A B

theorem compact_rotated_chain_sector {ω:ℂ}(W:IsPrimitiveRoot ω k)
    (A:‖D.a‖=1)(B:‖D.b‖=1)(T:‖D.τ‖=1):
    ∃x y:RotLabels k→ℂ→Fin (m+1)→ℂ,∃w:ℝ,0<w∧
      (∀ᶠt:ℂ in 𝓝[≠](0:ℂ),∀p,
        solutions k D.τ (pairedMass D.a D.b t) (x p t) (y p t)∧
        configurationRegular (pairedMass D.a D.b t) (x p t) (y p t)∧
        Function.Injective (x p t)∧Function.Injective (y p t))∧
      (∀ᶠt:ℂ in 𝓝 0,∀p q, p≠q→
        ¬∃σ ρ:Equiv.Perm (Fin (m+1)),x p t=x q t∘σ∧y p t=y q t∘ρ)∧
      Tendsto (fun t=>∑p:RotLabels k,handleElement k D.τ (pairedMass D.a D.b t) (x p t) (y p t))
        (𝓝[≠](0:ℂ)) (𝓝 ((-1:ℂ)^((m+1)^2)*(w:ℂ))):=by
  let d(p:RotLabels k):ChainSeed m k:=D.rotateSeed ω W p.1 p.2
  choose G HG using (fun p:RotLabels k=>(d p).genuine_odd_chain_germ_exists)
  choose w HW using (fun p:RotLabels k=>(d p).compact_odd_chain_boundary_phase A B T)
  let x p t:=(d p).actualLow (t,G p t)
  let y p t:=(d p).actualHigh (t,G p t)
  have X(p:RotLabels k):ContinuousAt (x p) 0:=
    ((d p).uniform_analytic_coordinates (G p) (HG p).1 (HG p).2.1).1.continuousAt
  have Y(p:RotLabels k):ContinuousAt (y p) 0:=
    ((d p).uniform_analytic_coordinates (G p) (HG p).1 (HG p).2.1).2.continuousAt
  have legal(p:RotLabels k):∀ᶠt:ℂ in 𝓝[≠](0:ℂ),
      solutions k D.τ (pairedMass D.a D.b t) (x p t) (y p t)∧
      configurationRegular (pairedMass D.a D.b t) (x p t) (y p t)∧
      Function.Injective (x p t)∧Function.Injective (y p t):=(HG p).2.2
  have separate(p q:RotLabels k)(σ ρ:Equiv.Perm (Fin (m+1))):
      ∀ᶠt:ℂ in 𝓝 0,p≠q→(x p t,y p t)≠(x q t∘σ,y q t∘ρ):=by
    by_cases E:p=q
    · exact .of_forall (fun _ h=>False.elim (h E))
    have H:(x p 0,y p 0)≠(x q 0∘σ,y q 0∘ρ):=by
      intro Z
      have HL:=congrArg Prod.fst Z
      have HU:=congrArg Prod.snd Z
      unfold x at HL
      unfold y at HU
      simp only [(HG p).1,(HG q).1,d] at HL HU
      exact E (D.actual_rotated_base_distinct W p q σ ρ HL HU)
    have F:ContinuousAt (fun t=>(x p t,y p t)) 0:=(X p).prodMk (Y p)
    have Gx:ContinuousAt (fun t=>x q t∘σ) 0:=continuousAt_pi.mpr
      (fun i=>(continuous_apply (σ i)).continuousAt.comp (X q))
    have Gy:ContinuousAt (fun t=>y q t∘ρ) 0:=continuousAt_pi.mpr
      (fun i=>(continuous_apply (ρ i)).continuousAt.comp (Y q))
    filter_upwards [(F.sub (Gx.prodMk Gy)).eventually_ne (sub_ne_zero.mpr H)] with t R N V
    exact R (sub_eq_zero.mpr V)
  have dis:∀ᶠt:ℂ in 𝓝 0,∀p q,p≠q→¬∃σ ρ:Equiv.Perm (Fin (m+1)),x p t=x q t∘σ∧y p t=y q t∘ρ:=by
    filter_upwards [eventually_all.mpr (fun p=>eventually_all.mpr (fun q=>
      eventually_all.mpr (fun σ=>eventually_all.mpr (separate p q σ))))] with t E
    intro p q N H
    obtain ⟨σ,ρ,H,K⟩:=H
    exact E p q σ ρ N (Prod.ext H K)
  have lim(p:RotLabels k):Tendsto (fun t=>handleElement k D.τ (pairedMass D.a D.b t) (x p t) (y p t))
      (𝓝[≠](0:ℂ)) (𝓝 ((-1:ℂ)^((m+1)^2)*(w p:ℂ))):=by
    have H:=(d p).actual_odd_chain_handle_limit (HG p)
    rw [(HW p).2] at H
    exact H
  have Pos:0<∑p:RotLabels k,w p:=by
    apply sum_pos (fun p _=>(HW p).1)
    exact ⟨(⟨0,D.positiveLevel⟩,⟨0,D.positiveLevel⟩),mem_univ _⟩
  refine ⟨x,y,∑p,w p,Pos,eventually_all.mpr legal,dis,?_⟩
  have H:=tendsto_finsetSum univ (fun p _=>lim p)
  simpa only [←mul_sum,Complex.ofReal_sum] using H

#print axioms compact_rotated_chain_sector
end ChainSeed
end AdS4CFT3.Twisted.CyclicSector.Star.OddChain

