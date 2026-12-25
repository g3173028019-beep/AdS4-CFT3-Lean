import AdS4CFT3.TwistedABJMOddChainGenuineBetheBranch
import AdS4CFT3.TwistedABJMOddChainSeedExistence
/-! # Uniform finite-rank Bethe collision branches at the given fugacities
Without assuming a chosen solution, select the two seed roots in
the complex torus and apply the genuine all-row analytic theorem.
For every N=m+1 and positive k with nonresonant external parameters,
one obtains an analytic branch on a transverse punctured balanced
mass germ. Its limiting root poles occur at all 2m chain edges,
hence for m>0 the endpoint is not a regular reciprocal occupation. -/
noncomputable section
open scoped Classical Topology
namespace AdS4CFT3.Twisted.CyclicSector.Star.OddChain
open Finset Complex Filter
namespace ChainSeed
variable {m k:ℕ}(D:ChainSeed m k)

theorem actual_seed_pairs_all_poles (j:Fin m):
    D.actualHigh (0,0) j.castSucc/D.actualLow (0,0) j.castSucc=D.a∧
    D.actualHigh (0,0) j.castSucc/D.actualLow (0,0) j.succ=D.b:=by
  rw [D.actualHigh_zero_chain,D.actualLow_zero,D.actualLow_zero]
  exact ⟨D.seed_edge_A _,D.seed_edge_B _⟩

theorem no_regular_reciprocal_seed (M:0<m):
    ¬ configurationRegular (pairedMass D.a D.b 0) (D.actualLow (0,0)) (D.actualHigh (0,0)):=by
  intro H
  let j:Fin m:=⟨0,M⟩
  obtain ⟨A,_⟩:=D.actual_seed_pairs_all_poles j
  have E:=H.2.2 j.castSucc j.castSucc
  rw [A] at E
  apply E.2
  simp [denominator,pairedMass]

theorem uniform_analytic_coordinates (G:ℂ→Normals m)
    (G0:G 0=0)(GA:AnalyticAt ℂ G 0):
    AnalyticAt ℂ (fun t=>D.actualLow (t,G t)) 0∧
    AnalyticAt ℂ (fun t=>D.actualHigh (t,G t)) 0:=by
  let P(t:ℂ):Chart m:=(t,G t)
  have P0:P 0=(0,0):=by simp [P,G0]
  have C:AnalyticAt ℂ P 0:=analyticAt_id.prod GA
  constructor
  · apply AnalyticAt.pi;intro i
    exact (D.actualLow_analytic i).comp_of_eq C P0
  · apply AnalyticAt.pi;intro j
    exact (D.actualHigh_analytic j).comp_of_eq C P0

theorem exact_odd_chain_vacuum_exists (M:0<m):
    ∃L U:ℂ→Fin (m+1)→ℂ,
      AnalyticAt ℂ L 0∧AnalyticAt ℂ U 0∧
      (∀i,L 0 i=D.seedLow i.val)∧
      (∀j:Fin m,U 0 j.castSucc=D.seedHigh j.val)∧
      U 0 (Fin.last m)=D.z∧
      (¬configurationRegular (pairedMass D.a D.b 0) (L 0) (U 0))∧
      ∀ᶠt:ℂ in 𝓝[≠](0:ℂ),
        solutions k D.τ (pairedMass D.a D.b t) (L t) (U t)∧
        configurationRegular (pairedMass D.a D.b t) (L t) (U t)∧
        Function.Injective (L t)∧Function.Injective (U t):=by
  obtain ⟨G,G0,GA,H⟩:=D.genuine_odd_chain_germ_exists
  obtain ⟨AL,AU⟩:=D.uniform_analytic_coordinates G G0 GA
  refine ⟨fun t=>D.actualLow (t,G t),fun t=>D.actualHigh (t,G t),AL,AU,?_,?_,?_,?_,H⟩
  · intro i;change D.actualLow (0,G 0) i=D.seedLow i.val;rw [G0,D.actualLow_zero]
  · intro j;change D.actualHigh (0,G 0) j.castSucc=D.seedHigh j.val;rw [G0,D.actualHigh_zero_chain]
  · change D.actualHigh (0,G 0) (Fin.last m)=D.z
    rw [G0,D.actualHigh_zero_spectator]
  · change ¬configurationRegular (pairedMass D.a D.b 0) (D.actualLow (0,G 0)) (D.actualHigh (0,G 0))
    rw [G0];exact D.no_regular_reciprocal_seed M

end ChainSeed

theorem genuine_arbitrary_rank_odd_chain_vacuum {m k:ℕ}(M:0<m)(K:0<k)
    (a b τ:ℂ)(A:a≠0)(B:b≠0)(T:τ≠0)
    (NT:∀n:ℤ,(a/b)^n=1→n=0)
    (NR:∀d:ℕ,0<d→d≤m+1→∀p:ℤ,τ^d*b^(k*d)*(a/b)^(p*(k:ℤ))≠1):
    ∃L U:ℂ→Fin (m+1)→ℂ,
      AnalyticAt ℂ L 0∧AnalyticAt ℂ U 0∧
      (¬configurationRegular (pairedMass a b 0) (L 0) (U 0))∧
      (∀j:Fin m,U 0 j.castSucc/L 0 j.castSucc=a∧U 0 j.castSucc/L 0 j.succ=b)∧
      ∀ᶠt:ℂ in 𝓝[≠](0:ℂ),
        solutions k τ (pairedMass a b t) (L t) (U t)∧
        configurationRegular (pairedMass a b t) (L t) (U t)∧
        Function.Injective (L t)∧Function.Injective (U t):=by
  obtain ⟨D,da,db,dt⟩:=choose_chain_seed (m:=m) a b τ K A B T NT NR
  obtain ⟨L,U,AL,AU,SL,SU,US,SI,H⟩:=D.exact_odd_chain_vacuum_exists M
  refine ⟨L,U,AL,AU,?_,?_,?_⟩
  · simpa only [da,db] using SI
  · intro j
    rw [SL,SL,SU,←da,←db]
    exact ⟨D.seed_edge_A _,D.seed_edge_B _⟩
  · simpa only [da,db,dt] using H

#print axioms genuine_arbitrary_rank_odd_chain_vacuum
end AdS4CFT3.Twisted.CyclicSector.Star.OddChain

