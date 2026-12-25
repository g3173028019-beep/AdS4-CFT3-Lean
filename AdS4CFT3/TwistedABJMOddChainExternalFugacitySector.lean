import AdS4CFT3.TwistedABJMOddChainRotatedHandleSector
import Mathlib.RingTheory.RootsOfUnity.Complex
/-! # Compact odd-chain partial index from external parameters alone
Neither chain seed amplitudes nor a primitive center root need to be
supplied. Both are constructed at every positive integral CS level.
The conclusion is a k²-branch genuine partial index, not a sum over
all solutions or an assumption about their asymptotic dominance. -/
noncomputable section
open scoped Classical Topology
namespace AdS4CFT3.Twisted.CyclicSector.Star.OddChain
open Finset Complex Filter

theorem external_fugacity_odd_sector {m k:ℕ}(K:0<k)(a b τ:ℂ)
    (A:‖a‖=1)(B:‖b‖=1)(T:‖τ‖=1)
    (NT:∀n:ℤ,(a/b)^n=1→n=0)
    (NR:∀d:ℕ,0<d→d≤m+1→∀p:ℤ,τ^d*b^(k*d)*(a/b)^(p*(k:ℤ))≠1):
    ∃x y:ChainSeed.RotLabels k→ℂ→Fin (m+1)→ℂ,∃w:ℝ,0<w∧
      (∀ᶠt:ℂ in 𝓝[≠](0:ℂ),∀p,
        solutions k τ (pairedMass a b t) (x p t) (y p t)∧
        configurationRegular (pairedMass a b t) (x p t) (y p t)∧
        Function.Injective (x p t)∧Function.Injective (y p t))∧
      (∀ᶠt:ℂ in 𝓝 0,∀p q,p≠q→
        ¬∃σ ρ:Equiv.Perm (Fin (m+1)),x p t=x q t∘σ∧y p t=y q t∘ρ)∧
      Tendsto (fun t=>∑p:ChainSeed.RotLabels k,handleElement k τ (pairedMass a b t) (x p t) (y p t))
        (𝓝[≠](0:ℂ)) (𝓝 ((-1:ℂ)^((m+1)^2)*(w:ℂ))):=by
  have Z(z:ℂ)(H:‖z‖=1):z≠0:=by intro E;rw [E,norm_zero] at H;exact zero_ne_one H
  obtain ⟨D,da,db,dt⟩:=choose_chain_seed (m:=m) a b τ K (Z a A) (Z b B) (Z τ T) NT NR
  obtain ⟨x,y,w,hW,legal,sep,lim⟩:=D.compact_rotated_chain_sector (Complex.isPrimitiveRoot_exp k K.ne')
    (by rw [da];exact A) (by rw [db];exact B) (by rw [dt];exact T)
  exact ⟨x,y,w,hW,by simpa only [da,db,dt] using legal,sep,by simpa only [da,db,dt] using lim⟩

#print axioms external_fugacity_odd_sector
end AdS4CFT3.Twisted.CyclicSector.Star.OddChain

