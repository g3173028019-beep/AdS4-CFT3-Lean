import AdS4CFT3.D4FluxLevelOneWeightOneRankTwo
import AdS4CFT3.D4FluxRankStableDegreeTwoChambers
import AdS4CFT3.D4FluxPrimitiveColorEmbedding

/-! # The full ABJM weight-one index stabilizes at rank two at level one

For N≥2 inclusion of the six actual magnetic chambers adds only
spectator colors. The residual compact integrations and Weyl
normalizations cancel exactly at this degree. Consequently every
finite interacting rank N≥2 has two copies of the mesonic quartet
and two copies of each charged triplet, including the two
distinct flux distributions at each nonzero topological charge.
This is limited to weight one and does not assert stabilization
of the entire superconformal index at a finite rank. -/
noncomputable section
namespace AdS4CFT3.D4FluxLevelOneRankStableWeightOne
open D4FluxNonabelianOrdinaryIndexShell (Flux)
open D4FluxNonabelianHolonomyShell (projected)
open D4FluxCompleteIndexFiniteSum (full)
open D4FluxDisjointResidualColorBlocks (join)
open D4FluxLevelOneWeightOneSupport (pair six)
open D4FluxRankStableDegreeTwoChambers (cochar finite_trace)
open D4FluxPrimitiveColorEmbedding (padded_zero padded_single positive negative)
open D4FluxRegularMagneticGround (threshold amount)
open D4FluxRankTwoGroundCharacter (chi)
theorem vacuum {n:ℕ} (j:Fin n) (a b:ℂ):projected 2 1 (0:Flux n) 0 a b=(a+a⁻¹)*(b+b⁻¹):=by
  cases n with
  | zero=>exact Fin.elim0 j
  | succ n=>exact D4FluxCompleteIndexWeightOne.middle n 1 a b
theorem auxiliary (t:ℕ) (m:Flux 2) (Z:∀i,m i≠0) (D:threshold 1 m=2) (a b:ℂ):
    projected 2 1 (join m (0:Flux t)) (join m 0) a b=projected 2 1 m m a b:=by
  simpa only [D] using D4FluxSpectatorRankStability.stable t 1 m Z a b
theorem unchanged (t:ℕ) (i:Fin 6) (a b:ℂ):projected 2 1 (cochar t i) (cochar t i) a b=projected 2 1 (six i) (six i) a b := by
  unfold cochar D4FluxIndexWeylChamberIntegral.chamber;rw [D4FluxIndexWeylChamberIntegral.coefficients]
  have A:pair 2 0=Pi.single 0 2:=by funext j;fin_cases j <;>norm_num [pair,Pi.single_apply]
  have B:pair 0 (-2)=Pi.single 1 (-2):=by funext j;fin_cases j <;>norm_num [pair,Pi.single_apply]
  have O:pair 0 0=0:=by funext j;fin_cases j <;>rfl
  fin_cases i
  · change projected _ _ (join (pair 0 0) (0:Flux t)) (join (pair 0 0) 0) a b=projected _ _ (pair 0 0) (pair 0 0) a b
    rw [O,padded_zero,vacuum (D4FluxDisjointResidualColorBlocks.l t (0:Fin 2)),vacuum (0:Fin 2)]
  · change projected (1*2) 1 (join (pair 2 0) (0:Flux t)) (join (pair 2 0) 0) a b=projected (1*2) 1 (pair 2 0) (pair 2 0) a b
    rw [A,padded_single];exact (positive (D4FluxDisjointResidualColorBlocks.l t (0:Fin 2)) 1 2 (by decide) a b).trans (positive (0:Fin 2) 1 2 (by decide) a b).symm
  · change projected (1*2) 1 (join (pair 0 (-2)) (0:Flux t)) (join (pair 0 (-2)) 0) a b=projected (1*2) 1 (pair 0 (-2)) (pair 0 (-2)) a b
    rw [B,padded_single];exact (negative (D4FluxDisjointResidualColorBlocks.l t (1:Fin 2)) 1 2 (by decide) a b).trans (negative (1:Fin 2) 1 2 (by decide) a b).symm
  all_goals
    apply auxiliary
    · intro j;fin_cases j <;>norm_num [six,pair]
    · norm_num [threshold,amount,six,pair,Fin.sum_univ_two]
theorem stability (t:ℕ) (a b:ℂ):full (2+t) 1 2 a b=full 2 1 2 a b := by
  rw [finite_trace,D4FluxLevelOneWeightOneSupport.full_trace];simp_rw [unchanged]
theorem index (t:ℕ) (a b:ℂ):full (2+t) 1 2 a b=2*((a+a⁻¹)*(b+b⁻¹)+chi 2 a+chi 2 b):=by rw [stability,D4FluxLevelOneWeightOneRankTwo.index]
theorem unrefined (t:ℕ):full (2+t) 1 2 1 1=20:=by rw [stability,D4FluxLevelOneWeightOneRankTwo.unrefined]
end AdS4CFT3.D4FluxLevelOneRankStableWeightOne
#print axioms AdS4CFT3.D4FluxLevelOneRankStableWeightOne.unrefined
