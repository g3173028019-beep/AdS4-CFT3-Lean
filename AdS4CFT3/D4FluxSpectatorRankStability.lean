import AdS4CFT3.D4FluxResidualBlockMeasure
import AdS4CFT3.D4FluxRegularMagneticGround

/-! # Adding any number of uncharged colors preserves the lowest monopole coefficient

Start with any finite cocharacter m without a zero eigenvalue;
positive and negative entries and nonabelian coincidences are
allowed. In the matched (m,m) sector at D=kΣ|mᵢ|, embed it at
larger rank by appending t zero colors at each node. The original
full fixed-sector Haar coefficient is unchanged, not multiplied
by a binomial embedding count. The numerator of the unbroken
U(t)² gauge group contributes exactly (t!)², cancelling the extra
Weyl divisor. No stability is claimed above the ground threshold. -/
noncomputable section
namespace AdS4CFT3.D4FluxSpectatorRankStability
open MeasureTheory
open D4FluxNonabelianOrdinaryIndexShell (Flux singletPhase)
open D4FluxNonabelianHolonomyShell (division projected)
open D4FluxNonabelianMagneticWindow (size)
open D4FluxIndexHaarProjection (Holonomy character probability char_zero)
open D4FluxAnyRankResidualWeylIntegral (Color density)
open D4FluxSaturatedMagneticDeterminant (selected projected_selected)
open D4FluxDisjointResidualColorBlocks (join restrict l r split spectator)
open D4FluxRegularMagneticGround (threshold amount total)
open D4FluxRegularMagneticDeterminant (flavor)
open D4FluxRankTwoGroundCharacter (chi)
theorem sign_budget {n:ℕ} (k:ℕ) (m:Flux n):(k:ℤ)*(size m+size m)=2*(threshold k m:ℤ):=by rw [total];ring
theorem stable_degree {n:ℕ} (t k:ℕ) (m:Flux n):threshold k (join m (0:Flux t))=threshold k m := by
  apply Nat.cast_injective (R:=ℤ);rw [total,total,D4FluxResidualBlockMeasure.budget];simp [size]
def matterTrace {n:ℕ} (d k:ℕ) (m:Flux n) (a b:ℂ) (x:Holonomy (Color n)):ℂ:=character (singletPhase k m m) x*(selected (d:=d) m m a b x).coeff d
theorem separate {n:ℕ} (t d k:ℕ) (m:Flux n) (Z:∀i,m i≠0) (a b:ℂ) (x:Holonomy (Color (n+t))):
    matterTrace d k (join m (0:Flux t)) a b x=matterTrace d k m a b (restrict (l t) x)*density (restrict (r n) x) := by
  rw [matterTrace,D4FluxResidualBlockMeasure.cs,spectator d m Z,Polynomial.coeff_C_mul,D4FluxIndexPerturbativeWindow.free_phase,char_zero]
  unfold matterTrace;ring
theorem integral {n:ℕ} (t d k:ℕ) (m:Flux n) (Z:∀i,m i≠0) (a b:ℂ):
    (∫x,matterTrace d k (join m (0:Flux t)) a b x ∂probability (Color (n+t)))=
      (∫x,matterTrace d k m a b x ∂probability (Color n))*(t.factorial:ℂ)^2 := by
  simp_rw [separate t d k m Z];rw [D4FluxResidualBlockMeasure.integral,D4FluxTwoNodeFourierFactorization.integral]
theorem multiplier (t:ℕ):division (0:Flux t) 0*(t.factorial:ℂ)^2=1 := by
  rw [division,D4FluxCompleteIndexVacuum.group_order,pow_two]
  have E:(t.factorial:ℂ)≠0:=by exact_mod_cast (Nat.factorial_pos _).ne'
  field_simp
theorem stable {n:ℕ} (t k:ℕ) (m:Flux n) (Z:∀i,m i≠0) (a b:ℂ):
    projected (threshold k m) k (join m (0:Flux t)) (join m 0) a b=projected (threshold k m) k m m a b := by
  let p:=join m (0:Flux t)
  let d:=threshold k m
  have G:(k:ℤ)*(size p+size p)=2*d:=by rw [sign_budget,stable_degree]
  rw [projected_selected d k p p a b G,projected_selected d k m m a b (sign_budget k m)]
  change division p p*(∫x,matterTrace d k p a b x ∂probability (Color (n+t)))=division m m*(∫x,matterTrace d k m a b x ∂probability (Color n))
  rw [show p=join m (0:Flux t) from rfl,integral t d k m Z,D4FluxResidualBlockMeasure.divided m (0:Flux t) (fun i _=>Z i)]
  calc
    _=(division m m*(∫x,matterTrace d k m a b x ∂probability (Color n)))*(division (0:Flux t) 0*(t.factorial:ℂ)^2):=by ring
    _=_:=by rw [multiplier,mul_one]
theorem sorted_value {n:ℕ} (t k:ℕ) (m:Flux n) (Z:∀i,m i≠0) (I:Function.Injective m) (a b:ℂ):
    D4FluxCompleteIndexFiniteSum.atDegree (threshold k m) k (join m (0:Flux t)) (join m 0) a b=
    ∏i,chi (amount k m i) (flavor m a b i) := by
  rw [D4FluxIndexPerturbativeWindow.diagonal,stable t k m Z,D4FluxRegularMagneticGround.ground k m I Z]
end AdS4CFT3.D4FluxSpectatorRankStability
#print axioms AdS4CFT3.D4FluxSpectatorRankStability.stable
