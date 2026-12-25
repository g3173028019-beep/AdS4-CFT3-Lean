import AdS4CFT3.D4FluxLevelOneWeightOneSupport
import AdS4CFT3.D4FluxRegularMagneticGround
import AdS4CFT3.D4FluxRepeatedPairMagneticGround
import AdS4CFT3.D4FluxMagneticGroundScaling
import AdS4CFT3.D4FluxCompleteIndexWeightOne

/-! # The full rank-two, level-one ordinary index at physical weight one

After Gauss projection the vacuum and the mixed (1,−1) sector
each contribute the four mesonic flavors; the two distinct ways
to carry topological charge +2 give two copies of the positive
triplet, and similarly for −2. The coefficient is 20 unrefined,
decomposed as 6+8+6 across Q=+2,0,−2. This finite-rank result
includes the Weyl projection of the two equal nonzero charges
and is calculated from the full infinite GNO sum, not a
symmetric-product postulate. -/
noncomputable section
namespace AdS4CFT3.D4FluxLevelOneWeightOneRankTwo
open D4FluxNonabelianOrdinaryIndexShell (Flux)
open D4FluxNonabelianHolonomyShell (projected)
open D4FluxCompleteIndexFiniteSum (full)
open D4FluxLevelOneWeightOneSupport (pair six representative domain full_trace)
open D4FluxRankTwoGroundCharacter (chi)
open D4FluxFirstMagneticIndexWindow (up)
open D4FluxRegularMagneticGround (threshold amount)
open D4FluxRegularMagneticDeterminant (flavor orientation)
open D4FluxRepeatedPairMagneticGround (common)
open D4FluxMagneticGroundScaling (scale)
theorem plus (r s:ℂ):projected 2 1 (pair 2 0) (pair 2 0) r s=chi 2 r := by
  have e:pair 2 0=scale 2 (up 1):=by funext i;fin_cases i <;>norm_num [scale,up,pair,Pi.single_apply]
  rw [e];exact D4FluxMagneticGroundScaling.single 1 1 2 (by decide) r s
theorem minus (r s:ℂ):projected 2 1 (pair 0 (-2)) (pair 0 (-2)) r s=chi 2 s := by
  let p:=Equiv.swap (0:Fin 2) 1
  have e:pair 0 (-2)=(-pair 2 0) ∘ p:=by funext i;fin_cases i <;>norm_num [p,pair]
  rw [e,D4FluxIndexWeylChamberIntegral.coefficients,D4FluxIndexChargeConjugation.fixed,plus]
theorem juxtaposed (r s:ℂ):
    projected 2 1 (pair 1 (-1)) (pair 1 (-1)) r s=(r+r⁻¹)*(s+s⁻¹) := by
  let m:=pair 1 (-1)
  have I:Function.Injective m:=by intro i j h;fin_cases i <;>fin_cases j <;>simp_all [m,pair]
  have Z:∀i,m i≠0:=by intro i;fin_cases i <;>norm_num [m,pair]
  have D:threshold 1 m=2:=by norm_num [threshold,amount,m,pair,Fin.sum_univ_two]
  have e:=D4FluxRegularMagneticGround.ground 1 m I Z r s
  rw [D] at e;refine e.trans ?_
  simp [Fin.prod_univ_two,amount,flavor,orientation,m,pair,D4FluxRankTwoGroundCharacter.one]
def table (r s:ℂ) (i:Fin 6):ℂ:=
  ![(r+r⁻¹)*(s+s⁻¹),chi 2 r,chi 2 s,chi 2 r,chi 2 s,(r+r⁻¹)*(s+s⁻¹)] i
theorem channels (r s:ℂ) (i:Fin 6):projected 2 1 (six i) (six i) r s=table r s i := by
  have O:pair 0 0=0:=by funext j;fin_cases j <;>rfl
  have P:pair 1 1=common 2:=by funext j;fin_cases j <;>rfl
  have M:pair (-1) (-1)= -common 2:=by funext j;fin_cases j <;>rfl
  fin_cases i
  · change projected 2 1 (pair 0 0) (pair 0 0) r s=_;rw [O];exact D4FluxCompleteIndexWeightOne.middle 1 1 r s
  · exact plus r s
  · exact minus r s
  · change projected 2 1 (pair 1 1) (pair 1 1) r s=_;rw [P];exact D4FluxRepeatedPairMagneticGround.positive r s
  · change projected 2 1 (pair (-1) (-1)) (pair (-1) (-1)) r s=_;rw [M];exact D4FluxRepeatedPairMagneticGround.negative r s
  · exact juxtaposed r s
theorem index (r s:ℂ):full 2 1 2 r s=2*((r+r⁻¹)*(s+s⁻¹)+chi 2 r+chi 2 s):=by
  rw [full_trace];simp_rw [channels];simp [table,Fin.sum_univ_succ];ring
theorem unrefined:full 2 1 2 1 1=20:=by rw [index,D4FluxRankTwoGroundCharacter.dimension];norm_num
end AdS4CFT3.D4FluxLevelOneWeightOneRankTwo
#print axioms AdS4CFT3.D4FluxLevelOneWeightOneRankTwo.unrefined
