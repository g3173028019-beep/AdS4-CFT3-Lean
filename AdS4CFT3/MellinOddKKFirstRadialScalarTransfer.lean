import AdS4CFT3.MellinOddKKEvenBandPivot
import AdS4CFT3.MellinOddKKFirstRadialPublishedFactor
/-!
# The exceptional J=0 first radial descendant

At zero spin the true integrated Mack/Barnes source has just
one radial shell and one unmarked column. The same analytic
upper-wave formula is regular here; the J−2 wave is absent.
This verifies the scalar endpoint by the original normalized
block rather than taking a limit from nonzero spin.
-/
namespace AdS4CFT3.MellinOddKKFirstRadialScalarTransfer
open Finset
open MellinOddKKChargeReadout (a₀ head₀ mag₀ block₀)
open MellinOddKKCompositionQuadrature (poch)
open MellinOddKKFirstRadialPublishedFactor (X)
open MellinOddKKRationalPhysicalProjection (transfer)
open MellinOddKKFastWardFiniteBand (block jet)
noncomputable section

theorem original (p i:ℕ) (hp:1<(p:ℚ)):
    block p i 0 1 0=head₀ p i 0*X (a₀ p+i) 0:=by
  let A:=a₀ (p:ℚ)+i
  have A0:1/2<A:=by unfold A a₀;linarith [Nat.cast_nonneg (α:=ℚ) i]
  have E:((↑((p:ℤ)+4+2*i):ℚ)/2)=A:=by unfold A a₀;push_cast;ring
  unfold block
  norm_num only [one_ne_zero,if_false,zero_add,Nat.zero_div,Nat.min_zero,Nat.add_zero,Nat.zero_le,
    Nat.not_lt_zero,Nat.reduceLeDiff,show min 1 (0/2)=0 by decide]
  rw [E]
  norm_num [MellinOddKKTriangularReplay.addTerms,MellinOddKKIntegerReplay.radial,
    MellinOddKKIntegerAngular.denom,MellinOddKKDescendantFourLegFactor.scale,
    jet,MellinOddKKDescendantReducedNode.d₀,MellinOddKKDescendantColumnProfile.profile,
    MellinOddKKMarkedSpinTriangle.outer,MellinOddKKMarkedBarnesCoefficient.common,
    MellinOddKKDirichletNodeFunctional.B,MellinOddKKBarnesNewtonCoordinates.opposite,poch]
  have Z:A*A/A^2=1:=by
    have H:A≠0:=by linarith
    field_simp [H] <;> ring
  rw [Z,mul_one]
  change head₀ p i 0*mag₀ A 0 1=head₀ p i 0*X A 0
  unfold mag₀ X
  norm_num [poch]
  have D1:2*A-1/2≠0:=by linarith
  have D2:2*A-1≠0:=by linarith
  have D3:4*A-1≠0:=by linarith
  field_simp [D1,D2,D3] <;> ring_nf
  left
  have H1:-1+A*4≠0:=by linarith
  have H2:1-A*6+A^2*8≠0:=by
    rw [show 1-A*6+A^2*8=(2*A-1)*(4*A-1) by ring]
    exact mul_ne_zero D2 D3
  field_simp [H1,H2] <;> ring

theorem actual (p i:ℕ) (hp:1<(p:ℚ)):
    transfer p i 0 1 0=head₀ p i 0*X (a₀ p+i) 0:=by
  rw [←MellinOddKKEvenBandPivot.block_exact p i 0 1 0 hp]
  unfold MellinOddKKEvenBandPivot.block
  rw [ite_eq_left (by decide)]
  norm_num only [Nat.zero_sub,Nat.mul_zero]
  rw [MellinOddKKEvenBandPivot.pivot]
  simp only [Nat.mul_zero,Nat.add_zero,Finset.univ_eq_empty,Finset.sum_empty,sub_zero]
  exact original p i hp

#print axioms actual
end
end AdS4CFT3.MellinOddKKFirstRadialScalarTransfer
