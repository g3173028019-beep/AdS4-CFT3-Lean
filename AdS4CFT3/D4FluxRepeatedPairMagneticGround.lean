import AdS4CFT3.D4FluxRepeatedPairAngularTrace
import AdS4CFT3.D4FluxCompleteIndexVacuum
import AdS4CFT3.D4FluxIndexChargeConjugation
import AdS4CFT3.D4FluxResidualBlockMeasure

/-! # Connecting the repeated (1,1) monopole to the complete ordinary index

At rank two, level one, the diagonal pair of cocharacters (1,1)
and (1,1) has both full residual unitary gauge groups. Saturation
retains *all* eight matrix scalar modes, not just two diagonal
color pairs. Both complete ordered-root products survive, with
the original (2!)⁻² divisor. Their determinant-twisted angular
trace is the SU(2) triplet. Charge conjugation gives the opposite
triplet in the (−1,−1) sector. -/
noncomputable section
namespace AdS4CFT3.D4FluxRepeatedPairMagneticGround
open MeasureTheory
open D4FluxNonabelianOrdinaryIndexShell (Flux Modes entry cost maxOcc letter singletPhase)
open D4FluxNonabelianHolonomyShell (projected stabilizer division)
open D4FluxAnyRankResidualWeylIntegral (Color Root density)
open D4FluxIndexHaarProjection (Holonomy character at_edge)
open D4FluxSaturatedMagneticDeterminant (selected slack factors)
open D4FluxCriticalGNOOscillators (active classification)
open D4FluxAbelianAllOrderFock (Local cap deg includeAtom fermion flav charge1)
open D4FluxUnitChargeScalarPair (boson)
open D4FluxSymmetricSquareHaarLetters (total weight sequence)
open D4FluxRepeatedPairAngularTrace (cs)
open D4FluxRankTwoGroundCharacter (chi)
def common (n:ℕ):Flux n:=fun _=>1
theorem scalar_matrix (r s:ℂ) (x:Holonomy (Color 2)):
    D4FluxMatchedMagneticBlocks.scalars 2 (common 2) r s x=total r x := by
  simp only [D4FluxMatchedMagneticBlocks.scalars,total,D4FluxSymmetricSquareHaarLetters.sequence,Fintype.prod_prod_type]
  apply Finset.prod_congr rfl;intro i _;apply Finset.prod_congr rfl;intro j _
  rw [Fintype.prod_bool]
  norm_num only [D4FluxMatchedMagneticBlocks.matrixPair,common,weight,true_and,ite_true,ite_false,Bool.false_eq_true]
theorem vectors (x:Holonomy (Color 2)):D4FluxMatchedMagneticBlocks.numerator (common 2) x=density x:=by
  rw [←D4FluxMatchedMagneticBlocks.roots]
  apply Finset.prod_congr rfl;intro a _
  simp only [D4FluxMatchedMagneticBlocks.rootPair,common,ite_true,D4FluxAnyRankResidualWeylIntegral.root,at_edge]
theorem coefficient (r s:ℂ) (x:Holonomy (Color 2)):
    (selected (d:=2) (common 2) (common 2) r s x).coeff 2=density x*(total r x).coeff 2 := by
  rw [D4FluxMatchedMagneticBlocks.resolved,scalar_matrix,vectors,Polynomial.coeff_C_mul]
theorem charge (x:Holonomy (Color 2)):character (singletPhase 1 (common 2) (common 2)) x=cs x := by
  simp only [cs,D4FluxDoubleChargeWeylMoments.determinant,D4FluxUnitaryMesonColorTrace.node,D4FluxResidualWeylAlternant.wave,
    character,Fintype.prod_prod_type,Fintype.prod_bool,Fin.prod_univ_two,singletPhase,common,Nat.cast_one,Bool.false_eq_true,
    ite_false,ite_true,mul_one,AddCircle.fourier_neg,map_mul];ring
theorem order:stabilizer (common 2)=2:=by
  have V:D4FluxResidualBlockMeasure.values (common 2)={1}:=by ext a;rw [D4FluxResidualBlockMeasure.mem_values];simp [common,eq_comm]
  change (∏i∈D4FluxResidualBlockMeasure.values (common 2),(D4FluxResidualBlockMeasure.count (common 2) i).factorial)=2
  rw [V,Finset.prod_singleton];norm_num [D4FluxResidualBlockMeasure.count,common,Nat.factorial]
theorem positive (r s:ℂ):projected 2 1 (common 2) (common 2) r s=chi 2 r := by
  have G:(1:ℤ)*(D4FluxNonabelianMagneticWindow.size (common 2)+D4FluxNonabelianMagneticWindow.size (common 2))=2*(2:ℕ):=by
    norm_num [D4FluxNonabelianMagneticWindow.size,common,Fin.sum_univ_two]
  rw [D4FluxSaturatedMagneticDeterminant.projected_selected 2 1 _ _ r s G]
  simp_rw [charge,coefficient,←mul_assoc]
  rw [show division (common 2) (common 2)=(4:ℂ)⁻¹ by rw [division,order];norm_num]
  exact D4FluxRepeatedPairAngularTrace.trace r
theorem negative (r s:ℂ):projected 2 1 (-common 2) (-common 2) r s=chi 2 s :=
  (D4FluxIndexChargeConjugation.fixed 2 1 (common 2) (common 2) s r).trans (positive s r)
end AdS4CFT3.D4FluxRepeatedPairMagneticGround
#print axioms AdS4CFT3.D4FluxRepeatedPairMagneticGround.positive
