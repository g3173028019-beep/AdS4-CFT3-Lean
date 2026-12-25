import AdS4CFT3.D4FluxActualOneFormCartesianCoordinates
import AdS4CFT3.D4FluxActualTensorNullCoordinates
import AdS4CFT3.D4FluxActualNullFormBasisCharge

/-! # Literal actual grade-one exterior expansion in the null coframe

The original Cartesian singleton form basis is exactly the
exterior image of the original real coframe. The true null
vector inverse and real coframe reconstruction therefore
express that original vectorForm as the actual finite sum of
its genuine scalar inverse slots tensored with literal
original null covectors. This independent algebraic bridge is
separated from the previously timed-out aggregate Hopf proof.
-/
noncomputable section
namespace AdS4CFT3.D4FluxActualOneFormNullExpansion
open D4FluxActualOneFormCartesianCoordinates (vectorForm_write)
open D4FluxActualVectorSpinCoexactBridge (vectorForm)
open D4FluxActualTensorNullCoordinates (VRead VWrite VRead_write VWrite_read)
open D4FluxActualNullCoframeTransform (nullCov realCov)
open D4FluxActualNullFormBasisCharge (covector)
open D4FluxActualExteriorBasisCreation (basis_sorted)
open D4FluxActualTensorHighestHopfCharacter (coframe_reconstruct)
open D4FluxActualAmbientExteriorForms (P A Form cov basis)
open D4FluxActualAmbientHodgeStar (S exbasis)
open D4FluxActualTensorPolynomialTT (VecField)
open D4FluxAmbientFormOscillator (Axis)
open MvPolynomial
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 100000

theorem real_singleton_covector (i:Axis):exbasis ({i}:S)=ExteriorAlgebra.ι ℂ (realCov i):=by
  rw [basis_sorted]
  simp [cov,realCov]
  rfl

theorem null_covector_real_sum (i:Axis):
    (∑j:Axis,nullCov i j • exbasis ({j}:S))=covector i:=by
  have E:=congrArg (ExteriorAlgebra.ι ℂ) (coframe_reconstruct (nullCov i))
  rw [map_sum] at E
  simp only [map_smul,←real_singleton_covector] at E
  exact E

theorem actual_vectorForm_null (v:VecField):
    vectorForm v=∑i:Axis,(VRead v i)⊗ₜ[ℂ]covector i:=by
  rw [←VWrite_read v,vectorForm_write]
  simp only [VRead_write]
  calc
    _=∑j:Axis,∑i:Axis,(VRead v i)⊗ₜ[ℂ](nullCov i j • exbasis ({j}:S)):=by
      apply Finset.sum_congr rfl;intro j _
      unfold VWrite
      rw [TensorProduct.sum_tmul]
      apply Finset.sum_congr rfl;intro i _
      rw [←smul_eq_C_mul,TensorProduct.smul_tmul]
    _=∑i:Axis,∑j:Axis,(VRead v i)⊗ₜ[ℂ](nullCov i j • exbasis ({j}:S)):=Finset.sum_comm
    _=∑i:Axis,(VRead v i)⊗ₜ[ℂ]covector i:=by
      apply Finset.sum_congr rfl;intro i _
      rw [←TensorProduct.tmul_sum,null_covector_real_sum]


end D4FluxActualOneFormNullExpansion
#print axioms AdS4CFT3.D4FluxActualOneFormNullExpansion.actual_vectorForm_null
