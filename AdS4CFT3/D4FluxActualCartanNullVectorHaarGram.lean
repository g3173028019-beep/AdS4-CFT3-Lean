import AdS4CFT3.D4FluxActualSpinVectorSlotCoordinates
import AdS4CFT3.D4FluxActualSpinDeckDiracCovariance
import AdS4CFT3.D4FluxActualSpinPlaneHaarSelection

/-! # Genuine null vector covector Gram for actual angular Haar pairing

The old unnormalized true complex null coframe has its
actual Hermitian Gram equal to twice identity. This is
proved from the genuine Cartesian components and the
already verified inverse matrix U†/2, not assigned as
a representation-space normalization. Thus expanding
an actual vector-spinor in these null slots multiplies
its vector Haar pairing by precisely two.
-/
noncomputable section
namespace AdS4CFT3.D4FluxActualCartanNullVectorHaarGram
open D4FluxActualNullCoframeTransform (nullCov nullify realCov)
open D4FluxActualTensorNullCoordinates (realCov_eval)
open D4FluxActualSpinDeckDiracCovariance (same_even same_odd same_sign)
open D4FluxRaritaHopfBasisTransform (U V realEntry imagEntry inverse)
open D4FluxActualSpinVectorSlotCoordinates (writeSlots)
open D4FluxActualRealScalarSpinGradientNorm (Field fieldPair)
open D4FluxActualSpinPlaneHaarSelection (fieldPair_scale eval_scaled)
open D4FluxRealSphereRotationalGreen (pair)
open D4FluxActualHaarAmbientGradientEnergy (pairing_sum_right)
open D4FluxActualScalarSpinNormIntertwiner (evaluated)
open D4FluxRealSpherePolynomialDensity (evalPoly)
open D4FluxRaritaActualPolynomialOps (F)
open D4FluxRaritaWeylCliffordAlgebra (Axis)
open D4FluxEightCliffordChiralRealization (Ket)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 120000

theorem actual_null_cov_entry (i a:Axis):nullCov i a=U a i:=by
  unfold nullCov nullify U realEntry imagEntry
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,realCov_eval,same_even,same_odd,same_sign]
  by_cases H:a=D4FluxActualNullCoframeTransform.evenAxis (D4FluxActualNullCoframeTransform.plane i) <;>
    by_cases G:a=D4FluxActualNullCoframeTransform.oddAxis (D4FluxActualNullCoframeTransform.plane i) <;>
    simp [H,G,eq_comm] <;>ring

theorem actual_star_U (i a:Axis):star (U a i)=(2:ℂ)*V i a:=by
  unfold U V
  rw [Complex.star_def]
  simp [map_add,map_mul,Complex.conj_I]
  ring

theorem actual_null_cov_gram (i j:Axis):
    (∑a:Axis,star (nullCov i a)*nullCov j a)=if i=j then 2 else 0:=by
  simp only [actual_null_cov_entry,actual_star_U,mul_assoc,←Finset.mul_sum,inverse]
  split <;>norm_num

end D4FluxActualCartanNullVectorHaarGram
#print axioms AdS4CFT3.D4FluxActualCartanNullVectorHaarGram.actual_null_cov_gram
