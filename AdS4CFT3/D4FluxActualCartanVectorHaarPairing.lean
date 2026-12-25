import AdS4CFT3.D4FluxActualCartanNullVectorHaarGram
import AdS4CFT3.D4FluxActualTransverseReflectionHaar

/-! # Actual vector-spinor Haar pairing in the genuine null coframe

The true round Haar component pairing is sesquilinear.
Expanding the original real vector-slot write map and
summing over the real Cartesian vector axes gives the
verified actual null coframe Gram matrix. Consequently
the entire genuine vector-spinor Haar pairing is exactly
twice the sum of the actual null-slot Spin Haar pairings,
including all off-diagonal cancellation.
-/
noncomputable section
namespace AdS4CFT3.D4FluxActualCartanVectorHaarPairing
open D4FluxActualCartanNullVectorHaarGram (actual_null_cov_gram)
open D4FluxActualTransverseReflectionHaar (vectorPair)
open D4FluxActualSpinVectorSlotCoordinates (writeSlots readSlots write_read)
open D4FluxActualNullCoframeTransform (nullCov)
open D4FluxActualSpinPlaneHaarSelection (fieldPair_scale eval_scaled)
open D4FluxActualRealScalarSpinGradientNorm (Field fieldPair)
open D4FluxActualScalarSpinNormIntertwiner (evaluated)
open D4FluxActualHaarAmbientGradientEnergy (pairing_sum_right)
open D4FluxRealSphereRotationalGreen (pair)
open D4FluxRealSpherePolynomialDensity (evalPoly)
open D4FluxRaritaActualPolynomialOps (F)
open D4FluxRaritaWeylCliffordAlgebra (Axis)
open D4FluxEightCliffordChiralRealization (Ket)
open scoped InnerProductSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 120000

theorem pairing_sum_left {ι:Type*} [Fintype ι] (u:ι→C(D4FluxRaritaHomogeneousSphereRestriction.Sphere,ℂ))
    (v:C(D4FluxRaritaHomogeneousSphereRestriction.Sphere,ℂ)):
    pair (∑i,u i) v=∑i,pair (u i) v:=by
  unfold pair
  rw [map_sum,sum_inner]

theorem fieldPair_sum_left {ι:Type*} [Fintype ι] (u:ι→Field) (v:Field):
    fieldPair (∑i,u i) v=∑i,fieldPair (u i) v:=by
  unfold fieldPair
  simp only [Finset.sum_apply,pairing_sum_left]
  rw [Finset.sum_comm]

theorem fieldPair_sum_right {ι:Type*} [Fintype ι] (u:Field) (v:ι→Field):
    fieldPair u (∑i,v i)=∑i,fieldPair u (v i):=by
  unfold fieldPair
  simp only [Finset.sum_apply,pairing_sum_right]
  rw [Finset.sum_comm]

theorem eval_written_vector (b:Bool) (w:Axis→F) (j:Axis):
    evaluated b (writeSlots w j)=∑i:Axis,nullCov i j • evaluated b (w i):=by
  funext s
  simp only [evaluated,writeSlots,Finset.sum_apply,Pi.smul_apply,map_sum,map_smul]

theorem actual_written_vector_pair (b:Bool) (u v:Axis→F):
    vectorPair b (writeSlots u) (writeSlots v)=2*vectorPair b u v:=by
  unfold vectorPair
  simp only [eval_written_vector,fieldPair_sum_left,fieldPair_sum_right,fieldPair_scale]
  rw [Finset.sum_comm]
  have E(i:Axis):
      (∑a:Axis,∑j:Axis,star (nullCov i a)*nullCov j a*fieldPair (evaluated b (u i)) (evaluated b (v j)))=
        2*fieldPair (evaluated b (u i)) (evaluated b (v i)):=by
    rw [Finset.sum_comm]
    simp_rw [←Finset.sum_mul,actual_null_cov_gram]
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ H;simp [Ne.symm H]
    · simp
  calc
    _=∑j:Axis,∑i:Axis,∑a:Axis,star (nullCov i a)*nullCov j a*fieldPair (evaluated b (u i)) (evaluated b (v j)):=by
      apply Finset.sum_congr rfl
      intro j _
      exact Finset.sum_comm
    _=∑i:Axis,∑j:Axis,∑a:Axis,star (nullCov i a)*nullCov j a*fieldPair (evaluated b (u i)) (evaluated b (v j)):=Finset.sum_comm
    _=∑i:Axis,∑a:Axis,∑j:Axis,star (nullCov i a)*nullCov j a*fieldPair (evaluated b (u i)) (evaluated b (v j)):=by
      apply Finset.sum_congr rfl
      intro i _
      exact Finset.sum_comm
    _=∑i:Axis,2*fieldPair (evaluated b (u i)) (evaluated b (v i)):=Finset.sum_congr rfl fun i _=>E i
    _=_:=by rw [Finset.mul_sum]

theorem actual_null_slot_Haar_pair (b:Bool) (u v:Axis→F):
    vectorPair b u v=2*vectorPair b (readSlots u) (readSlots v):=by
  conv_lhs=>rw [←write_read u,←write_read v,actual_written_vector_pair]

end D4FluxActualCartanVectorHaarPairing
#print axioms AdS4CFT3.D4FluxActualCartanVectorHaarPairing.actual_null_slot_Haar_pair
