import AdS4CFT3.D4FluxActualQuadraticLinearProjection
import AdS4CFT3.D4FluxActualCoordinateSpinHaarNorm

/-! # Actual degree-one Fock-spinor angular quadrupole insertion

The genuine continuous physical Fock spinor field has eight
spin components, each an actual Cartesian linear harmonic.
The scalar quadrupole acts by the already derived true
degree-one Haar compression A/5 on each Cartesian
coefficient, without changing the Fock label. Thus the
full spinor-valued angular matrix is the true finite
Fock sesquilinear pairing with the Cartesian action.
This is an internal scalar insertion, not a Yukawa coupling
or an interacting scalar–spinor SCFT three-point function.
-/
noncomputable section
namespace AdS4CFT3.D4FluxActualSpinQuadraticLinearOverlap
open D4FluxActualQuadraticLinearOverlap (Mat Vec quad linear symmetric tracefree)
open D4FluxActualQuadraticLinearProjection (matrixAct compressed linear_residual)
open D4FluxActualCoordinateSpinHaarNorm (physicalField physicalPair exact_physical_pair)
open D4FluxActualRaritaProjectionHermitian (arrayPair spinPair)
open D4FluxActualFockRealCliffordCombination (spin_smul_right)
open D4FluxActualHaarAmbientGradientEnergy (pairing_sub_right)
open D4FluxActualHaarCoordinateGram (area)
open D4FluxRealSphereRotationalGreen (pair)
open D4FluxEightCliffordChiralRealization (S Ket)
open D4FluxChiralRaritaTwoFormRank (Axis)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 150000

abbrev SpinLinear:=Axis→S

def act (A:Mat) (v:SpinLinear) (i:Axis):S:=∑j:Axis,A i j • v j
def compress (A:Mat) (v:SpinLinear):SpinLinear:=(1/5:ℂ) • act A v
def insertion (A:Mat) (u v:SpinLinear):ℂ:=
  ∑s:Ket,pair (physicalField u s) (quad A*physicalField v s)

theorem compressed_component (A:Mat) (v:SpinLinear) (i:Axis) (s:Ket):
    compress A v i s=compressed A (fun j=>v j s) i:=by
  simp only [compress,act,compressed,matrixAct,Pi.smul_apply,Finset.sum_apply,smul_eq_mul]
  ring

theorem physicalField_agrees (v:SpinLinear) (s:Ket):
    physicalField v s=linear (fun j=>v j s):=rfl

theorem insertion_exact (A:Mat) (hs:symmetric A) (ht:tracefree A) (u v:SpinLinear):
    insertion A u v=physicalPair u (compress A v):=by
  unfold insertion physicalPair
  apply Finset.sum_congr rfl
  intro s _
  simp only [physicalField_agrees,compressed_component]
  have E:=linear_residual A hs ht (fun j=>v j s) (fun j=>u j s)
  rw [pairing_sub_right] at E
  exact sub_eq_zero.mp E

theorem array_smul_right {I:Type*} [Fintype I] (a:ℂ) (u v:I→S):
    arrayPair u (a • v)=a*arrayPair u v:=by
  simp only [arrayPair,Pi.smul_apply,spin_smul_right,Finset.mul_sum]

theorem exact_spin_matrix (A:Mat) (hs:symmetric A) (ht:tracefree A) (u v:SpinLinear):
    insertion A u v=area/40*arrayPair u (act A v):=by
  rw [insertion_exact A hs ht,exact_physical_pair,compress,array_smul_right]
  ring

end D4FluxActualSpinQuadraticLinearOverlap
#print axioms AdS4CFT3.D4FluxActualSpinQuadraticLinearOverlap.exact_spin_matrix
