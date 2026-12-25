import AdS4CFT3.D4FluxActualTensorNullHopfCharacter
import AdS4CFT3.D4FluxActualCartanVectorPlaneCovector
import AdS4CFT3.D4FluxActualScalarPlaneCoefficient

/-! # Actual independent real plane action on symmetric ambient tensor fields

The geometric pullback rotates the base point and both genuine
covector slots by the same real plane rotation. The prior
invertible null tensor slot transform diagonalizes this
actual action. Each tensor component contributes its two
single-plane exterior weights, in addition to the scalar
orbital monomial occupation. This is the linear angular
tensor action, not an assumed Spin(8) weight table.
-/
noncomputable section
namespace AdS4CFT3.D4FluxActualTensorCartanPlaneAction
open D4FluxAmbientFormOscillator (Axis)
open D4FluxActualAmbientExteriorForms (P)
open D4FluxActualTensorPolynomialTT (Field VecField)
open D4FluxActualNullCoframeTransform (Coframe nullCov realCov polynomialTransform polynomialInverse poly_left poly_right)
open D4FluxActualTensorHighestHopfCharacter (coframe_reconstruct)
open D4FluxActualTensorNullCoordinates (write read read_write write_read)
open D4FluxActualTensorNullHopfCharacter (pure write_sum)
open D4FluxActualCartanVectorPlaneCovector (planeCovTurn planeCov_null)
open D4FluxActualScalarPlaneRotation (planePoly planePoly_C)
open D4FluxActualScalarPlaneCoefficient (true_plane_coeff)
open D4FluxActualFockPlaneWeights (slotPlaneWeight)
open D4FluxActualSpinPlanePolynomialCharge (planeMonWeight)
open D4FluxActualFormCircleCharacter (phase phase_add_charge)
open MvPolynomial
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 130000

def planeEntry (a:Fin 4) (t:ℝ) (i j:Axis):ℂ:=planeCovTurn a t (realCov j) i

def tensorPlaneTurn (a:Fin 4) (t:ℝ) (T:Field):Field:=fun ij=>
  ∑i:Axis,∑j:Axis,C (planeEntry a t ij.1 i*planeEntry a t ij.2 j)*planePoly a t (T (i,j))

theorem planeEntry_sum (a:Fin 4) (t:ℝ) (w:Coframe) (i:Axis):
    (∑j:Axis,planeEntry a t i j*w j)=planeCovTurn a t w i:=by
  have E:=congrArg (fun v:Coframe=>v i) (congrArg (planeCovTurn a t) (coframe_reconstruct w))
  simp only [map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul] at E
  simpa [planeEntry,mul_comm] using E

theorem simple_tensor_plane (a:Fin 4) (t:ℝ) (w z:Coframe) (f:P) (i j:Axis):
    tensorPlaneTurn a t (fun ab=>C (w ab.1*z ab.2)*f) (i,j)=
      C ((planeCovTurn a t w) i*(planeCovTurn a t z) j)*planePoly a t f:=by
  simp only [tensorPlaneTurn,map_mul,planePoly_C]
  calc
    _=(∑u:Axis,∑v:Axis,C ((planeEntry a t i u*w u)*(planeEntry a t j v*z v)))*planePoly a t f:=by
      simp only [Finset.sum_mul,map_mul]
      apply Finset.sum_congr rfl;intro u _
      apply Finset.sum_congr rfl;intro v _
      ring
    _=C ((∑u:Axis,planeEntry a t i u*w u)*(∑v:Axis,planeEntry a t j v*z v))*planePoly a t f:=by
      simp only [Finset.sum_mul,Finset.mul_sum,map_sum]
      rw [Finset.sum_comm]
    _=_:=by rw [planeEntry_sum,planeEntry_sum,map_mul]

theorem pure_tensor_plane (a:Fin 4) (t:ℝ) (u v:Axis) (f:P) (i j:Axis):
    tensorPlaneTurn a t (D4FluxActualTensorNullHopfCharacter.pure u v f) (i,j)=
      C (nullCov u i*nullCov v j)*
        (phase (slotPlaneWeight a u+slotPlaneWeight a v) t • planePoly a t f):=by
  unfold D4FluxActualTensorNullHopfCharacter.pure
  rw [simple_tensor_plane,planeCov_null,planeCov_null,phase_add_charge]
  simp only [Pi.smul_apply,smul_eq_mul,smul_eq_C_mul,map_mul]
  ring

def tensorPlaneTurnLin (a:Fin 4) (t:ℝ):Field→ₗ[ℂ]Field where
  toFun:=tensorPlaneTurn a t
  map_add' T U:=by
    funext ij
    simp [tensorPlaneTurn,map_add,mul_add,Finset.sum_add_distrib]
  map_smul' r T:=by
    funext ij
    simp [tensorPlaneTurn,map_smul,mul_smul_comm,←Finset.smul_sum]

theorem actual_plane_tensor_write (a:Fin 4) (t:ℝ) (T:Field):
    tensorPlaneTurn a t (write T)=
      write (fun ij=>phase (slotPlaneWeight a ij.1+slotPlaneWeight a ij.2) t • planePoly a t (T ij)):=by
  change tensorPlaneTurnLin a t (write T)=_
  rw [write_sum,map_sum]
  simp only [map_sum]
  rw [write_sum]
  funext ij
  rcases ij with ⟨i,j⟩
  simp only [Finset.sum_apply]
  apply Finset.sum_congr rfl;intro u _
  apply Finset.sum_congr rfl;intro v _
  exact pure_tensor_plane a t u v (T (u,v)) i j

theorem actual_plane_tensor_read (a:Fin 4) (t:ℝ) (T:Field):
    read (tensorPlaneTurn a t T)=fun ij=>
      phase (slotPlaneWeight a ij.1+slotPlaneWeight a ij.2) t • planePoly a t (read T ij):=by
  have E:=actual_plane_tensor_write a t (read T)
  rw [write_read] at E
  rw [E,read_write]

def coeffNull (T:Field) (ij:Axis×Axis) (e:Axis→₀ℕ):ℂ:=
  (polynomialInverse (read T ij)).coeff e

def tensorWeight (a:Fin 4) (ij:Axis×Axis) (e:Axis→₀ℕ):ℤ:=
  planeMonWeight a e+slotPlaneWeight a ij.1+slotPlaneWeight a ij.2

theorem actual_plane_tensor_coeff (a:Fin 4) (t:ℝ) (T:Field) (ij:Axis×Axis) (e:Axis→₀ℕ):
    coeffNull (tensorPlaneTurn a t T) ij e=phase (tensorWeight a ij e) t*coeffNull T ij e:=by
  rw [coeffNull,actual_plane_tensor_read]
  simp only [map_smul,MvPolynomial.coeff_smul,smul_eq_mul]
  have E:=true_plane_coeff a t (polynomialInverse (read T ij)) e
  rw [poly_right] at E
  rw [E,coeffNull,tensorWeight,phase_add_charge,phase_add_charge,phase_add_charge]
  ring

end D4FluxActualTensorCartanPlaneAction
#print axioms AdS4CFT3.D4FluxActualTensorCartanPlaneAction.actual_plane_tensor_coeff
