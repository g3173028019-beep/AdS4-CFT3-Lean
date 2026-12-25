import AdS4CFT3.D4FluxActualTensorCartanPlaneAction

/-! # Original tangent vector's one-slot geometric Cartan action

The actual divergence and normal maps have vector targets.
Use the same literal real plane on the base and on precisely
one covector slot; the previous true null coframe read/write
diagonalizes that original action with one slot weight.
-/
noncomputable section
namespace AdS4CFT3.D4FluxActualTensorCartanVectorAction
open D4FluxActualTensorCartanPlaneAction (planeEntry planeEntry_sum)
open D4FluxActualTensorPolynomialTT (VecField)
open D4FluxActualTensorNullCoordinates (VRead VWrite VRead_write VWrite_read)
open D4FluxActualTensorNullHopfCharacter (vPure vwrite_sum)
open D4FluxActualNullCoframeTransform (Coframe nullCov polynomialTransform polynomialInverse poly_left poly_right)
open D4FluxActualCartanVectorPlaneCovector (planeCovTurn planeCov_null)
open D4FluxActualScalarPlaneRotation (planePoly planePoly_C)
open D4FluxActualScalarPlaneCoefficient (true_plane_coeff)
open D4FluxActualFockPlaneWeights (slotPlaneWeight)
open D4FluxActualSpinPlanePolynomialCharge (planeMonWeight)
open D4FluxActualFormCircleCharacter (phase phase_add_charge)
open D4FluxActualAmbientExteriorForms (P)
open D4FluxAmbientFormOscillator (Axis)
open MvPolynomial
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 100000

def vectorPlaneTurn (a:Fin 4) (t:ℝ) (v:VecField):VecField:=fun i=>
  ∑j:Axis,C (planeEntry a t i j)*planePoly a t (v j)

theorem simple_plane_vector (a:Fin 4) (t:ℝ) (w:Coframe) (f:P) (i:Axis):
    vectorPlaneTurn a t (fun j=>C (w j)*f) i=C (planeCovTurn a t w i)*planePoly a t f:=by
  simp only [vectorPlaneTurn,map_mul,planePoly_C]
  rw [←planeEntry_sum,map_sum,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  simp only [map_mul]
  ring

theorem pure_plane_vector (a:Fin 4) (t:ℝ) (j:Axis) (f:P) (i:Axis):
    vectorPlaneTurn a t (vPure j f) i=
      C (nullCov j i)*(phase (slotPlaneWeight a j) t • planePoly a t f):=by
  unfold vPure
  rw [simple_plane_vector,planeCov_null]
  simp only [Pi.smul_apply,smul_eq_mul,smul_eq_C_mul,map_mul]
  ring

def vectorPlaneTurnLin (a:Fin 4) (t:ℝ):VecField→ₗ[ℂ]VecField where
  toFun:=vectorPlaneTurn a t
  map_add' u v:=by
    funext i
    simp [vectorPlaneTurn,map_add,mul_add,Finset.sum_add_distrib]
  map_smul' r v:=by
    funext i
    simp [vectorPlaneTurn,map_smul,←Finset.smul_sum]

theorem actual_plane_vector_write (a:Fin 4) (t:ℝ) (v:VecField):
    vectorPlaneTurn a t (VWrite v)=VWrite (fun i=>phase (slotPlaneWeight a i) t • planePoly a t (v i)):=by
  change vectorPlaneTurnLin a t (VWrite v)=_
  rw [vwrite_sum,map_sum,vwrite_sum]
  funext i
  simp only [Finset.sum_apply]
  exact Finset.sum_congr rfl (fun j _=>pure_plane_vector a t j (v j) i)

theorem actual_plane_vector_read (a:Fin 4) (t:ℝ) (v:VecField):
    VRead (vectorPlaneTurn a t v)=fun i=>phase (slotPlaneWeight a i) t • planePoly a t (VRead v i):=by
  have E:=actual_plane_vector_write a t (VRead v)
  rw [VWrite_read] at E
  rw [E,VRead_write]

def vectorCoeff (v:VecField) (i:Axis) (e:Axis→₀ℕ):ℂ:=
  (polynomialInverse (VRead v i)).coeff e

def vectorWeight (a:Fin 4) (i:Axis) (e:Axis→₀ℕ):ℤ:=planeMonWeight a e+slotPlaneWeight a i

theorem actual_plane_vector_coeff (a:Fin 4) (t:ℝ) (v:VecField) (i:Axis) (e:Axis→₀ℕ):
    vectorCoeff (vectorPlaneTurn a t v) i e=phase (vectorWeight a i e) t*vectorCoeff v i e:=by
  rw [vectorCoeff,actual_plane_vector_read]
  simp only [map_smul,MvPolynomial.coeff_smul,smul_eq_mul]
  have E:=true_plane_coeff a t (polynomialInverse (VRead v i)) e
  rw [poly_right] at E
  rw [E,vectorCoeff,vectorWeight,phase_add_charge]
  ring

end D4FluxActualTensorCartanVectorAction
#print axioms AdS4CFT3.D4FluxActualTensorCartanVectorAction.actual_plane_vector_coeff
