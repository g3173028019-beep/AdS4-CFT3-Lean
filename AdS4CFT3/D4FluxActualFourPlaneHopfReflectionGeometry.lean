import AdS4CFT3.D4FluxActualNullCoframeTransform
import AdS4CFT3.D4FluxRaritaHopfNullClifford
import AdS4CFT3.D4FluxRealSphereRotationalGreen

/-! # Actual Haar-preserving reflection of all four complex planes

The genuine null-coordinate swap in all four planes conjugates
back to the literal Cartesian sign change of the four imaginary
axes. On the real round sphere this is exactly two actual plane
rotations by π in the planes (1,3) and (5,7). Thus it preserves
the true Haar pairing, reversing the Hopf circle without using
any assumed angular normalization or abstract unitary character.
This scalar geometry is independent of the actual Spin lift.
-/
noncomputable section
namespace AdS4CFT3.D4FluxActualFourPlaneHopfReflectionGeometry
open D4FluxActualNullCoframeTransform (positive evenAxis oddAxis plane invX unnullify inv_X inverse_poly_coord polynomialTransform polynomialInverse)
open D4FluxRaritaHopfNullClifford (dual)
open D4FluxRealSphereRotationalGreen (rotate moved moved_value pull pair rotation_pair)
open D4FluxRealSpherePolynomialDensity (coord evalPoly eval_apply)
open D4FluxRaritaHomogeneousSphereRestriction (Sphere complexify)
open D4FluxRaritaActualPolynomialOps (P)
open D4FluxRaritaWeylCliffordAlgebra (Axis)
open MvPolynomial
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 120000

def realSign (i:Axis):ℝ:=if positive i then 1 else -1
theorem realSign_sq (i:Axis):realSign i^2=1:=by unfold realSign;split <;>norm_num

def mirrorX (i:Axis):P:=C (realSign i:ℂ)*X i
def mirrorPoly:P→ₐ[ℂ]P:=aeval mirrorX
theorem mirror_X (i:Axis):mirrorPoly (X i)=mirrorX i:=by simp [mirrorPoly]
theorem mirror_C (a:ℂ):mirrorPoly (C a)=C a:=by simp [mirrorPoly]

theorem dual_even : ∀a:Fin 4,dual (evenAxis a)=oddAxis a:=by decide
theorem dual_odd : ∀a:Fin 4,dual (oddAxis a)=evenAxis a:=by decide

theorem rename_inverse_coordinate (i:Axis):
    rename dual (invX i)=(realSign i:ℂ) • invX i:=by
  by_cases H:positive i=true
  · simp [invX,unnullify,realSign,H,rename_X,dual_even,dual_odd,map_smul,add_comm]
  · simp [invX,unnullify,realSign,H,rename_X,dual_even,dual_odd,map_smul] <;>module

theorem conjugated_swap:polynomialTransform.comp ((rename dual).comp polynomialInverse)=mirrorPoly:=by
  apply MvPolynomial.algHom_ext
  intro i
  change polynomialTransform (rename dual (polynomialInverse (X i)))=mirrorPoly (X i)
  rw [inv_X,rename_inverse_coordinate,map_smul,inverse_poly_coord,mirror_X,mirrorX,smul_eq_C_mul]

theorem swap_actual (f:P):
    polynomialTransform (rename dual (polynomialInverse f))=mirrorPoly f:=
  DFunLike.congr_fun conjugated_swap f

/-- The actual real oriented rotation implementing the imaginary-axis
    reflection, not a formal signed permutation of integration labels. -/
def mirrorPoint (x:Sphere):Sphere:=rotate 1 3 Real.pi (rotate 5 7 Real.pi x)

theorem pi_rotation_coord (i j a:Axis) (H:i≠j) (x:Sphere):
    coord a (rotate i j Real.pi x)=
      (if a=i∨a=j then (-1:ℂ) else 1)*coord a x:=by
  rw [←moved_value]
  by_cases A:a=i
  · subst a
    simp [moved,H,Real.cos_pi,Real.sin_pi,ContinuousMap.smul_apply]
  · by_cases B:a=j
    · subst a
      simp [moved,H,A,Real.cos_pi,Real.sin_pi,ContinuousMap.smul_apply]
    · simp [moved,H,A,B]

theorem mirror_coord (i:Axis) (x:Sphere):
    coord i (mirrorPoint x)=(realSign i:ℂ)*coord i x:=by
  unfold mirrorPoint
  rw [pi_rotation_coord 1 3 i (by decide),pi_rotation_coord 5 7 i (by decide),←mul_assoc]
  congr 1
  fin_cases i <;>norm_num [realSign,positive]

theorem mirror_poly_eval (f:P) (x:Sphere):
    evalPoly (mirrorPoly f) x=evalPoly f (mirrorPoint x):=by
  rw [eval_apply,eval_apply]
  induction f using MvPolynomial.induction_on with
  | C a=>simp [mirror_C]
  | add p q hp hq=>simp [map_add,hp,hq]
  | mul_X p i hp=>
    rw [map_mul,map_mul,hp,map_mul,mirror_X,mirrorX,map_mul,eval_C,eval_X,eval_X]
    have E:complexify (mirrorPoint x).val i=(realSign i:ℂ)*complexify x.val i:=mirror_coord i x
    rw [E]

def mirrorPull (f:C(Sphere,ℂ)):C(Sphere,ℂ):=
  pull 5 7 Real.pi (pull 1 3 Real.pi f)

theorem mirrorPoly_pull (f:P):evalPoly (mirrorPoly f)=mirrorPull (evalPoly f):=by
  ext x
  exact mirror_poly_eval f x

theorem mirror_pull_pair (f g:C(Sphere,ℂ)):pair (mirrorPull f) (mirrorPull g)=pair f g:=by
  unfold mirrorPull
  rw [rotation_pair,rotation_pair]

end D4FluxActualFourPlaneHopfReflectionGeometry
#print axioms AdS4CFT3.D4FluxActualFourPlaneHopfReflectionGeometry.swap_actual
#print axioms AdS4CFT3.D4FluxActualFourPlaneHopfReflectionGeometry.mirror_pull_pair
