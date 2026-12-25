import AdS4CFT3.D4FluxActualFockPlaneWeights
import AdS4CFT3.D4FluxActualFormHopfPullback

/-! # Individual-plane genuine scalar rotation in null coordinates

Unlike simultaneous Hopf rotation, one actual oriented round sphere
rotation leaves the three other complex planes fixed. Its action on
both the literal Cartesian polynomials and the null monomial basis
is computed; only null coordinate occupation in the chosen plane
contributes. This provides the real orbital factor of independent
Spin weights, with the actual invariant sphere measure.
-/
noncomputable section
namespace AdS4CFT3.D4FluxActualScalarPlaneRotation
open D4FluxActualFockPlaneWeights (slotPlaneWeight)
open D4FluxRaritaHopfNullClifford (vectorWeight)
open D4FluxActualNullCoframeTransform (evenAxis oddAxis plane positive weight axis_cases plane_even plane_odd weight_even weight_odd nullX polynomialTransform polynomialInverse poly_left poly_right poly_X poly_C null_even null_odd poly_inverse_coord)
open D4FluxActualFormCircleCharacter (phase phase_zero_charge)
open D4FluxActualFormHopfPullback (coord_plane null_value phase_plus phase_minus)
open D4FluxRealSphereRotationalGreen (rotate pull rotation_pair)
open D4FluxRealSpherePolynomialDensity (coord evalPoly eval_apply)
open D4FluxRaritaHomogeneousSphereRestriction (Sphere complexify)
open D4FluxRaritaActualPolynomialOps (P)
open D4FluxRaritaWeylCliffordAlgebra (Axis)
open MvPolynomial
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 100000

theorem real_slot_weight : ∀(a:Fin 4)(i:Axis),slotPlaneWeight a i=if plane i=a then weight i else 0:=by decide
theorem distinct_axes : ∀a:Fin 4,evenAxis a≠oddAxis a:=by decide
theorem different_planes_even : ∀(a b:Fin 4),a≠b → evenAxis a≠evenAxis b:=by decide
theorem different_planes_odd : ∀(a b:Fin 4),a≠b → oddAxis a≠oddAxis b:=by decide
theorem even_ne_odd : ∀(a b:Fin 4),evenAxis a≠oddAxis b:=by decide

def planePoint (a:Fin 4) (t:ℝ):Sphere≃ₜ Sphere:=rotate (evenAxis a) (oddAxis a) t

theorem own_even (a:Fin 4) (t:ℝ) (x:Sphere):
    coord (evenAxis a) (planePoint a t x)=
      (Real.cos t:ℂ)*coord (evenAxis a) x-(Real.sin t:ℂ)*coord (oddAxis a) x:=by
  simp [planePoint,coord_plane,distinct_axes]
theorem own_odd (a:Fin 4) (t:ℝ) (x:Sphere):
    coord (oddAxis a) (planePoint a t x)=
      (Real.cos t:ℂ)*coord (oddAxis a) x+(Real.sin t:ℂ)*coord (evenAxis a) x:=by
  simp [planePoint,coord_plane,distinct_axes,(distinct_axes a).symm] <;> ring

theorem other_even (a b:Fin 4) (H:b≠a) (t:ℝ) (x:Sphere):
    coord (evenAxis b) (planePoint a t x)=coord (evenAxis b) x:=by
  simp [planePoint,coord_plane,distinct_axes,different_planes_even b a H,even_ne_odd]
theorem other_odd (a b:Fin 4) (H:b≠a) (t:ℝ) (x:Sphere):
    coord (oddAxis b) (planePoint a t x)=coord (oddAxis b) x:=by
  simp [planePoint,coord_plane,distinct_axes,different_planes_odd b a H,(even_ne_odd a b).symm]

theorem own_null_plus (a:Fin 4) (t:ℝ) (x:Sphere):
    eval (complexify (planePoint a t x).1) (nullX (evenAxis a))=
      phase 1 t*eval (complexify x.1) (nullX (evenAxis a)):=by
  rw [null_value,null_value,null_even,null_even,phase_plus,own_even,own_odd]
  simp only [smul_eq_mul]
  linear_combination -(Real.sin t:ℂ)*coord (oddAxis a) x*Complex.I_mul_I

theorem own_null_minus (a:Fin 4) (t:ℝ) (x:Sphere):
    eval (complexify (planePoint a t x).1) (nullX (oddAxis a))=
      phase (-1) t*eval (complexify x.1) (nullX (oddAxis a)):=by
  rw [null_value,null_value,null_odd,null_odd,phase_minus,own_even,own_odd]
  simp only [smul_eq_mul]
  linear_combination -(Real.sin t:ℂ)*coord (oddAxis a) x*Complex.I_mul_I

theorem plane_null_phase (a:Fin 4) (i:Axis) (t:ℝ) (x:Sphere):
    eval (complexify (planePoint a t x).1) (nullX i)=
      phase (slotPlaneWeight a i) t*eval (complexify x.1) (nullX i):=by
  rw [real_slot_weight]
  by_cases H:plane i=a
  · rw [if_pos H]
    have A:=axis_cases i
    by_cases B:positive i
    · rw [if_pos B,H] at A
      rw [←A,weight_even,own_null_plus]
    · rw [if_neg B,H] at A
      rw [←A,weight_odd,own_null_minus]
  · rw [if_neg H,phase_zero_charge,one_mul,null_value,null_value]
    have A:=axis_cases i
    by_cases B:positive i
    · rw [if_pos B] at A
      rw [←A,null_even,null_even,other_even a (plane i) H,other_odd a (plane i) H]
    · rw [if_neg B] at A
      rw [←A,null_odd,null_odd,other_even a (plane i) H,other_odd a (plane i) H]

def planePoly (a:Fin 4) (t:ℝ):P→ₐ[ℂ]P:=
  (aeval fun i:Axis=>phase (slotPlaneWeight a i) t • nullX i).comp polynomialInverse
theorem planePoly_null (a:Fin 4) (t:ℝ) (i:Axis):
    planePoly a t (nullX i)=phase (slotPlaneWeight a i) t • nullX i:=by
  rw [planePoly,AlgHom.comp_apply,poly_inverse_coord,aeval_X]
theorem planePoly_C (a:Fin 4) (t:ℝ) (c:ℂ):planePoly a t (C c)=C c:=by simp [planePoly]
theorem planePoly_eval (a:Fin 4) (t:ℝ) (x:Sphere) (f:P):
    evalPoly (planePoly a t f) x=evalPoly f (planePoint a t x):=by
  rw [eval_apply,eval_apply,←poly_right f]
  generalize polynomialInverse f=g
  induction g using MvPolynomial.induction_on with
  | C c=>rw [poly_C,planePoly_C,eval_C,eval_C]
  | add h g hh hg=>simp [map_add,hh,hg]
  | mul_X h i hh=>
    rw [map_mul,poly_X,map_mul,map_mul,hh,map_mul,planePoly_null,MvPolynomial.smul_eq_C_mul,map_mul,eval_C,plane_null_phase]

theorem plane_poly_pull (a:Fin 4) (t:ℝ) (f:P):
    evalPoly (planePoly a t f)=pull (evenAxis a) (oddAxis a) t (evalPoly f):=by
  ext x
  exact planePoly_eval a t x f

end D4FluxActualScalarPlaneRotation
#print axioms AdS4CFT3.D4FluxActualScalarPlaneRotation.plane_null_phase
#print axioms AdS4CFT3.D4FluxActualScalarPlaneRotation.plane_poly_pull
