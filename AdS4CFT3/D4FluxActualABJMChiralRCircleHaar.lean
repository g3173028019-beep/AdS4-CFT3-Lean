import AdS4CFT3.D4FluxActualABJMChiralComplexReflection
import AdS4CFT3.D4FluxActualHaarFormCircleAction

/-! # Genuine Haar-preserving chiral R circle

The reflection of the two B imaginary coordinate axes is
literally a π rotation in their real two-plane (axes 5,7).
It is therefore an SO(8) sphere isometry preserving the
actual angular measure. Conjugating the genuine Hopf
circle by this rotation gives the actual measure-preserving
N=2 chiral R action, represented unitarily on the real
sphere scalar L². Its pullback on polynomial fields agrees
with the already constructed chiral polynomial rotation. -/
noncomputable section
namespace AdS4CFT3.D4FluxActualABJMChiralRCircleHaar
open MeasureTheory MvPolynomial
open D4FluxRaritaActualPolynomialOps (P)
open D4FluxChiralRaritaTwoFormRank (Axis)
open D4FluxRaritaHomogeneousSphereRestriction (Sphere complexify)
open D4FluxActualABJMChiralComplexReflection (flip sphereReflect chiralRotate chiral_circle_eval)
open D4FluxActualABJMChiralMixedComplexStructure (handed)
open D4FluxActualNullCoframeTransform (positive plane)
open D4FluxActualFormHopfPullback (hopf preserving coord_plane)
open D4FluxRealSphereRotationalGreen (rotate rotate_preserving)
open D4FluxRealSphereAngularMeasure (angular HilbScalar embed)
open D4FluxRealSpherePolynomialDensity (coord evalPoly eval_apply)
theorem exact_reflection_rotation (n:Sphere):sphereReflect n=rotate 5 7 Real.pi n:=by
  apply Subtype.ext
  funext i
  apply Complex.ofReal_injective
  change ((flip i*n.val i:ℝ):ℂ)=((rotate 5 7 Real.pi n).val i:ℂ)
  -- read the actually rotated Cartesian coordinate
  have E:=coord_plane 5 7 i Real.pi n
  change ((rotate 5 7 Real.pi n).val i:ℂ)=_ at E
  rw [E]
  fin_cases i <;> norm_num [D4FluxActualABJMChiralComplexReflection.flip,positive,plane,handed,Real.cos_pi,Real.sin_pi,coord,complexify] <;>ring
def chiralCircle (t:ℝ):Sphere≃ₜ Sphere:=
  (rotate 5 7 Real.pi).trans ((hopf t).trans (rotate 5 7 Real.pi))
theorem chiral_preserving (t:ℝ):MeasurePreserving (chiralCircle t) angular angular:=
  (rotate_preserving 5 7 Real.pi).comp ((preserving t).comp (rotate_preserving 5 7 Real.pi))
theorem actual_chiral_circle (t:ℝ) (n:Sphere):
    chiralCircle t n=sphereReflect (hopf t (sphereReflect n)):=by
  simp only [chiralCircle,Homeomorph.trans_apply,exact_reflection_rotation]
def chiralTurn (t:ℝ):HilbScalar→L[ℂ] HilbScalar:=
  (Lp.compMeasurePreservingₗᵢ ℂ (chiralCircle t) (chiral_preserving t)).toContinuousLinearMap
theorem actual_eval_chiral_turn (t:ℝ) (f:P):
    chiralTurn t (embed (evalPoly f))=embed (evalPoly (chiralRotate t f)):=by
  have E:(evalPoly f).comp (chiralCircle t).toContinuousMap=evalPoly (chiralRotate t f):=by
    ext n
    simp only [ContinuousMap.comp_apply,Homeomorph.coe_toContinuousMap,eval_apply,actual_chiral_circle]
    exact (chiral_circle_eval t n f).symm
  rw [←E]
  rfl
end AdS4CFT3.D4FluxActualABJMChiralRCircleHaar
#print axioms AdS4CFT3.D4FluxActualABJMChiralRCircleHaar.chiral_preserving
#print axioms AdS4CFT3.D4FluxActualABJMChiralRCircleHaar.actual_eval_chiral_turn
