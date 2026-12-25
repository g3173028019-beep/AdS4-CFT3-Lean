import AdS4CFT3.D4FluxRealSphereRotationalGreen
import AdS4CFT3.D4FluxRaritaHopfPolynomialCoordinates

/-! # The actual simultaneous four-plane Hopf rotation on real S⁷

This is the same round sphere and angular measure used in the
ordinary and TT Hilbert spectral proofs. Compose the four genuine
mutually orthogonal Cartan-plane rotations. The checked coordinates
of the composition identify it with the geometric Hopf action
z↦exp(it)z and give its group law and full-circle periodicity. -/
noncomputable section
namespace AdS4CFT3.D4FluxActualHopfSphereRotation
open D4FluxRealSphereRotationalGreen (rotate rotate_preserving moved moved_value)
open D4FluxRealSphereAngularMeasure (angular)
open D4FluxRaritaHomogeneousSphereRestriction (Sphere complexify)
open D4FluxRealSpherePolynomialDensity (coord evalPoly eval_apply)
open D4FluxRaritaWeylCliffordAlgebra (Axis)
open D4FluxRaritaHopfNullClifford (even odd dual vectorWeight)
open D4FluxRaritaHopfBasisTransform (U realEntry imagEntry)
open D4FluxRaritaHopfPolynomialCoordinates (z)
open MeasureTheory
def hopf (t:ℝ):Sphere≃ₜ Sphere:=
  (rotate 0 1 t).trans ((rotate 2 3 t).trans ((rotate 4 5 t).trans (rotate 6 7 t)))
theorem preserving (t:ℝ):MeasurePreserving (hopf t) angular angular:=
  (rotate_preserving 6 7 t).comp ((rotate_preserving 4 5 t).comp
    ((rotate_preserving 2 3 t).comp (rotate_preserving 0 1 t)))
theorem coord_plane (i j a:Axis) (t:ℝ) (n:Sphere):
    coord a (rotate i j t n)=
      if i=j then coord a n else if a=i then (Real.cos t:ℂ)*coord i n-(Real.sin t:ℂ)*coord j n
      else if a=j then (Real.sin t:ℂ)*coord i n+(Real.cos t:ℂ)*coord j n else coord a n:=by
  rw [←moved_value]
  unfold moved
  split_ifs <;> simp [Complex.real_smul,ContinuousMap.smul_apply,ContinuousMap.add_apply,ContinuousMap.sub_apply]

theorem coordinate (a:Axis) (t:ℝ) (n:Sphere):
    coord a (hopf t n)=(Real.cos t:ℂ)*coord a n-
      (vectorWeight a:ℂ)*(Real.sin t:ℂ)*coord (dual a) n:=by
  fin_cases a <;>
    simp [hopf,coord_plane,vectorWeight,dual,Fin.ofNat] <;>ring

theorem coordinate_mul (t s:ℝ) (n:Sphere) (a:Axis):
    coord a (hopf t (hopf s n))=coord a (hopf (t+s) n):=by
  have h:dual (dual a)=a:=D4FluxRaritaHopfNullClifford.dual_involutive a
  have H:vectorWeight (dual a)= -vectorWeight a:=by fin_cases a <;>decide
  have Q:(vectorWeight a:ℂ)^2=1:=by
    unfold vectorWeight;split_ifs <;>norm_num
  rw [coordinate,coordinate,coordinate,coordinate,h,H,Int.cast_neg,Real.cos_add,Real.sin_add]
  push_cast only [Complex.ofReal_add,Complex.ofReal_sub,Complex.ofReal_mul]
  linear_combination -(Real.sin t:ℂ)*(Real.sin s:ℂ)*coord a n * Q
theorem additive (t s:ℝ) (n:Sphere):hopf t (hopf s n)=hopf (t+s) n:=by
  apply Subtype.ext
  funext a
  exact Complex.ofReal_injective (coordinate_mul t s n a)
theorem zero (n:Sphere):hopf 0 n=n:=by
  apply Subtype.ext;funext a
  apply Complex.ofReal_injective
  change coord a (hopf 0 n)=coord a n
  rw [coordinate]
  simp
theorem periodic (t:ℝ) (n:Sphere):hopf (t+2*Real.pi) n=hopf t n:=by
  apply Subtype.ext;funext a
  apply Complex.ofReal_injective
  change coord a (hopf (t+2*Real.pi) n)=coord a (hopf t n)
  rw [coordinate,coordinate,Real.cos_add_two_pi,Real.sin_add_two_pi]
end D4FluxActualHopfSphereRotation
#print axioms AdS4CFT3.D4FluxActualHopfSphereRotation.coordinate
#print axioms AdS4CFT3.D4FluxActualHopfSphereRotation.additive
