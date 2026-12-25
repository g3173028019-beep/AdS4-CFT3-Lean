import AdS4CFT3.StarConvolution
import Mathlib.Geometry.Euclidean.Inversion.Calculus
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.MeasureTheory.Function.Jacobian

/-! # Three-dimensional uniqueness / star-triangle integral
A genuine conformal inversion with its Fréchet Jacobian reduces the
absolutely convergent integral to the previous two-propagator convolution.
No external uniqueness or integral value axiom is used. -/
namespace AdS4CFT3.StarTriangle
open CFT EuclideanGeometry MeasureTheory Set Real Filter
open scoped Topology
noncomputable section

abbrev inv (a : E3) := inversion a 1
def triple (a b c x : E3) := 1/(dist x a^2*dist x b^2*dist x c^2)
def edges (a b c : E3) := dist a b*dist b c*dist c a

theorem jac (a x : E3) :
    |(fderiv ℝ (inv a) x).det|=1/(dist x a)^6 := by
  rw [inv,fderiv_inversion]
  let U:Submodule ℝ E3:=(ℝ ∙ (x-a))ᗮ
  change |LinearMap.det (((1:ℝ)/dist x a)^2 • U.reflection.toLinearMap)|=_
  simp only [LinearMap.det_smul,U.det_reflection,abs_mul,abs_pow,abs_neg,abs_one,one_pow,mul_one,
    abs_of_nonneg (by positivity : 0≤1/dist x a),show Module.finrank ℝ E3=3 by simp [E3]];ring

theorem puncture (a : E3) : inv a '' ({a}ᶜ)=({a}ᶜ) := by
  ext x;constructor
  · rintro ⟨y,hy,rfl⟩;exact fun hh=>hy ((inversion_eq_center one_ne_zero).mp hh)
  · intro hx;exact ⟨inv a x,fun hh=>hx ((inversion_eq_center one_ne_zero).mp hh),
      inversion_involution a x⟩
where inversion_involution (a x : E3) : inv a (inv a x)=x:= inversion_involutive a one_ne_zero x

theorem pull (a : E3) (f : E3→ℝ) :
    (∫ x,f x)=∫ x,(1/dist x a^6)*f (inv a x) := by
  have he:=integral_image_eq_integral_abs_det_fderiv_smul volume
    (s:=({a}ᶜ)) (f:=inv a) (f':=fun x=>fderiv ℝ (inv a) x) (measurableSet_singleton a).compl
    (fun x hx=>(hasFDerivAt_inversion (c:=a) (R:=1) (x:=x) hx).differentiableAt.hasFDerivAt.hasFDerivWithinAt)
    (inversion_injective a one_ne_zero).injOn f
  simpa only [puncture,restrict_compl_singleton,jac,smul_eq_mul] using he

theorem distance_pull {a x b : E3} (hx : x≠a) (hb : b≠a) :
    dist (inv a x) b=dist b a/dist x a * dist x (inv a b) := by
  have hb' : inv a b≠a := fun h=>hb ((inversion_eq_center one_ne_zero).mp h)
  have hh:=dist_inversion_inversion hx hb' (1:ℝ)
  change dist (inv a x) (inv a (inv a b))=1^2/(dist x a*dist (inv a b) a)*dist x (inv a b) at hh
  rw [show inv a (inv a b)=b from inversion_involutive a one_ne_zero b,
    show dist (inv a b) a=1^2/dist b a from dist_inversion_center _ _ _,one_pow] at hh
  rw [hh];field_simp [(dist_pos.mpr hx).ne',(dist_pos.mpr hb).ne']

/-- Exact, finite star-triangle coefficient with all insertion distances. -/
theorem integral {a b c : E3} (hab : a≠b) (hbc : b≠c) (hca : c≠a) :
    (∫ x,triple a b c x)=π^3/edges a b c := by
  have hb:=hab.symm
  have hbc' : inv a b≠inv a c:=fun h=>hbc (inversion_injective a one_ne_zero h)
  have hden (x:E3) (hx:x≠a) (hy:x≠inv a b) (hz:x≠inv a c) :
      (1/dist x a^6)*triple a b c (inv a x)=
      (1/(dist b a^2 * dist c a^2))*(1/(dist x (inv a b)^2*dist x (inv a c)^2)) := by
    unfold triple;rw [dist_inversion_center,one_pow,distance_pull hx hb,distance_pull hx hca]
    field_simp [(dist_pos.mpr hx).ne',(dist_pos.mpr hb).ne',(dist_pos.mpr hca).ne',
      (dist_pos.mpr hy).ne',(dist_pos.mpr hz).ne'] <;> ring
  rw [pull a (triple a b c)]
  calc
    _=∫ x:E3,(1/(dist b a^2*dist c a^2))*(1/(dist x (inv a b)^2*dist x (inv a c)^2)) :=
      integral_congr_ae <| by filter_upwards [volume.ae_ne a,volume.ae_ne (inv a b),volume.ae_ne (inv a c)] with x h0 h1 h2;exact hden x h0 h1 h2
    _=_ := by
      rw [integral_const_mul,StarConvolution.integral hbc',dist_inversion_inversion hb hca,one_pow,edges,dist_comm a b]
      field_simp [(dist_pos.mpr hb).ne',(dist_pos.mpr hca).ne',(dist_pos.mpr hbc).ne'] <;> ring

theorem integrable {a b c : E3} (hab : a≠b) (hbc : b≠c) (hca : c≠a) :
    Integrable (triple a b c) := by
  by_contra h
  have hh:=integral hab hbc hca;rw [integral_undef h] at hh
  have hpos : 0<π^3/edges a b c := div_pos (pow_pos pi_pos _) (mul_pos (mul_pos (dist_pos.mpr hab) (dist_pos.mpr hbc)) (dist_pos.mpr hca))
  linarith

#print axioms integral
end
end AdS4CFT3.StarTriangle
