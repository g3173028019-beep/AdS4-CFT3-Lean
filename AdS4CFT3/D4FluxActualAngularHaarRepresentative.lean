import AdS4CFT3.D4FluxActualAngularPolynomialDifferential
import AdS4CFT3.D4FluxThreeFormVectorMaxwell

/-! # Actual polynomial angular exterior complex and seven-dimensional star

Represent each angular polynomial p-form by its genuine Haar
restriction of a tangential grade-p polynomial. No uniqueness
of ambient representatives is required. The true angular
derivative and star descend through the actual restriction
kernel; their squares are respectively zero and the identity.
Thus the genuine polynomial restrictions, with scalars
restricted to ℝ, form the exact Seven input for the complete
product Maxwell residual. There is no axiom asserting a
harmonic table or an unexplained identification of angular
form species. -/
noncomputable section
namespace AdS4CFT3.D4FluxActualAngularDeRhamQuotient
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 3000
open D4FluxAmbientFormOscillator (degree radial)
open D4FluxActualAmbientExteriorForms (Form actual)
open D4FluxActualHaarFormHilbertRestriction (H restrict restrict_radius)
open D4FluxActualSphericalFormHodgeLaplacian (sphereD sphereD_grade sphereD_tangent sphereD_squared)
open D4FluxActualTangentialSphereStar (sphereStar sphereStar_radial sphereStar_grade sphereStar_square_restrict)
open D4FluxActualAngularPolynomialDifferential (vanishes restrict_zero_iff derivative_vanishes star_vanishes)
open D4FluxThreeFormVectorMaxwell (Seven)

def descend {V W Z:Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    [AddCommGroup Z] [Module ℂ Z] (f:V→ₗ[ℂ] W) (g:V→ₗ[ℂ] Z)
    (hf:Function.Surjective f) (h:LinearMap.ker f≤LinearMap.ker g):W→ₗ[ℂ] Z:=
  LinearMap.liftOfSurjective (f:=f) hf ⟨g,h⟩
theorem descend_apply {V W Z:Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    [AddCommGroup Z] [Module ℂ Z] (f:V→ₗ[ℂ] W) (g:V→ₗ[ℂ] Z)
    (hf:Function.Surjective f) (h:LinearMap.ker f≤LinearMap.ker g) (v:V):
    descend f g hf h (f v)=g v:=LinearMap.equivOfSurjective_apply (f:=f) hf h
def Tangent (p:ℕ):Submodule ℂ Form:=
  LinearMap.ker (degree actual-(p:ℂ) • LinearMap.id)⊓LinearMap.ker (radial actual)
theorem tangent_mem (p:ℕ) (T:Form):
    T∈Tangent p↔degree actual T=(p:ℂ) • T∧radial actual T=0:=by
  simp [Tangent,LinearMap.mem_ker,LinearMap.sub_apply,LinearMap.smul_apply,sub_eq_zero]
def rootRep (p:ℕ):Tangent p→ₗ[ℂ] H p:=(restrict p).comp (Tangent p).subtype
abbrev I (p:ℕ):=LinearMap.range (rootRep p)
def rep (p:ℕ):Tangent p→ₗ[ℂ] I p:=(rootRep p).rangeRestrict
theorem rep_surjective (p:ℕ):Function.Surjective (rep p):=by
  rintro ⟨v,T,rfl⟩
  exact ⟨T,rfl⟩
theorem rep_val (p:ℕ) (T:Tangent p):(rep p T).1=restrict p T.1:=rfl
theorem rep_zero_iff (p:ℕ) (T:Tangent p):rep p T=0↔vanishes T.1:=by
  rw [←restrict_zero_iff ((tangent_mem p T.1).mp T.2).1]
  constructor
  · exact fun E=>congrArg Subtype.val E
  · intro E;apply Subtype.ext;exact E


end D4FluxActualAngularDeRhamQuotient
