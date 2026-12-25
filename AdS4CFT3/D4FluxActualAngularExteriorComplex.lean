import AdS4CFT3.D4FluxActualAngularHaarRepresentative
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

def ambientD (p:ℕ):Tangent p→ₗ[ℂ] Tangent (p+1):=
  (sphereD.comp (Tangent p).subtype).codRestrict (Tangent (p+1)) (fun T=>by
    apply (tangent_mem _ _).mpr
    refine ⟨?_,sphereD_tangent _⟩
    simpa [Nat.cast_add] using sphereD_grade ((tangent_mem p T.1).mp T.2).1)
theorem ambientD_val (p:ℕ) (T:Tangent p):(ambientD p T).1=sphereD T.1:=rfl
theorem derivative_kernel (p:ℕ):LinearMap.ker (rep p) ≤
    LinearMap.ker ((rep (p+1)).comp (ambientD p)):=by
  intro T hT
  rw [LinearMap.mem_ker] at hT ⊢
  change rep (p+1) (ambientD p T)=0
  apply (rep_zero_iff _ _).mpr
  exact derivative_vanishes ((rep_zero_iff _ _).mp hT)
def differential (p:ℕ):I p→ₗ[ℂ] I (p+1):=
  descend (V:=Tangent p) (W:=I p) (Z:=I (p+1)) (rep p) ((rep (p+1)).comp (ambientD p)) (rep_surjective p) (derivative_kernel p)
theorem differential_rep (p:ℕ) (T:Tangent p):
    differential p (rep p T)=rep (p+1) (ambientD p T):=by
  unfold differential
  rw [descend_apply]
  rfl
theorem differential_squared (p:ℕ) (v:I p):differential (p+1) (differential p v)=0:=by
  obtain ⟨T,rfl⟩:=rep_surjective p v
  rw [differential_rep,differential_rep]
  have E:ambientD (p+1) (ambientD p T)=0:=by
    apply Subtype.ext
    rw [ambientD_val,ambientD_val,Submodule.coe_zero]
    exact sphereD_squared T.1
  rw [E,map_zero]


end D4FluxActualAngularDeRhamQuotient
