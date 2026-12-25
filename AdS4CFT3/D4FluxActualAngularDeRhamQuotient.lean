import AdS4CFT3.D4FluxActualAngularExteriorComplex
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

def ambientStar (p q:ℕ) (h:p+q=7):Tangent p→ₗ[ℂ] Tangent q:=
  ( (sphereStar p).comp (Tangent p).subtype).codRestrict (Tangent q) (fun T=>by
    apply (tangent_mem _ _).mpr
    refine ⟨?_,sphereStar_radial p _⟩
    have E:=sphereStar_grade (p:=p) (by omega) ((tangent_mem p T.1).mp T.2).1
    have K:7-p=q:=by omega
    rwa [K] at E)
theorem ambientStar_val (p q:ℕ) (h:p+q=7) (T:Tangent p):
    (ambientStar p q h T).1=sphereStar p T.1:=rfl
theorem star_kernel (p q:ℕ) (h:p+q=7):LinearMap.ker (rep p) ≤
    LinearMap.ker ((rep q).comp (ambientStar p q h)):=by
  intro T hT
  rw [LinearMap.mem_ker] at hT ⊢
  change rep q (ambientStar p q h T)=0
  apply (rep_zero_iff _ _).mpr
  exact star_vanishes p ((rep_zero_iff _ _).mp hT)
def angularStar (p q:ℕ) (h:p+q=7):I p→ₗ[ℂ] I q:=
  descend (V:=Tangent p) (W:=I p) (Z:=I q) (rep p) ((rep q).comp (ambientStar p q h)) (rep_surjective p) (star_kernel p q h)
theorem angularStar_rep (p q:ℕ) (h:p+q=7) (T:Tangent p):
    angularStar p q h (rep p T)=rep q (ambientStar p q h T):=by
  unfold angularStar
  rw [descend_apply]
  rfl
theorem angularStar_inverse (p q:ℕ) (h:p+q=7) (v:I p):
    angularStar q p (by omega) (angularStar p q h v)=v:=by
  obtain ⟨T,rfl⟩:=rep_surjective p v
  rw [angularStar_rep,angularStar_rep]
  apply Subtype.ext
  rw [rep_val,rep_val,ambientStar_val,ambientStar_val]
  have E:=sphereStar_square_restrict (p:=p) (by omega) ((tangent_mem p T.1).mp T.2).1
    ((tangent_mem p T.1).mp T.2).2
  rwa [show 7-p=q by omega] at E
def starEquiv (p q:ℕ) (h:p+q=7):I p≃ₗ[ℂ] I q:=
  { angularStar p q h with
    invFun:=angularStar q p (by omega)
    left_inv:=angularStar_inverse p q h
    right_inv:=angularStar_inverse q p (by omega) }
def actualSeven:Seven (fun p=>I p) where
  d p:=(differential p).restrictScalars ℝ
  squares:=differential_squared
  star₂:=(starEquiv 2 5 (by norm_num)).restrictScalars ℝ
  star₃:=(starEquiv 3 4 (by norm_num)).restrictScalars ℝ
theorem star₂_rep (T:Tangent 2):
    actualSeven.star₂ (rep 2 T)=rep 5 (ambientStar 2 5 (by norm_num) T):=
  angularStar_rep 2 5 (by norm_num) T
theorem star₃_rep (T:Tangent 3):
    actualSeven.star₃ (rep 3 T)=rep 4 (ambientStar 3 4 (by norm_num) T):=
  angularStar_rep 3 4 (by norm_num) T
theorem d_rep (p:ℕ) (T:Tangent p):
    actualSeven.d p (rep p T)=rep (p+1) (ambientD p T):=differential_rep p T
end D4FluxActualAngularDeRhamQuotient
#print axioms AdS4CFT3.D4FluxActualAngularDeRhamQuotient.actualSeven
