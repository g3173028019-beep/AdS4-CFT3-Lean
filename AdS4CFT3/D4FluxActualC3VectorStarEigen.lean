import AdS4CFT3.D4FluxActualTangentialSphereStar
import AdS4CFT3.D4FluxActualCoexactFormLayers

/-! # Actual coexact two-form input to the full C₃ vector Maxwell tensor

For each genuine finite angular source of exterior grade three
the polynomial radial contraction Y is a true homogeneous
tangential harmonic two-form, not an abstract eigenvector.
The actual round star on the sphere is (-1)^p R *_8; the
radius-adjusted tangential de Rham derivative applied to its
two-star vanishes exactly, and applied to the three-star of
its derivative yields minus the angular eigenvalue times the
two-star (up to radius-square, equal to one on the sphere).
These are precisely the actual coclosed and mass components
of the complete tensor residual for the eleven-dimensional
C₃ Maxwell mode. -/
noncomputable section
namespace AdS4CFT3.D4FluxActualC3VectorStarEigen
open D4FluxAmbientFormOscillator (radial euler degree exterior codiff)
open D4FluxAmbientDualRadialOscillator (radiusSquare)
open D4FluxAmbientTangentialHarmonicFormLift (tangent_mem coclosed_of_tangent)
open D4FluxActualAmbientExteriorForms (Form actual)
open D4FluxActualAmbientHodgeStar (hodge)
open D4FluxActualSphericalFormHodgeLaplacian (sphereD sphereD_grade sphereD_tangent positive_laplace_eigen)
open D4FluxActualTangentialSphereStar (sphereStar sphereStar_apply sphere_star_derivative sphereD_hom)
open D4FluxActualCoexactFormLayers (Source radial_source sourceRep sourceRep_injective eigenvalue)
open D4FluxActualHaarFormHilbertRestriction (H restrict restrict_radius)

def mode {n:ℕ} (T:Source n 2):Form:=radial actual T.1
theorem source_properties {n:ℕ} (T:Source n 2):
    euler actual (mode T)=((n:ℂ)+1) • mode T∧degree actual (mode T)=(2:ℂ) • mode T∧
    radial actual (mode T)=0∧codiff actual (mode T)=0:=by
  have E:=(tangent_mem actual _ _ _).mp (radial_source T.2)
  exact ⟨by simpa [mode,Nat.cast_add] using E.1.1.1, E.1.1.2,E.2,coclosed_of_tangent actual (radial_source T.2)⟩
theorem exact_coclosed_star {n:ℕ} (T:Source n 2):sphereD (sphereStar 2 (mode T))=0:=by
  have E:=source_properties T
  rw [sphere_star_derivative (p:=2) (by norm_num) E.2.1 E.1 E.2.2.1,E.2.2.2,map_zero,map_zero,map_zero]
theorem exact_mass_star {n:ℕ} (T:Source n 2):
    sphereD (sphereStar 3 (sphereD (mode T)))=
      -(eigenvalue n 2 • radiusSquare actual (sphereStar 2 (mode T))) :=by
  have E:=source_properties T
  have D:degree actual (sphereD (mode T))=(3:ℂ) • sphereD (mode T):=by
    simpa only [show (2:ℂ)+1=3 by norm_num] using sphereD_grade E.2.1
  rw [sphere_star_derivative (p:=3) (by norm_num) D (sphereD_hom E.1) (sphereD_tangent _)]
  have L:=positive_laplace_eigen (radial_source T.2)
  have K:codiff actual (sphereD (mode T))=-(eigenvalue n 2 • mode T):=by
    apply neg_injective
    rw [neg_neg]
    simpa [mode,eigenvalue,Nat.cast_add,show (n:ℂ)+1+6=(n:ℂ)+7 by ring] using L
  rw [K,map_neg,map_neg,map_neg,map_smul,map_smul,map_smul,sphereStar_apply]
  norm_num
theorem angular_mass_star {n:ℕ} (T:Source n 2):
    restrict 5 (sphereD (sphereStar 3 (sphereD (mode T))))=
      -(eigenvalue n 2 • restrict 5 (sphereStar 2 (mode T))) :=by
  rw [exact_mass_star,map_neg,map_smul,restrict_radius]
theorem angular_mode_ne {n:ℕ} {T:Source n 2} (hn:T≠0):restrict 2 (mode T)≠0:=by
  intro E
  apply hn
  apply sourceRep_injective n 2
  rw [map_zero]
  exact E
end D4FluxActualC3VectorStarEigen
#print axioms AdS4CFT3.D4FluxActualC3VectorStarEigen.exact_coclosed_star
#print axioms AdS4CFT3.D4FluxActualC3VectorStarEigen.angular_mass_star
