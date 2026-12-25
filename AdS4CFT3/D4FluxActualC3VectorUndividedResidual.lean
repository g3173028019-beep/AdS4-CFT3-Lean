import AdS4CFT3.D4FluxActualC3VectorStarEigen
import AdS4CFT3.D4FluxActualAngularPolynomialDifferential
import AdS4CFT3.D4FluxThreeFormVectorMaxwell
import AdS4CFT3.D4FluxTwoFormConeHarmonics

/-! # Undivided actual C₃ vector Maxwell residual from the true finite Haar mode

For a fixed actual nonzero angular polynomial mode there is
no need to postpone the physical equivalence until a global
quotient exterior complex is packaged. Compute the three
external/internal bidegrees of d⋆δF as genuine tensor products
with the actual evaluated angular d/⋆ factors. The checked
spherical star identities kill the horizontal component and
give the Proca mass component exactly. Spherical star preserves
nonzeroness by its checked inverse and restriction kernel
preservation. The external Proca equation implies its own
Lorenz subsidiary equation. Hence the whole exact undivided
eleven-dimensional local tensor residual vanishes iff the
massive four-dimensional Proca residual vanishes, without a
surmised harmonic eigenvalue or division by an external field. -/
noncomputable section
namespace AdS4CFT3.D4FluxActualC3VectorUndividedResidual
set_option backward.isDefEq.respectTransparency false
open D4FluxActualCoexactFormLayers (Source eigenvalue)
open D4FluxActualC3VectorStarEigen (mode source_properties exact_coclosed_star angular_mass_star angular_mode_ne)
open D4FluxActualHaarFormHilbertRestriction (H restrict)
open D4FluxActualSphericalFormHodgeLaplacian (sphereD)
open D4FluxActualTangentialSphereStar (sphereStar sphereStar_grade sphereStar_square_restrict)
open D4FluxActualAngularPolynomialDifferential (restrict_zero_iff star_vanishes)
open D4FluxThreeFormVectorGauge (pure_zero)
open D4FluxThreeFormVectorMaxwell (Four kinetic proca Lorenz divergence)
open D4FluxTwoFormConeHarmonics (mass ads_radius positive unitary)
open scoped TensorProduct

variable {V:ℕ→Type*} [∀p,AddCommGroup (V p)] [∀p,Module ℝ (V p)]
def angularStarTwo {n:ℕ} (T:Source n 2):H 5:=restrict 5 (sphereStar 2 (mode T))
def angularStarThreeD {n:ℕ} (T:Source n 2):H 4:=restrict 4 (sphereStar 3 (sphereD (mode T)))
def starRate (n:ℕ):ℝ:=D4FluxTwoFormConeHarmonics.eigenvalue (n+1)
theorem starRate_cast (n:ℕ):(starRate n:ℂ)=eigenvalue n 2:=by
  unfold starRate D4FluxTwoFormConeHarmonics.eigenvalue eigenvalue
  push_cast
  ring
theorem starTwo_nonzero {n:ℕ} {T:Source n 2} (hT:T≠0):angularStarTwo T≠0:=by
  intro E
  have P:=source_properties T
  have hd:=sphereStar_grade (p:=2) (by norm_num) P.2.1
  change D4FluxAmbientFormOscillator.degree D4FluxActualAmbientExteriorForms.actual
    (sphereStar 2 (mode T))=(5:ℂ) • sphereStar 2 (mode T) at hd
  have A: D4FluxActualAngularPolynomialDifferential.vanishes (sphereStar 2 (mode T)):=
    (restrict_zero_iff hd).mp E
  have B:=star_vanishes 5 A
  have D:=sphereStar_grade (p:=5) (by norm_num) hd
  change D4FluxAmbientFormOscillator.degree D4FluxActualAmbientExteriorForms.actual
    (sphereStar 5 (sphereStar 2 (mode T)))=(2:ℂ) • sphereStar 5 (sphereStar 2 (mode T)) at D
  have G:restrict 2 (sphereStar 5 (sphereStar 2 (mode T)))=0:=(restrict_zero_iff D).mpr B
  have K:=sphereStar_square_restrict (p:=2) (by norm_num) P.2.1 P.2.2.1
  change restrict 2 (sphereStar 5 (sphereStar 2 (mode T)))=restrict 2 (mode T) at K
  rw [K] at G
  exact angular_mode_ne hT G
theorem actual_angular_second {n:ℕ} (T:Source n 2):
    restrict 5 (sphereD (sphereStar 3 (sphereD (mode T))))= -(starRate n • angularStarTwo T):=by
  rw [angular_mass_star,←starRate_cast]
  simp only [angularStarTwo,RCLike.real_smul_eq_coe_smul (K:=ℂ)]
def actualResidual {n:ℕ} (D:Four V) (R:ℝ) (B:V 1) (T:Source n 2):
    ((V 2)⊗[ℝ](H 6))×((V 3)⊗[ℝ](H 5))×((V 4)⊗[ℝ](H 4)):=
  ((D.star₂ (D.d 1 B)) ⊗ₜ[ℝ] ((R^3) • restrict 6 (sphereD (sphereStar 2 (mode T)))),
    kinetic D B ⊗ₜ[ℝ] ((R^3) • angularStarTwo T)-
    D.star₁ B ⊗ₜ[ℝ] (R • restrict 5 (sphereD (sphereStar 3 (sphereD (mode T))))),
    D.d 3 (D.star₁ B) ⊗ₜ[ℝ] (R • angularStarThreeD T))
theorem horizontal {n:ℕ} (D:Four V) (R:ℝ) (B:V 1) (T:Source n 2):
    (actualResidual D R B T).1=0:=by
  simp [actualResidual,exact_coclosed_star]
theorem middle {n:ℕ} (D:Four V) (R:ℝ) (hR:R≠0) (B:V 1) (T:Source n 2):
    (actualResidual D R B T).2.1=(R^3) • ((proca D R (starRate n) B)⊗ₜ[ℝ]angularStarTwo T):=by
  have E:R^3*(starRate n/R^2)=R*starRate n:=by field_simp [hR];ring
  simp only [actualResidual,Prod.snd,Prod.fst,actual_angular_second,smul_neg,
    TensorProduct.tmul_neg,sub_neg_eq_add,TensorProduct.tmul_smul,smul_smul,proca,
    TensorProduct.add_tmul,smul_add,←TensorProduct.smul_tmul',E]
  module
theorem last {n:ℕ} (D:Four V) (R:ℝ) (B:V 1) (T:Source n 2) (h:Lorenz D B):
    (actualResidual D R B T).2.2=0:=by
  change D.d 3 (D.star₁ B)⊗ₜ[ℝ](R • angularStarThreeD T)=0
  rw [show D.d 3 (D.star₁ B)=0 from h]
  simp
theorem actual_11D_iff_Proca {n:ℕ} (D:Four V) (R:ℝ) (hR:R≠0) (B:V 1) {T:Source n 2} (hT:T≠0):
    actualResidual D R B T=0↔proca D R (starRate n) B=0:=by
  constructor
  · intro h
    have E:(actualResidual D R B T).2.1=0:=congrArg (fun x=>x.2.1) h
    rw [middle D R hR] at E
    exact (pure_zero _ (starTwo_nonzero hT)).mp ((smul_eq_zero.mp E).resolve_left (pow_ne_zero _ hR))
  · intro h
    apply Prod.ext
    · exact horizontal D R B T
    · apply Prod.ext
      · change (actualResidual D R B T).2.1=0
        rw [middle D R hR,h]
        simp
      · exact last D R B T (divergence D hR (positive (n+1)).ne' B h)
theorem full_physical_mass {n:ℕ} (D:Four V) (L:ℝ) (hL:0 < L) (B:V 1) {T:Source n 2} (hT:T≠0):
    actualResidual D (2*L) B T=0↔kinetic D B+(mass (n+1)/L^2) • D.star₁ B=0:=by
  rw [actual_11D_iff_Proca D (2*L) (by positivity) B hT,proca,starRate,ads_radius L hL]
end D4FluxActualC3VectorUndividedResidual
#print axioms AdS4CFT3.D4FluxActualC3VectorUndividedResidual.full_physical_mass
