import AdS4CFT3.D4FluxActualAngularDeRhamQuotient
import AdS4CFT3.D4FluxActualC3VectorStarEigen
import AdS4CFT3.D4FluxTwoFormConeHarmonics

/-! # Genuine coexact angular polynomial C₃ vector tower satisfies the full Proca residual

Take the actual Haar restriction of a radial closed/coclosed
homogeneous three-form source. Its polynomial angular de Rham
complex and spherical Hodge star have been constructed on
the evaluated quotient itself. By the two actual spherical
star identities every such nonzero source gives a genuine
coclosed eigenvector of the Seven angular operator. The
undivided eleven-dimensional Maxwell tensor is therefore
equivalent to the standard massive four-dimensional Proca
residual; the AdS radius ratio and standard boundary
dimension are independent consequences. The external
four-dimensional de Rham complex is explicit as input, and
no nonlinear completion or CFT operator OPE is asserted. -/
noncomputable section
namespace AdS4CFT3.D4FluxActualC3VectorProcaTower
open D4FluxAmbientFormOscillator (radial)
open D4FluxActualAmbientExteriorForms (Form actual)
open D4FluxActualCoexactFormLayers (Source eigenvalue sourceRep)
open D4FluxActualC3VectorStarEigen (mode source_properties exact_coclosed_star angular_mass_star angular_mode_ne)
open D4FluxActualHaarFormHilbertRestriction (restrict)
open D4FluxActualAngularDeRhamQuotient
open D4FluxThreeFormVectorMaxwell (Four residual proca angular Coclosed star_eigen original_iff_Proca)
open D4FluxTwoFormConeHarmonics (mass ads_radius unitary positive)
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 3000
def tangential {n:ℕ} (T:Source n 2):Tangent 2:=
  ⟨mode T,(tangent_mem _ _).mpr ⟨(source_properties T).2.1,(source_properties T).2.2.1⟩⟩
theorem tangential_val {n:ℕ} (T:Source n 2):(tangential T).1=mode T:=rfl
def y {n:ℕ} (T:Source n 2):I 2:=rep 2 (tangential T)
theorem y_ne {n:ℕ} {T:Source n 2} (h:T≠0):y T≠0:=by
  intro E
  have K:=congrArg (fun v:I 2=>v.1) E
  rw [y,rep_val,tangential_val,Submodule.coe_zero] at K
  exact angular_mode_ne h K
theorem actual_coclosed {n:ℕ} (T:Source n 2):Coclosed actualSeven (y T):=by
  unfold Coclosed y
  rw [star₂_rep,d_rep]
  apply Subtype.ext
  rw [rep_val,ambientD_val,ambientStar_val,tangential_val,Submodule.coe_zero]
  rw [exact_coclosed_star,map_zero]
def rate (n:ℕ):ℝ:=D4FluxTwoFormConeHarmonics.eigenvalue (n+1)
theorem rate_cast (n:ℕ):(rate n:ℂ)=eigenvalue n 2:=by
  unfold rate D4FluxTwoFormConeHarmonics.eigenvalue eigenvalue
  push_cast
  ring
theorem actual_angular_eigen {n:ℕ} (T:Source n 2):angular actualSeven (y T)=rate n • y T:=by
  apply (star_eigen _ _ _).mpr
  unfold y
  rw [d_rep,star₃_rep,d_rep,star₂_rep]
  apply Subtype.ext
  rw [Submodule.coe_smul_of_tower,rep_val,rep_val,ambientD_val,ambientStar_val,ambientD_val,ambientStar_val,
    tangential_val,angular_mass_star,←rate_cast]
  rw [RCLike.real_smul_eq_coe_smul (K:=ℂ),RCLike.ofReal_neg,neg_smul]
  rfl
theorem actual_11D_iff {V:ℕ→Type*} [∀p,AddCommGroup (V p)] [∀p,Module ℝ (V p)]
    (D:Four V) (L:ℝ) (hL:0 < L) {n:ℕ} {T:Source n 2} (hT:T≠0) (B:V 1):
    residual D actualSeven (2*L) B (y T)=0↔proca D (2*L) (rate n) B=0:=
  original_iff_Proca D actualSeven (2*L) (rate n) (by positivity) (positive (n+1)).ne'
    B (y T) (y_ne hT) (actual_coclosed T) (actual_angular_eigen T)
theorem physical_mass {V:ℕ→Type*} [∀p,AddCommGroup (V p)] [∀p,Module ℝ (V p)]
    (D:Four V) (L:ℝ) (hL:0 < L) {n:ℕ} {T:Source n 2} (hT:T≠0) (B:V 1):
    residual D actualSeven (2*L) B (y T)=0↔
      D4FluxThreeFormVectorMaxwell.kinetic D B+(mass (n+1)/L^2) • D.star₁ B=0:=by
  rw [actual_11D_iff D L hL hT B,proca,rate,ads_radius L hL]
theorem standard_boundary (n:ℕ) (Δ:ℝ) (hΔ:2≤Δ):
    (Δ-1)*(Δ-2)=mass (n+1)↔Δ=3+((n:ℝ)+1)/2:=by
  simpa [Nat.cast_add] using unitary (n+1) Δ hΔ
end D4FluxActualC3VectorProcaTower
#print axioms AdS4CFT3.D4FluxActualC3VectorProcaTower.physical_mass
