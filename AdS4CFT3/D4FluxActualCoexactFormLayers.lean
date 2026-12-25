import AdS4CFT3.D4FluxActualSphericalFormHodgeLaplacian
import AdS4CFT3.D4FluxActualClosedFormAllGradeDimension
import AdS4CFT3.D4FluxActualJointChargeRecurrence

/-! # Actual coexact p-form finite physical layer and multiplicity

All positive polynomial-degree tangential harmonic p-form layers
are exactly the radial images of the true closed/coclosed
joint polynomial (p+1)-form kernels one coefficient degree lower.
The exterior derivative and scaled radial contraction are inverse;
the actual round Haar restriction is injective. There is no
degree-zero physical tangent layer for positive exterior degree.
Thus all physical coexact one- and two-form ranks and their true
spherical eigenvalues follow from the already verified actual
joint-kernel recurrence, not from a Weyl character assumption. -/
noncomputable section
namespace AdS4CFT3.D4FluxActualCoexactFormLayers
open D4FluxAmbientFormOscillator (degree euler exterior radial cartan)
open D4FluxAmbientFormGradeShift (euler_exterior)
open D4FluxActualAmbientExteriorForms (Form actual)
open D4FluxAmbientTangentialHarmonicFormLift (tangentHarmonic closedCoclosed tangent_mem closed_mem
  lift radial_mem exterior_radial exterior_mem radial_exterior)
open D4FluxActualFormLaplacianSurjectivity (negative_euler_zero)
open D4FluxActualHaarFormHilbertRestriction (H restrict restrict_injective_hom)
open D4FluxActualHaarWeakTangentFormSpectrum (weak physicalLayer complete_weak exact_layer)
open D4FluxActualHaarHarmonicOrthogonality (layer different_degree)
open D4FluxActualSphericalFormHodgeLaplacian (sphereLap sphereLap_eigen)
open D4FluxActualClosedFormRankRecurrence (jointRank)
open D4FluxActualClosedFormAllGradeDimension (candidate dimension_all)
open D4FluxActualFormHomogeneousShellRank (closed_finite)
open scoped InnerProductSpace
abbrev Source (n p:ℕ):Submodule ℂ Form:=closedCoclosed actual (n:ℂ) ((p+1:ℕ):ℂ)
def weight (n p:ℕ):ℂ:=(n:ℂ)+1+(p:ℂ)
theorem weight_ne (n p:ℕ):weight n p≠0:=by
  unfold weight
  exact_mod_cast (show n+1+p≠0 by omega)
theorem radial_source {n p:ℕ} {T:Form} (h:T∈Source n p):
    radial actual T∈tangentHarmonic actual ((n+1:ℕ):ℂ) (p:ℂ):=by
  have H:T∈closedCoclosed actual ((n:ℂ)+1-1) ((p:ℂ)+1):=by
    change T∈closedCoclosed actual (n:ℂ) ((p+1:ℕ):ℂ) at h
    push_cast at h
    simpa using h
  push_cast
  exact radial_mem actual H
theorem exterior_source {n p:ℕ} {T:Form} (h:T∈tangentHarmonic actual ((n+1:ℕ):ℂ) (p:ℂ)):
    exterior actual T∈Source n p:=by
  have E:=exterior_mem actual h
  change exterior actual T∈closedCoclosed actual (n:ℂ) ((p+1:ℕ):ℂ)
  push_cast at E ⊢
  simpa using E
theorem source_inverse {n p:ℕ} {T:Form} (h:T∈Source n p):
    exterior actual (radial actual T)=weight n p • T:=by
  have H:T∈closedCoclosed actual ((n:ℂ)+1-1) ((p:ℂ)+1):=by
    change T∈closedCoclosed actual (n:ℂ) ((p+1:ℕ):ℂ) at h
    push_cast at h
    simpa using h
  exact exterior_radial actual H

def sourceRep (n p:ℕ):Source n p→ₗ[ℂ] H p:=(restrict p).comp ((radial actual).comp (Source n p).subtype)
def coexactLayer (n p:ℕ):Submodule ℂ (H p):=LinearMap.range (sourceRep n p)
theorem sourceRep_apply (n p:ℕ) (T:Source n p):sourceRep n p T=restrict p (radial actual T.1):=rfl
theorem sourceRep_injective (n p:ℕ):Function.Injective (sourceRep n p):=by
  intro T U E
  have ht:=((tangent_mem actual _ _ _).mp (radial_source T.2)).1.1
  have hu:=((tangent_mem actual _ _ _).mp (radial_source U.2)).1.1
  have R:=restrict_injective_hom (n+1) p ht.1 hu.1 ht.2 hu.2 E
  have K:=congrArg (exterior actual) R
  rw [source_inverse T.2,source_inverse U.2] at K
  apply Subtype.ext
  have Q:weight n p • (T.1-U.1)=0:=by rw [smul_sub,K,sub_self]
  exact sub_eq_zero.mp ((smul_eq_zero.mp Q).resolve_left (weight_ne n p))
theorem finite_layer_exact (n p:ℕ):coexactLayer n (p+1)=physicalLayer p (n+1):=by
  apply le_antisymm
  · rintro _ ⟨T,rfl⟩
    exact ⟨radial actual T.1,radial_source T.2,rfl⟩
  · rintro _ ⟨Y,hY,rfl⟩
    have E:exterior actual Y∈Source n (p+1):=exterior_source hY
    refine ⟨⟨(weight n (p+1))⁻¹ • exterior actual Y,(Source n (p+1)).smul_mem _ E⟩,?_⟩
    change restrict (p+1) (radial actual ((weight n (p+1))⁻¹ • exterior actual Y))=_
    have K:=radial_exterior actual hY
    have Q:radial actual (exterior actual Y)=weight n (p+1) • Y:=by
      simpa [weight,Nat.cast_add] using K
    rw [map_smul,Q,smul_smul,inv_mul_cancel₀ (weight_ne n (p+1)),one_smul]
theorem physical_zero (p:ℕ):physicalLayer p 0=⊥:=by
  apply le_antisymm
  · rintro _ ⟨T,hT,rfl⟩
    have E:=(tangent_mem actual _ _ _).mp hT
    have D:exterior actual T=0:=by
      apply negative_euler_zero (z:=(-1:ℂ)) _ (by norm_num)
      rw [euler_exterior,E.1.1.1,map_smul]
      norm_num
      module
    have C:=cartan actual T
    rw [D,E.2,map_zero,map_zero,zero_add,E.1.1.1,E.1.1.2] at C
    norm_num at C
    have Z:T=0:=(smul_eq_zero.mp C.symm).resolve_left (by exact_mod_cast (show p+1≠0 by omega))
    rw [Z,map_zero]
    exact Submodule.zero_mem _
  · exact bot_le
theorem complete_coexact (p:ℕ):(⨆n:ℕ,coexactLayer n (p+1)).topologicalClosure=weak p:=by
  have E:(⨆n:ℕ,coexactLayer n (p+1))=(⨆n:ℕ,physicalLayer p n):=by
    apply le_antisymm
    · apply iSup_le;intro n
      rw [finite_layer_exact]
      exact le_iSup (physicalLayer p) (n+1)
    · apply iSup_le;intro n
      cases n with
      | zero=>rw [physical_zero];exact bot_le
      | succ n=>rw [←finite_layer_exact];exact le_iSup (fun n=>coexactLayer n (p+1)) n
  rw [E,complete_weak]
theorem coexact_rank (n p:ℕ):Module.finrank ℂ (coexactLayer n p)=jointRank n (p+1):=
  LinearMap.finrank_range_of_inj (sourceRep_injective n p)
theorem actual_round_rank_formula (n p:ℕ) (hp:p≤7):
    (Module.finrank ℂ (coexactLayer n p):ℚ)=candidate n (p+1):=by
  rw [coexact_rank,dimension_all n (p+1) (by omega)]
theorem distinct_coexact_layers {n m p:ℕ} (hne:n≠m) {v w:H (p+1)}
    (hv:v∈coexactLayer n (p+1)) (hw:w∈coexactLayer m (p+1)):inner ℂ v w=0:=by
  rw [finite_layer_exact,←exact_layer] at hv hw
  exact different_degree (by omega) hv.1 hw.1
def eigenvalue (n p:ℕ):ℂ:=((n:ℂ)+1+(p:ℂ))*((n:ℂ)+7-(p:ℂ))
theorem actual_source_laplace (n p:ℕ) (T:Source n p):
    sphereLap (radial actual T.1)=eigenvalue n p • radial actual T.1:=by
  have E:=sphereLap_eigen (radial_source T.2)
  simpa [eigenvalue,Nat.cast_add,show (n:ℂ)+1+6=(n:ℂ)+7 by ring] using E
theorem physical_angular_eigen (n p:ℕ) (T:Source n p):
    restrict p (sphereLap (radial actual T.1))=eigenvalue n p • sourceRep n p T:=by
  rw [actual_source_laplace,map_smul]
  rfl
end D4FluxActualCoexactFormLayers
#print axioms AdS4CFT3.D4FluxActualCoexactFormLayers.complete_coexact
#print axioms AdS4CFT3.D4FluxActualCoexactFormLayers.actual_round_rank_formula
#print axioms AdS4CFT3.D4FluxActualCoexactFormLayers.actual_source_laplace
