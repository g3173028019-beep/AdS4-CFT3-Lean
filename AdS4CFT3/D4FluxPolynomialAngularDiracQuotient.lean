import AdS4CFT3.D4FluxTTConstraintSphereInvariance
import AdS4CFT3.D4FluxOrdinarySmoothSpectralResolution
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.LinearAlgebra.Eigenspace.Basic

/-! # The genuine orbital Dirac on the polynomial restriction space

Polynomial representatives of the same sphere field need not
agree in ambient coordinates. Nevertheless their orbital derivatives
agree by uniqueness of the genuine uniform rotational derivative.
Hence the shifted angular operator descends to the actual evaluated
polynomial subspace. All ordinary physical eigenfamilies are genuine
eigenspaces of this quotient operator; finite spectral sums exhaust
the polynomial restriction space itself, not only its closure. -/
noncomputable section
namespace AdS4CFT3.D4FluxPolynomialAngularDiracQuotient
open D4FluxRaritaActualPolynomialOps (F actual)
open D4FluxRaritaWeylCliffordAlgebra (slash)
open D4FluxOrdinarySphereContinuousCore
open D4FluxOrdinarySphereCoreDensity (polynomial_mem)
open D4FluxOrdinarySpinorGreen (HasOrbit angular)
open D4FluxOrdinaryPolynomialOrbit (orbit poly_hasOrbit poly_negative poly_positive)
open D4FluxTTConstraintSphereInvariance (T continuous_T)
open D4FluxOrdinarySphereHilbertCore (Index eigenvalue B project total eigen_injective)
open D4FluxOrdinarySmoothSpectralResolution (family_weak weak_of_eigen)
open D4FluxWeakSpectralExhaustion (exact_eigenspace)
abbrev R:=LinearMap.range evF
def rep:F→ₗ[ℂ] R:=evF.rangeRestrict
theorem rep_surj:Function.Surjective rep:=by
  rintro ⟨v,f,rfl⟩
  exact ⟨f,rfl⟩
theorem orbit_unique {f g:F} (H:evF f=evF g):orbit f=orbit g:=by
  funext i j c s
  have hf:HasDerivAt (fun t=>D4FluxRealSphereRotationalGreen.pull i j t (evF f c s)) (orbit f i j c s) 0:=
    (poly_hasOrbit f).derivative i j c s
  have hg:HasDerivAt (fun t=>D4FluxRealSphereRotationalGreen.pull i j t (evF g c s)) (orbit g i j c s) 0:=
    (poly_hasOrbit g).derivative i j c s
  rw [H] at hf
  exact hf.unique hg
theorem T_respects {f g:F} (H:evF f=evF g):evF (T f)=evF (T g):=by
  rw [continuous_T,continuous_T,H,orbit_unique H]
theorem ker_le:LinearMap.ker rep≤LinearMap.ker (rep.comp T):=by
  intro f hf
  rw [LinearMap.mem_ker] at hf ⊢
  have H:evF f=evF 0:=by
    rw [map_zero];exact congrArg Subtype.val hf
  apply Subtype.ext
  change evF (T f)=0
  rw [T_respects H,map_zero,map_zero]
def L:R→ₗ[ℂ] R:=rep.liftOfSurjective rep_surj ⟨rep.comp T,ker_le⟩
theorem L_rep (f:F):L (rep f)=rep (T f):=LinearMap.equivOfSurjective_apply rep_surj ker_le
def weight (i:Index):ℂ:=(eigenvalue i:ℂ)+7/2
theorem weight_inj:Function.Injective weight:=by
  intro i j H
  apply eigen_injective
  exact_mod_cast add_right_cancel H
def E (i:Index):Submodule ℂ R:=LinearMap.ker (L-weight i • LinearMap.id)
theorem mem_E (i:Index) (r:R):r∈E i ↔ L r=weight i • r:=by
  change _ ↔ _
  rw [E,LinearMap.mem_ker]
  exact sub_eq_zero
theorem ordinary_neg (p:ℕ) (f:F) (h:D4FluxRaritaPolynomialGrades.mono actual (p:ℂ) f):
    rep f∈E (p,false):=by
  rw [mem_E,L_rep]
  apply Subtype.ext
  change evF (T f)=weight (p,false) • evF f
  rw [continuous_T,poly_negative p f h,←add_smul]
  congr 1
  simp [weight,eigenvalue]
theorem ordinary_pos (p:ℕ) (f:F) (h:D4FluxRaritaPolynomialGrades.mono actual (p:ℂ) f):
    rep (slash actual f)∈E (p,true):=by
  rw [mem_E,L_rep]
  apply Subtype.ext
  change evF (T (slash actual f))=weight (p,true) • evF (slash actual f)
  rw [continuous_T,←N_eval,poly_positive p f h,←add_smul]
  congr 1
  simp [weight,eigenvalue]
theorem total_algebraic:(⨆i,E i)=⊤:=by
  let W:Submodule ℂ Fun:=(⨆i,E i).map R.subtype
  have WG:core≤W:=by
    apply Submodule.span_le.mpr
    rintro _ ⟨p,f,h,rfl|rfl⟩
    · exact ⟨rep f,(le_iSup E (p,false)) (ordinary_neg p f h),rfl⟩
    · exact ⟨rep (slash actual f),(le_iSup E (p,true)) (ordinary_pos p f h),(N_eval f).symm⟩
  apply eq_top_iff.mpr
  intro r _
  obtain ⟨f,rfl⟩:=rep_surj r
  obtain ⟨z,hz,hE⟩:=WG (polynomial_mem f)
  have Z:z=rep f:=Subtype.ext hE
  rwa [←Z]
theorem project_mode (b:Bool) (i:Index) (r:R) (hr:r∈E i):
    project b r.1∈B b i:=by
  obtain ⟨f,rfl⟩:=rep_surj r
  rw [mem_E,L_rep] at hr
  have H:evF (T f)=weight i • evF f:=congrArg Subtype.val hr
  rw [continuous_T] at H
  have HE:angular (evF f) (orbit f)=(eigenvalue i:ℂ) • evF f:=by
    apply add_right_cancel (b:=(7/2:ℂ) • evF f)
    rw [H,←add_smul]
    rfl
  exact exact_eigenspace (B b) eigenvalue (total b) eigen_injective (family_weak b) i _
    (weak_of_eigen b _ _ _ (poly_hasOrbit f) HE)
end D4FluxPolynomialAngularDiracQuotient
#print axioms AdS4CFT3.D4FluxPolynomialAngularDiracQuotient.total_algebraic
#print axioms AdS4CFT3.D4FluxPolynomialAngularDiracQuotient.project_mode
