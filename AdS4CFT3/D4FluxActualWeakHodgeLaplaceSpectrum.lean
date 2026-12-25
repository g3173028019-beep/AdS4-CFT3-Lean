import AdS4CFT3.D4FluxActualHaarDeRhamLaplacianGreen
import AdS4CFT3.D4FluxRelativeWeakSpectralExhaustion

/-! # Exact weak physical coexact Hodge-Laplace spectrum, every exterior grade

The natural weak eigen-equation tests the genuine angular
polynomial Hodge-Laplacian against every true finite-degree
tangential harmonic representative. Angular Green is checked
independently. The exact physical weak span is already
established for all exterior grades, with finite homogeneous
kernels. Their de Rham eigenvalues are the strictly increasing
quadratic family (ℓ+p)(ℓ+6−p), ℓ≥1. Relative weak spectral
exhaustion therefore proves any nonzero weak eigenvector lies
in exactly its genuine finite physical layer. This is not a
postulated harmonic table or a formal expansion of a smooth
field. The positive one- and two-form spectrum and degeneracies
are fully determined. -/
noncomputable section
namespace AdS4CFT3.D4FluxActualWeakHodgeLaplaceSpectrum
set_option backward.isDefEq.respectTransparency false
open D4FluxAmbientFormOscillator (radial)
open D4FluxActualAmbientExteriorForms (Form actual)
open D4FluxActualHaarFormHilbertRestriction (H restrict)
open D4FluxActualHaarWeakTangentFormSpectrum (weak)
open D4FluxActualCoexactFormLayers (Source sourceRep coexactLayer eigenvalue physical_angular_eigen
  complete_coexact distinct_coexact_layers)
open D4FluxActualSphericalFormHodgeLaplacian (sphereLap)
open D4FluxActualFormHomogeneousShellRank (closed_finite)
open scoped InnerProductSpace

def frequency (n p:ℕ):ℝ:=((n:ℝ)+1+(p:ℝ))*((n:ℝ)+7-(p:ℝ))
theorem frequency_complex (n p:ℕ):(frequency n p:ℂ)=eigenvalue n p:=by
  unfold frequency eigenvalue
  push_cast
  rfl
theorem frequency_expanded (n p:ℕ):frequency n p=(n:ℝ)^2+8*n+(1+(p:ℝ))*(7-(p:ℝ)):=by
  unfold frequency
  ring
theorem frequency_injective (p:ℕ):Function.Injective (fun n=>frequency n p):=by
  intro n m E
  change frequency n p=frequency m p at E
  rw [frequency_expanded,frequency_expanded] at E
  have K:((n:ℝ)-(m:ℝ))*((n:ℝ)+(m:ℝ)+8)=0:=by linear_combination E
  have H:(n+m:ℝ)+8≠0:=by positivity
  exact_mod_cast (sub_eq_zero.mp ((mul_eq_zero.mp K).resolve_right H))
instance source_finite (n p:ℕ):Module.Finite ℂ (Source n p):=closed_finite n (p+1)
theorem finite_range {V W:Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    [Module.Finite ℂ V] (f:V→ₗ[ℂ] W):Module.Finite ℂ (LinearMap.range f):=LinearMap.finiteDimensional_range f
instance coexact_finite (n p:ℕ):Module.Finite ℂ (coexactLayer n p):=by
  change Module.Finite ℂ (LinearMap.range (sourceRep n p))
  letI:Module.Finite ℂ (Source n p):=closed_finite n (p+1)
  exact finite_range (V:=Source n p) (W:=H p) (sourceRep n p)
def weakEigen (p:ℕ) (lam:ℝ) (v:H (p+1)):Prop:=
  ∀n:ℕ,∀T:Source n (p+1),
    inner ℂ (restrict (p+1) (sphereLap (radial actual T.1))) v=
      (lam:ℂ)*inner ℂ (sourceRep n (p+1) T) v
theorem eigen_test_iff (p:ℕ) (lam:ℝ) (v:H (p+1)):
    weakEigen p lam v↔D4FluxWeakSpectralExhaustion.weak (fun n=>coexactLayer n (p+1))
      (fun n=>frequency n (p+1)) lam v:=by
  constructor
  · intro h n w hw
    obtain ⟨T,rfl⟩:=hw
    have E:=h n T
    rw [physical_angular_eigen,←frequency_complex,inner_smul_left] at E
    rw [show (starRingEnd ℂ) (frequency n (p+1):ℂ)=(frequency n (p+1):ℂ) by simp] at E
    linear_combination -E
  · intro h n T
    have E:=h n _ (show sourceRep n (p+1) T∈coexactLayer n (p+1) from ⟨T,rfl⟩)
    rw [physical_angular_eigen,←frequency_complex,inner_smul_left]
    rw [show (starRingEnd ℂ) (frequency n (p+1):ℂ)=(frequency n (p+1):ℂ) by simp]
    linear_combination -E
theorem spectrum_test (p n:ℕ) {v:H (p+1)} (hv:v∈coexactLayer n (p+1)):
    weakEigen p (frequency n (p+1)) v:=by
  apply (eigen_test_iff _ _ _).mpr
  intro m w hw
  by_cases h:m=n
  · subst m;simp
  · rw [distinct_coexact_layers h hw hv,mul_zero]
theorem exact_physical_eigenspace (p n:ℕ) (v:H (p+1)) (hv:v∈weak p):
    weakEigen p (frequency n (p+1)) v↔v∈coexactLayer n (p+1):=by
  constructor
  · intro h
    exact D4FluxRelativeWeakSpectralExhaustion.exact_layer
      (fun n=>coexactLayer n (p+1)) (fun n=>frequency n (p+1))
        (weak p) (complete_coexact p) (frequency_injective _)
      (fun i v hv=>(eigen_test_iff _ _ _).mp (spectrum_test p i hv))
      n v hv ((eigen_test_iff _ _ _).mp h)
  · exact spectrum_test p n
theorem actual_weak_spectrum (p:ℕ) (lam:ℝ) (v:H (p+1)) (hv:v∈weak p)
    (h:weakEigen p lam v) (hn:v≠0):
    ∃n:ℕ,lam=frequency n (p+1)∧v∈coexactLayer n (p+1):=
  D4FluxRelativeWeakSpectralExhaustion.exhausted
      (fun n=>coexactLayer n (p+1)) (fun n=>frequency n (p+1))
        (weak p) (complete_coexact p) (frequency_injective _)
      (fun i v hv=>(eigen_test_iff _ _ _).mp (spectrum_test p i hv))
      lam v hv ((eigen_test_iff _ _ _).mp h) hn
end D4FluxActualWeakHodgeLaplaceSpectrum
#print axioms AdS4CFT3.D4FluxActualWeakHodgeLaplaceSpectrum.actual_weak_spectrum
