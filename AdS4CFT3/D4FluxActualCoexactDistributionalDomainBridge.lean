import AdS4CFT3.D4FluxActualWeakHodgeLaplaceSpectrum

/-! # Exact weak-domain comparison with smooth de Rham tests

The genuine polynomial weak spectral span has already been
proved equal to the closed span of the actual smooth
polynomial harmonic modes. Any smooth test domain containing
the genuine polynomial normal/derivative tests and annihilated
by the actual smooth harmonic modes therefore has exactly the
same Hilbert weak kernel. The only smooth geometric interface
needed is the usual integration-by-parts theorem for each
smooth test and actual smooth mode; no density of smooth
derivatives, elliptic regularity, or spectral theorem for an
unconstructed smooth Laplacian is inserted as a premise.
This is an explicit transfer theorem, not an assertion that
the library has already constructed the complete smooth
manifold differential complex. -/
noncomputable section
namespace AdS4CFT3.D4FluxActualCoexactDistributionalDomainBridge
open D4FluxActualCoexactFormLayers (Source sourceRep coexactLayer complete_coexact)
open D4FluxActualHaarWeakTangentFormSpectrum (weak tests)
open D4FluxActualHaarFormHilbertRestriction (H)
open scoped InnerProductSpace

theorem exact_domain (p:ℕ) (smoothTests:Submodule ℂ (H (p+1)))
    (polynomialTestsIncluded:tests p ≤ smoothTests)
    (smoothGreen:∀n:ℕ,∀T:Source n (p+1),∀v∈smoothTests,inner ℂ v (sourceRep n (p+1) T)=0):
    smoothTestsᗮ=weak p:=by
  apply le_antisymm
  · exact Submodule.orthogonal_le polynomialTestsIncluded
  · rw [←complete_coexact]
    apply Submodule.topologicalClosure_minimal _ _ smoothTests.isClosed_orthogonal
    apply iSup_le
    intro n v hv
    obtain ⟨T,rfl⟩:=hv
    exact (smoothTests.mem_orthogonal _).mpr (smoothGreen n T)
theorem exact_domain_eigenspace (p n:ℕ) (smoothTests:Submodule ℂ (H (p+1)))
    (polynomialTestsIncluded:tests p ≤ smoothTests)
    (smoothGreen:∀n:ℕ,∀T:Source n (p+1),∀v∈smoothTests,inner ℂ v (sourceRep n (p+1) T)=0)
    (v:H (p+1)) (hv:v∈smoothTestsᗮ):
    D4FluxActualWeakHodgeLaplaceSpectrum.weakEigen p
      (D4FluxActualWeakHodgeLaplaceSpectrum.frequency n (p+1)) v↔v∈coexactLayer n (p+1):=by
  rw [exact_domain p smoothTests polynomialTestsIncluded smoothGreen] at hv
  exact D4FluxActualWeakHodgeLaplaceSpectrum.exact_physical_eigenspace p n v hv
end D4FluxActualCoexactDistributionalDomainBridge
#print axioms AdS4CFT3.D4FluxActualCoexactDistributionalDomainBridge.exact_domain
