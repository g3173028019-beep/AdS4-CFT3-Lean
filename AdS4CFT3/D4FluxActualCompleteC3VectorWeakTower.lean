import AdS4CFT3.D4FluxActualWeakHodgeLaplaceSpectrum
import AdS4CFT3.D4FluxActualC3VectorProcaTower
import AdS4CFT3.D4FluxActualRoundCoexactVectorRanks

/-! # Full local C₃ Proca tower from every actual weak angular eigenvector

A nonzero weak tangential/coclosed two-form eigenvector in
actual Haar L² is in precisely a genuine finite source layer.
Choose that actual closed/coclosed ambient source (not an
external harmonic table) and identify its quotient angular
mode with the given vector. The actual Seven complex
therefore gives the undivided C₃ Maxwell residual↔Proca
equivalence for every such weak eigenmode. Its exact mass,
ordinary multiplicity, and standard CFT dimension are
simultaneously determined. This completes the local linear
uncoupled spin-one C₃ channel on the round compactification. -/
noncomputable section
namespace AdS4CFT3.D4FluxActualCompleteC3VectorWeakTower
set_option backward.isDefEq.respectTransparency false
open D4FluxActualHaarFormHilbertRestriction (H)
open D4FluxActualHaarWeakTangentFormSpectrum (weak)
open D4FluxActualWeakHodgeLaplaceSpectrum (weakEigen frequency actual_weak_spectrum)
open D4FluxActualC3VectorProcaTower (y rate physical_mass standard_boundary)
open D4FluxActualCoexactFormLayers (Source coexactLayer sourceRep)
open D4FluxActualRoundCoexactVectorRanks (twoform_multiplicity)
open D4FluxThreeFormVectorMaxwell (Four residual kinetic)
open D4FluxActualAngularDeRhamQuotient (actualSeven)
open D4FluxTwoFormConeHarmonics (mass)

theorem frequency_rate (n:ℕ):frequency n 2=rate n:=by
  unfold frequency rate D4FluxTwoFormConeHarmonics.eigenvalue
  push_cast
  ring
theorem weak_mode_source (lam:ℝ) (v:H 2) (h:v∈weak 1) (e:weakEigen 1 lam v) (hv:v≠0):
    ∃n:ℕ,∃T:Source n 2,T≠0∧(y T).1=v∧lam=rate n:=by
  obtain ⟨n,hlam,hn⟩:=actual_weak_spectrum 1 lam v h e hv
  obtain ⟨T,rfl⟩:=hn
  refine ⟨n,T,?_ ,rfl,hlam.trans (frequency_rate n)⟩
  intro Z
  apply hv
  rw [Z,map_zero]
theorem complete_physical_channel {V:ℕ→Type*} [∀p,AddCommGroup (V p)] [∀p,Module ℝ (V p)]
    (D:Four V) (L:ℝ) (hL:0 < L) (B:V 1) (lam:ℝ) (v:H 2)
    (h:v∈weak 1) (e:weakEigen 1 lam v) (hv:v≠0):
    ∃n:ℕ,∃T:Source n 2,(y T).1=v∧lam=rate n∧
      (residual D actualSeven (2*L) B (y T)=0↔kinetic D B+(mass (n+1)/L^2) • D.star₁ B=0)∧
      (Module.finrank ℂ (coexactLayer n 2):ℚ)=
        ((n:ℚ)+4)^2*(n+1)*(n+2)*(n+6)*(n+7)/24∧
      ∀Δ:ℝ,2≤Δ→((Δ-1)*(Δ-2)=mass (n+1)↔Δ=3+((n:ℝ)+1)/2):=by
  obtain ⟨n,T,hT,hy,hlam⟩:=weak_mode_source lam v h e hv
  exact ⟨n,T,hy,hlam,physical_mass D L hL hT B,twoform_multiplicity n,standard_boundary n⟩
end D4FluxActualCompleteC3VectorWeakTower
#print axioms AdS4CFT3.D4FluxActualCompleteC3VectorWeakTower.complete_physical_channel
