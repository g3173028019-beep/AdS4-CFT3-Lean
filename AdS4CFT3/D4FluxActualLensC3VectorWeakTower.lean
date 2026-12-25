import AdS4CFT3.D4FluxActualCoexactLensCompletion
import AdS4CFT3.D4FluxActualCompleteC3VectorWeakTower

/-! # Complete twisted lens C₃ Proca KK tower with exact fixed-charge rank

The true actual Hopf quotient weak two-form spectrum is
obtained by geometric deck averaging of the complete round
coexact angular span. Every nonzero twisted weak eigenvector
lies in the actual radial image of the allowed charged
closed/coclosed ambient source. The source's actual round
Seven exterior complex gives the undivided local 11D
Maxwell residual and Proca mass, since the quotient is local
and the internal mode satisfies the genuine deck condition.
The rank of each physical twisted KK mass layer is the exact
sum of the already derived joint harmonic charge kernel
ranks in the permitted residue class. No charged operator
count from an independent representation table is inserted. -/
noncomputable section
namespace AdS4CFT3.D4FluxActualLensC3VectorWeakTower
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 3000
open D4FluxActualCoexactLensCompletion (quotientWeak weakLensEigen weak_lens_exhausted)
open D4FluxActualCoexactLensLayers (sourceDeck quotientLayer deckRep quotient_rank sourceWindow)
open D4FluxActualFiniteChargeSubspaceDecomposition (residues)
open D4FluxActualWeakHodgeLaplaceSpectrum (frequency)
open D4FluxActualCompleteC3VectorWeakTower (frequency_rate)
open D4FluxActualC3VectorProcaTower (y rate physical_mass standard_boundary)
open D4FluxActualAngularDeRhamQuotient (actualSeven)
open D4FluxActualHaarFormHilbertRestriction (H)
open D4FluxActualCoexactFormLayers (Source)
open D4FluxActualJointChargeRecurrence (jointRank)
open D4FluxThreeFormVectorMaxwell (Four residual kinetic)
open D4FluxTwoFormConeHarmonics (mass)

def source {n k:ℕ} {m:ℤ} (T:sourceDeck n 2 k m):Source n 2:=⟨T.1,T.2.1⟩
theorem source_agrees {n k:ℕ} {m:ℤ} (T:sourceDeck n 2 k m):(y (source T)).1=deckRep n 2 k m T:=rfl
theorem lens_weak_source (k:ℕ) (m:ℤ) (hk:0 < k) (lam:ℝ) (v:H 2)
    (hv:v∈quotientWeak 1 k m) (he:weakLensEigen 1 k m lam v) (hn:v≠0):
    ∃n:ℕ,∃T:sourceDeck n 2 k m,source T≠0∧(y (source T)).1=v∧lam=rate n:=by
  obtain ⟨n,hl,hm⟩:=weak_lens_exhausted 1 k m hk lam v hv he hn
  obtain ⟨T,rfl⟩:=hm
  refine ⟨n,T,?_ ,source_agrees T,hl.trans (frequency_rate n)⟩
  intro E
  apply hn
  have K:T=0:=Subtype.ext (congrArg (fun t:Source n 2=>t.1) E)
  rw [K,map_zero]
theorem complete_lens_channel {V:ℕ→Type*} [∀p,AddCommGroup (V p)] [∀p,Module ℝ (V p)]
    (D:Four V) (L:ℝ) (hL:0 < L) (B:V 1) (k:ℕ) (m:ℤ) (hk:0 < k)
    (lam:ℝ) (v:H 2) (hv:v∈quotientWeak 1 k m) (he:weakLensEigen 1 k m lam v) (hn:v≠0):
    ∃n:ℕ,∃T:sourceDeck n 2 k m,(y (source T)).1=v∧lam=rate n∧
      (residual D actualSeven (2*L) B (y (source T))=0↔kinetic D B+(mass (n+1)/L^2) • D.star₁ B=0)∧
      Module.finrank ℂ (quotientLayer n 2 k m)=∑q∈residues (sourceWindow n 2) k m,jointRank n 3 q∧
      ∀Δ:ℝ,2≤Δ→((Δ-1)*(Δ-2)=mass (n+1)↔Δ=3+((n:ℝ)+1)/2):=by
  obtain ⟨n,T,hT,hy,hl⟩:=lens_weak_source k m hk lam v hv he hn
  exact ⟨n,T,hy,hl,physical_mass D L hL hT B,quotient_rank n 2 k m hk,standard_boundary n⟩
end D4FluxActualLensC3VectorWeakTower
#print axioms AdS4CFT3.D4FluxActualLensC3VectorWeakTower.complete_lens_channel
