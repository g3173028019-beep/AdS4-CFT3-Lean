import AdS4CFT3.TwistedABJMFullAllGenusQuotientSum
import AdS4CFT3.TwistedABJMPrincipalAllGenusWeylLimit
import AdS4CFT3.TwistedABJMBoundedPhysicalAnnulus
import AdS4CFT3.TwistedABJMGeneralAnnulusSequential
import AdS4CFT3.TwistedABJMQuotientZeroClosed
/-! # General-rank compactness interface for the true active orbital spectrum
Separate the actual uniform radial annulus (finite-box
nonresonance) from finite matter-singularity exclusion. At
any positive rank, if a genuine finite nonzero sequence
limit of true regular Weyl-distinct principal Bethe solutions
cannot meet a chiral divisor, every sequence of active orbits
has a subsequence with matter-regular finite nonzero roots and
the full symmetric quotient equation. Pure Weyl collisions
are not excluded by this result. This is the common
compactness mechanism needed to extend the previously checked
rank-two all-genus signed-sum continuity argument to higher
rank once its genuine chiral boundary is classified. -/
noncomputable section
open scoped Classical Matrix Topology
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Filter Finset Matrix Star

def PrincipalFiniteChiralExcluded(N k:ℕ)(τ:ℂ)(θ₀:Angles):Prop:=
  ∀(θ:ℕ→Angles)(x y:ℕ→Fin N→ℂ)(ξ η:Fin N→ℂ),
    (∀i,ξ i≠0)→(∀j,η j≠0)→
    (∀m,principalAngles (θ m))→Tendsto θ atTop (𝓝 θ₀)→
    (∀i,Tendsto (fun m=>x m i) atTop (𝓝 (ξ i)))→
    (∀j,Tendsto (fun m=>y m j) atTop (𝓝 (η j)))→
    (∀m,Function.Injective (x m)∧Function.Injective (y m))→
    (∀m,configurationRegular (phaseFugacity (θ m)) (x m) (y m))→
    (∀m,solutions k τ (phaseFugacity (θ m)) (x m) (y m))→
    (∀i j,regularEdge (phaseFugacity θ₀) (ξ i) (η j))

set_option maxHeartbeats 400000 in
theorem compact_principal_active_general_subsequence
    {N k:ℕ}(hN:0<N)(hk:0<k){τ:ℂ}(nt:τ≠0){θ₀:Angles}(P:principalAngles θ₀)
    (NR:¬boundedDegreeResonance (phaseFugacity θ₀) τ k N)
    (Ch:PrincipalFiniteChiralExcluded N k τ θ₀):
    ∃ε:ℝ,0<ε∧∀(θ:ℕ→Angles)(z:ℕ→CoeffPoint N),
      (∀m,principalAngles (θ m))→Tendsto θ atTop (𝓝 θ₀)→
      (∀m,‖phaseFugacity (θ m)-phaseFugacity θ₀‖<ε)→
      (∀m,OriginalRegularVacuum k τ (phaseFugacity (θ m)) (z m))→
      ∃φ:ℕ→ℕ,∃w:CoeffPoint N,StrictMono φ∧
      (∀i,lowerTuple w i≠0)∧(∀j,upperTuple w j≠0)∧
      (∀i j,regularEdge (phaseFugacity θ₀) (lowerTuple w i) (upperTuple w j))∧
      quotientRows k τ (phaseFugacity θ₀) (coefficientMap w)=0∧
      Tendsto (z∘φ) atTop (𝓝 w):=by
  letI:Nonempty (Fin N):=⟨⟨0,hN⟩⟩
  let Y₀:=phaseFugacity θ₀
  obtain ⟨ε,M,ep,mp,ann⟩:=all_regular_original_spectra_finite_resonance_annulus (J:=Fin N)
    k hk nt (phaseFugacity_nonzero θ₀) (phaseFugacity_balanced P) (by simpa using NR)
  refine ⟨ε,ep,?_⟩
  intro θ z HP Hθ near A
  have YT:Tendsto (phaseFugacity∘θ) atTop (𝓝 Y₀):=
    phase_fugacity_continuous.continuousAt.tendsto.comp Hθ
  let x(m:ℕ):Fin N→ℂ:=lowerTuple (z m)
  let y(m:ℕ):Fin N→ℂ:=upperTuple (z m)
  have Ann(m:ℕ):(∀i,M⁻¹≤‖x m i‖∧‖x m i‖≤M)∧(∀j,M⁻¹≤‖y m j‖∧‖y m j‖≤M):=
    ann _ _ _ (phaseFugacity_balanced (HP m)) (near m) (A m).2.2.2 (A m).2.2.1
  obtain ⟨φ,ξ,η,mono,nx,ny,NX,NY,C⟩:=compact_annulus_subsequence x y mp Ann
  let w:CoeffPoint N:=joinTuples ξ η
  have E(m:ℕ):wholeSpectrum (x (φ m)) (y (φ m))=z (φ m):=by
    funext u;cases u<;>rfl
  have ZT:Tendsto (z∘φ) atTop (𝓝 w):=C.congr (fun m=>E m)
  have Yφ:Tendsto (fun m=>phaseFugacity (θ (φ m))) atTop (𝓝 Y₀):=YT.comp mono.tendsto_atTop
  have R:∀i j,regularEdge Y₀ (ξ i) (η j):=
    Ch (θ∘φ) (x∘φ) (y∘φ) ξ η nx ny (fun m=>HP (φ m)) (Hθ.comp mono.tendsto_atTop) NX NY
      (fun m=>⟨(A (φ m)).1,(A (φ m)).2.1⟩)
      (fun m=>(A (φ m)).2.2.1) (fun m=>(A (φ m)).2.2.2)
  have zero:∀m,quotientRows k τ (phaseFugacity (θ (φ m))) (coefficientMap (z (φ m)))=0:=by
    intro m
    obtain ⟨L,U,G,S⟩:=A (φ m)
    exact true_vacuum_zero_quotient_rows (phaseFugacity_nonzero _) (phaseFugacity_balanced (HP (φ m))) _ L U G S
  have Q:quotientRows k τ Y₀ (coefficientMap w)=0:=
    moving_original_quotient_zero_closed k τ _ (z∘φ) Y₀ w (phaseFugacity_nonzero θ₀) Yφ ZT
      (.of_forall zero)
  exact ⟨φ,w,mono,nx,ny,R,Q,ZT⟩

#print axioms compact_principal_active_general_subsequence
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
