import AdS4CFT3.TwistedABJMFullAllGenusQuotientSum
import AdS4CFT3.TwistedABJMPrincipalAllGenusWeylLimit
import AdS4CFT3.TwistedABJMBoundedPhysicalAnnulus
import AdS4CFT3.TwistedABJMBoundedRankTwoChiral
import AdS4CFT3.TwistedABJMGeneralAnnulusSequential
import AdS4CFT3.TwistedABJMQuotientZeroClosed
/-! # Actual principal rank-two active branch compactness
For any sequence of original active physical orbits on the finite
box safe principal domain, choose arbitrary ordered root and Cartan
lift representatives. After restriction to one parameter neighborhood,
there is an extracted subsequence with finite nonzero matter-regular
root limits, continuous actual coefficient equations and finite
complex orbital weight at every positive genus. The limiting root
tuple may still have same-node collisions. -/
noncomputable section
open scoped Classical Matrix Topology
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Filter Finset Matrix Star
def principalRootWeight (g:ℕ)(n:Fin 4→ℤ)(k:ℕ)(τ:ℂ)(θ:Angles)(z:CoeffPoint 2):ℂ:=
  rootRepresentativeWeight g n k τ (phaseFugacity θ) (principalHalfFugacity θ) z

def principalExtendedWeight(g:ℕ)(n:Fin 4→ℤ)(k:ℕ)(τ:ℂ)(θ:Angles)(z:CoeffPoint 2):ℂ:=
  extendedAllGenusLiftedTerm g n k τ (phaseFugacity θ) (principalHalfFugacity θ)
    z (chosenLowerGaugeLift z) (chosenUpperGaugeLift z)

theorem principal_extended_weight_zero_of_det_zero(g:ℕ)(hg:2≤g)(n:Fin 4→ℤ)(k:ℕ)(τ:ℂ)
    (θ:Angles)(z:CoeffPoint 2)(D:(quotientJacobian k τ (phaseFugacity θ) (coefficientMap z)).det=0):
    principalExtendedWeight g n k τ θ z=0:=by
  have gauge:extendedGaugeFactor k τ (phaseFugacity θ) z=0:=by
    simp [extendedGaugeFactor,quotientDetFactor,D]
  unfold principalExtendedWeight extendedAllGenusLiftedTerm
  rw [gauge,_root_.zero_zpow _ (by omega),zero_mul]

set_option maxHeartbeats 300000 in
theorem compact_principal_active_rank_two_subsequence
    {k:ℕ}(hk:0<k){τ:ℂ}(nt:τ≠0){θ₀:Angles}(P:principalAngles θ₀)
    (NR:¬boundedDegreeResonance (phaseFugacity θ₀) τ k 2):
    ∃ε:ℝ,0<ε∧∀(θ:ℕ→Angles)(z:ℕ→CoeffPoint 2),
      (∀m,principalAngles (θ m))→Tendsto θ atTop (𝓝 θ₀)→
      (∀m,‖phaseFugacity (θ m)-phaseFugacity θ₀‖<ε)→
      (∀m,OriginalRegularVacuum k τ (phaseFugacity (θ m)) (z m))→
      ∃φ:ℕ→ℕ,∃w:CoeffPoint 2,StrictMono φ∧
      (∀i,lowerTuple w i≠0)∧(∀j,upperTuple w j≠0)∧
      (∀i j,regularEdge (phaseFugacity θ₀) (lowerTuple w i) (upperTuple w j))∧
      quotientRows k τ (phaseFugacity θ₀) (coefficientMap w)=0∧
      Tendsto (z∘φ) atTop (𝓝 w):=by
  let Y₀:=phaseFugacity θ₀
  obtain ⟨ε,M,ep,mp,ann⟩:=all_regular_original_spectra_finite_resonance_annulus (J:=Fin 2)
    k hk nt (phaseFugacity_nonzero θ₀) (phaseFugacity_balanced P) (by simpa using NR)
  refine ⟨ε,ep,?_⟩
  intro θ z HP Hθ near A
  have YT:Tendsto (phaseFugacity∘θ) atTop (𝓝 Y₀):=
    phase_fugacity_continuous.continuousAt.tendsto.comp Hθ
  let x(m:ℕ):Fin 2→ℂ:=lowerTuple (z m)
  let y(m:ℕ):Fin 2→ℂ:=upperTuple (z m)
  have Ann(m:ℕ):(∀i,M⁻¹≤‖x m i‖∧‖x m i‖≤M)∧(∀j,M⁻¹≤‖y m j‖∧‖y m j‖≤M):=
    ann _ _ _ (phaseFugacity_balanced (HP m)) (near m) (A m).2.2.2 (A m).2.2.1
  obtain ⟨φ,ξ,η,mono,nx,ny,NX,NY,C⟩:=compact_annulus_subsequence x y mp Ann
  let w:CoeffPoint 2:=joinTuples ξ η
  have E(m:ℕ):wholeSpectrum (x (φ m)) (y (φ m))=z (φ m):=by
    funext u;cases u<;>rfl
  have ZT:Tendsto (z∘φ) atTop (𝓝 w):=C.congr (fun m=>E m)
  have Yφ:Tendsto (fun m=>phaseFugacity (θ (φ m))) atTop (𝓝 Y₀):=YT.comp mono.tendsto_atTop
  have R:∀i j,regularEdge Y₀ (ξ i) (η j):=
    finite_box_principal_rank_two_limit_chirals_regular P nt NR _ Yφ (x∘φ) (y∘φ) ξ η NX NY nx ny
      (.of_forall (fun m=>(A (φ m)).2.2.2)) (.of_forall (fun m=>(A (φ m)).2.2.1))
  have zero:∀m,quotientRows k τ (phaseFugacity (θ (φ m))) (coefficientMap (z (φ m)))=0:=by
    intro m
    obtain ⟨L,U,G,S⟩:=A (φ m)
    exact true_vacuum_zero_quotient_rows (phaseFugacity_nonzero _) (phaseFugacity_balanced (HP (φ m))) _ L U G S
  have Q:quotientRows k τ Y₀ (coefficientMap w)=0:=
    moving_original_quotient_zero_closed k τ _ (z∘φ) Y₀ w (phaseFugacity_nonzero θ₀) Yφ ZT
      (.of_forall zero)
  exact ⟨φ,w,mono,nx,ny,R,Q,ZT⟩

#print axioms compact_principal_active_rank_two_subsequence
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
