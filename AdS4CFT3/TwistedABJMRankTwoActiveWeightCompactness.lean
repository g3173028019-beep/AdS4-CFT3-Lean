import AdS4CFT3.TwistedABJMRankTwoActiveCompactness
/-! # Exact finite complex orbital limits on the rank-two compact locus
Combine the extracted physical matter-regular root limits and
the actual independent-lift all-genus continuation. The entire
original integral-flux weight converges, not only its norm. -/
noncomputable section
open scoped Classical Matrix Topology
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Filter Finset
set_option maxHeartbeats 700000 in
theorem compact_principal_active_rank_two_weight_subsequence
    (g:ℕ)(hg:1≤g)(n:Fin 4→ℤ)(Bn:∑a:Fin 4,n a=2*(1-(g:ℤ)))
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
      Tendsto (z∘φ) atTop (𝓝 w)∧
      Tendsto (fun m=>principalRootWeight g n k τ (θ (φ m)) (z (φ m))) atTop
        (𝓝 (principalExtendedWeight g n k τ θ₀ w)):=by
  obtain ⟨ε,ep,H⟩:=compact_principal_active_rank_two_subsequence hk nt P NR
  refine ⟨ε,ep,?_⟩
  intro θ z HP Hθ near A
  obtain ⟨φ,w,mono,nx,ny,R,Q,ZT⟩:=H θ z HP Hθ near A
  have S:∀ᶠm:ℕ in atTop,solutions k τ (phaseFugacity (θ (φ m))) (lowerTuple (z (φ m))) (upperTuple (z (φ m))):=
    .of_forall (fun m=>(A (φ m)).2.2.2)
  have RG:∀ᶠm:ℕ in atTop,configurationRegular (phaseFugacity (θ (φ m))) (lowerTuple (z (φ m))) (upperTuple (z (φ m))):=
    .of_forall (fun m=>(A (φ m)).2.2.1)
  have D:∀ᶠm:ℕ in atTop,Function.Injective (lowerTuple (z (φ m)))∧Function.Injective (upperTuple (z (φ m))):=
    .of_forall (fun m=>⟨(A (φ m)).1,(A (φ m)).2.1⟩)
  have L:∀ᶠm:ℕ in atTop,(∀i,chosenLowerGaugeLift (z (φ m)) i^2=lowerTuple (z (φ m)) i)∧
      (∀j,chosenUpperGaugeLift (z (φ m)) j^2=upperTuple (z (φ m)) j):=
    .of_forall (fun m=>⟨chosenLowerGaugeLift_square (z (φ m)),chosenUpperGaugeLift_square (z (φ m))⟩)
  have W:=actual_principal_all_genus_limit g n Bn k τ (θ∘φ) (z∘φ)
    (fun m=>chosenLowerGaugeLift (z (φ m))) (fun m=>chosenUpperGaugeLift (z (φ m)))
    θ₀ w (chosenLowerGaugeLift w) (chosenUpperGaugeLift w) P (Hθ.comp mono.tendsto_atTop) ZT
    (chosenLowerGaugeLift_square w) (chosenUpperGaugeLift_square w)
    nx ny R (Or.inr hg) (.of_forall (fun m=>HP (φ m))) S RG D L
  exact ⟨φ,w,mono,nx,ny,R,Q,ZT,W⟩

#print axioms compact_principal_active_rank_two_weight_subsequence
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
