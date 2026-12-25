import AdS4CFT3.TwistedABJMPrincipalGeneralActiveCompactness
/-! # Genuine finite complex orbital limits at arbitrary rank
Given actual finite chiral exclusion and the physical uniform
annulus condition, the all-genus integral-flux microscopic
weight has a finite complex limit even through pure Weyl
collisions. The whole signed complex orbital weight, including
the true quotient determinant and all matter flux factors,
is retained; no absolute-value substitution or large-N
approximation is involved. -/
noncomputable section
open scoped Classical Matrix Topology
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Filter Finset Matrix

def principalGeneralRootWeight {N:ℕ}(g:ℕ)(n:Fin 4→ℤ)(k:ℕ)(τ:ℂ)(θ:Angles)(z:CoeffPoint N):ℂ:=
  rootRepresentativeWeight g n k τ (phaseFugacity θ) (principalHalfFugacity θ) z

def principalGeneralExtendedWeight {N:ℕ}(g:ℕ)(n:Fin 4→ℤ)(k:ℕ)(τ:ℂ)(θ:Angles)(z:CoeffPoint N):ℂ:=
  extendedAllGenusLiftedTerm g n k τ (phaseFugacity θ) (principalHalfFugacity θ)
    z (chosenLowerGaugeLift z) (chosenUpperGaugeLift z)
set_option maxHeartbeats 700000 in
theorem compact_principal_active_general_weight_subsequence
    (g:ℕ)(hg:1≤g)(n:Fin 4→ℤ)(Bn:∑a:Fin 4,n a=2*(1-(g:ℤ)))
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
      Tendsto (z∘φ) atTop (𝓝 w)∧
      Tendsto (fun m=>principalGeneralRootWeight g n k τ (θ (φ m)) (z (φ m))) atTop
        (𝓝 (principalGeneralExtendedWeight g n k τ θ₀ w)):=by
  obtain ⟨ε,ep,H⟩:=compact_principal_active_general_subsequence hN hk nt P NR Ch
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

#print axioms compact_principal_active_general_weight_subsequence
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
