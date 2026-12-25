import AdS4CFT3.TwistedABJMPrincipalGeneralWeightCompactness
/-! # Arbitrary-rank nonzero genuine orbital weights cannot disappear
At genus at least two the true extended weight is zero when
the actual quotient determinant vanishes. In any positive rank,
under explicit finite chiral exclusion and bounded physical
annulus, a nonzero-weight subsequence can only approach a
matter-regular quotient solution with nonzero determinant.
If all such solutions are Weyl-distinct, the limit is an
actual active regular original Bethe vacuum and the entire
complex weight persists. This isolates the remaining
pure-Weyl condition from the finite chiral compactness
obstruction at every rank. -/
noncomputable section
open scoped Classical Matrix Topology
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Filter Finset Matrix

theorem principal_general_extended_weight_zero_of_det_zero {N:ℕ}(g:ℕ)(hg:2≤g)(n:Fin 4→ℤ)(k:ℕ)(τ:ℂ)
    (θ:Angles)(z:CoeffPoint N)(D:(quotientJacobian k τ (phaseFugacity θ) (coefficientMap z)).det=0):
    principalGeneralExtendedWeight g n k τ θ z=0:=by
  have gauge:extendedGaugeFactor k τ (phaseFugacity θ) z=0:=by
    simp [extendedGaugeFactor,quotientDetFactor,D]
  unfold principalGeneralExtendedWeight extendedAllGenusLiftedTerm
  rw [gauge,_root_.zero_zpow _ (by omega),zero_mul]

def pureWeylBoundaryExcludedAtRank(N k:ℕ)(τ:ℂ)(Y:Flavors):Prop:=
  ∀z:CoeffPoint N,configurationRegular Y (lowerTuple z) (upperTuple z)→
    quotientRows k τ Y (coefficientMap z)=0→
    (quotientJacobian k τ Y (coefficientMap z)).det≠0→
    Function.Injective (lowerTuple z)∧Function.Injective (upperTuple z)

theorem principal_general_nonzero_limit_is_actual_active {N:ℕ}(g:ℕ)(hg:2≤g)(n:Fin 4→ℤ)
    {k:ℕ}{τ:ℂ}{θ:Angles}(P:principalAngles θ)
    (No:pureWeylBoundaryExcludedAtRank N k τ (phaseFugacity θ))
    (z:CoeffPoint N)(nx:∀i,lowerTuple z i≠0)(ny:∀j,upperTuple z j≠0)
    (R:∀i j,regularEdge (phaseFugacity θ) (lowerTuple z i) (upperTuple z j))
    (Q:quotientRows k τ (phaseFugacity θ) (coefficientMap z)=0)
    (W:principalGeneralExtendedWeight g n k τ θ z≠0):
    ActiveOriginalVacuum k τ (phaseFugacity θ) z∧
      principalGeneralExtendedWeight g n k τ θ z=principalGeneralRootWeight g n k τ θ z:=by
  have D:(quotientJacobian k τ (phaseFugacity θ) (coefficientMap z)).det≠0:=
    fun E=>W (principal_general_extended_weight_zero_of_det_zero g hg n k τ θ z E)
  have C:configurationRegular (phaseFugacity θ) (lowerTuple z) (upperTuple z):=
    ⟨nx,ny,fun i j=>homogeneous_edge_implies_ratio_regular (nx i) (R i j)⟩
  obtain ⟨X,Z⟩:=No z C Q D
  have S:=zero_quotient_recovers_original (phaseFugacity_nonzero θ) (phaseFugacity_balanced P) z C Q
  have V:OriginalRegularVacuum k τ (phaseFugacity θ) z:=⟨X,Z,C,S⟩
  refine ⟨⟨V,(actual_handle_nonzero_iff_quotient_det (phaseFugacity_nonzero θ) (phaseFugacity_balanced P) V).mpr D⟩,?_⟩
  unfold principalGeneralExtendedWeight principalGeneralRootWeight rootRepresentativeWeight extendedAllGenusLiftedTerm actualAllGenusLiftedTerm
  rw [original_gauge_factor_quotient (phaseFugacity_nonzero θ) (phaseFugacity_balanced P) X Z C S]

theorem general_nonzero_weight_subsequence_persists
    (g:ℕ)(hg:2≤g)(n:Fin 4→ℤ)(Bn:∑a:Fin 4,n a=2*(1-(g:ℤ)))
    {N k:ℕ}(hN:0<N)(hk:0<k){τ:ℂ}(nt:τ≠0){θ₀:Angles}(P:principalAngles θ₀)
    (NR:¬boundedDegreeResonance (phaseFugacity θ₀) τ k N)
    (Ch:PrincipalFiniteChiralExcluded N k τ θ₀)
    (No:pureWeylBoundaryExcludedAtRank N k τ (phaseFugacity θ₀)):
    ∃ε:ℝ,0<ε∧∀(θ:ℕ→Angles)(z:ℕ→CoeffPoint N),
      (∀m,principalAngles (θ m))→Tendsto θ atTop (𝓝 θ₀)→
      (∀m,‖phaseFugacity (θ m)-phaseFugacity θ₀‖<ε)→
      (∀m,OriginalRegularVacuum k τ (phaseFugacity (θ m)) (z m))→
      ∀δ:ℝ,0<δ→(∀m,δ≤‖principalGeneralRootWeight g n k τ (θ m) (z m)‖)→
      ∃φ:ℕ→ℕ,∃w:CoeffPoint N,StrictMono φ∧
        ActiveOriginalVacuum k τ (phaseFugacity θ₀) w∧
        Tendsto (z∘φ) atTop (𝓝 w)∧
        Tendsto (fun m=>principalGeneralRootWeight g n k τ (θ (φ m)) (z (φ m))) atTop
          (𝓝 (principalGeneralRootWeight g n k τ θ₀ w)):=by
  obtain ⟨ε,ep,H⟩:=compact_principal_active_general_weight_subsequence g (by omega) n Bn hN hk nt P NR Ch
  refine ⟨ε,ep,?_⟩
  intro θ z HP T close A δ dp large
  obtain ⟨φ,w,mono,nx,ny,R,Q,ZT,WT⟩:=H θ z HP T close A
  have C:δ≤‖principalGeneralExtendedWeight g n k τ θ₀ w‖:=ge_of_tendsto' WT.norm (fun m=>large (φ m))
  obtain ⟨V,E⟩:=principal_general_nonzero_limit_is_actual_active g hg n P No w nx ny R Q
    (norm_pos_iff.mp (dp.trans_le C))
  exact ⟨φ,w,mono,V,ZT,E ▸ WT⟩

#print axioms general_nonzero_weight_subsequence_persists
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
