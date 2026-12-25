import AdS4CFT3.TwistedABJMGeneralAnnulusSequential
import AdS4CFT3.TwistedABJMRankTwoNoChiralBoundary
/-! # Generic rank-two principal chamber is uniformly away from matter divisors
The general finite-rank nonescape theorem supplies a common compact
annulus. Any putative sequence with the complete physical chiral
product tending to zero has a finite nonzero root subsequence.
Its limiting rows would be the forbidden degree-two checkerboard.
Hence a neighborhood of each generic principal angle is uniformly
separated from all chiral divisors on the entire regular rank-two
Bethe set, while possible same-node Weyl collisions are not excluded. -/
noncomputable section
open scoped Classical Topology
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Finset Filter Star

def matterQuartets(Y:Flavors)(x y:Fin 2→ℂ):ℂ:=
  ∏i:Fin 2,∏j:Fin 2,edgeNum Y (x i) (y j)*edgeDen Y (x i) (y j)

theorem matterQuartets_continuous:
    Continuous (fun p:Flavors×WholeTuple (Fin 2)=>matterQuartets p.1 (fun i=>p.2 (.inl i)) (fun j=>p.2 (.inr j))):=by
  unfold matterQuartets edgeNum edgeDen
  fun_prop

set_option maxHeartbeats 700000 in
theorem generic_rank_two_uniform_matter_gap {θ:Angles}(P:principalAngles θ)(A:integerIndependent θ)
    {k:ℕ}(hk:0<k):
    ∃ε δ:ℝ,0<ε∧0<δ∧∀(Y:Flavors)(x y:Fin 2→ℂ),balanced Y→‖Y-phaseFugacity θ‖<ε→
      solutions k 1 Y x y→configurationRegular Y x y→δ≤‖matterQuartets Y x y‖:=by
  let Y₀:=phaseFugacity θ
  obtain ⟨e,M,ep,mp,H⟩:=all_regular_original_spectra_in_one_annulus (J:=Fin 2) k hk one_ne_zero
    (phaseFugacity_nonzero θ) (phaseFugacity_balanced P)
    (by simpa using generic_principal_angle_nonresonance P A hk 2)
  by_contra! Bad
  have chooseSeq(n:ℕ):∃(Y:Flavors)(x y:Fin 2→ℂ),balanced Y∧
      ‖Y-Y₀‖<min e (1/((n:ℝ)+1))∧solutions k 1 Y x y∧configurationRegular Y x y∧
      ‖matterQuartets Y x y‖<1/((n:ℝ)+1):=
    Bad (min e (1/((n:ℝ)+1))) (1/((n:ℝ)+1)) (lt_min ep (by positivity)) (by positivity)
  choose Y x y BY close S R small using chooseSeq
  have HY:Tendsto Y atTop (𝓝 Y₀):=by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    exact squeeze_zero (fun n=>norm_nonneg _) (fun n=>(close n).le.trans (min_le_right _ _))
      tendsto_one_div_add_atTop_nhds_zero_nat
  have HB(n:ℕ): (∀i,M⁻¹≤‖x n i‖∧‖x n i‖≤M)∧(∀j,M⁻¹≤‖y n j‖∧‖y n j‖≤M):=
    H (Y n) (x n) (y n) (BY n) ((close n).trans_le (min_le_left _ _)) (S n) (R n)
  obtain ⟨φ,ξ,η,mono,nX,nZ,NX,NZ,C⟩:=compact_annulus_subsequence x y mp HB
  have regular:∀i j,regularEdge Y₀ (ξ i) (η j):=
    generic_principal_rank_two_limit_chirals_regular P A hk (Y∘φ) (HY.comp mono.tendsto_atTop)
      (x∘φ) (y∘φ) ξ η NX NZ nX nZ (.of_forall (fun n=>S (φ n))) (.of_forall (fun n=>R (φ n)))
  have nonzero:matterQuartets Y₀ ξ η≠0:=prod_ne_zero_iff.mpr (fun i _=>
    prod_ne_zero_iff.mpr (fun j _=>mul_ne_zero (regular i j).1 (regular i j).2))
  have limit:Tendsto (fun n=>matterQuartets (Y (φ n)) (x (φ n)) (y (φ n))) atTop (𝓝 (matterQuartets Y₀ ξ η)):=
    (matterQuartets_continuous.continuousAt (x:=(Y₀,wholeSpectrum ξ η))).tendsto.comp ((HY.comp mono.tendsto_atTop).prodMk_nhds C)
  have vanish:Tendsto (fun n=>‖matterQuartets (Y n) (x n) (y n)‖) atTop (𝓝 0):=
    squeeze_zero (fun n=>norm_nonneg _) (fun n=>(small n).le) tendsto_one_div_add_atTop_nhds_zero_nat
  have eq:=tendsto_nhds_unique limit.norm (vanish.comp mono.tendsto_atTop)
  exact nonzero (norm_eq_zero.mp eq)

#print axioms generic_rank_two_uniform_matter_gap
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
