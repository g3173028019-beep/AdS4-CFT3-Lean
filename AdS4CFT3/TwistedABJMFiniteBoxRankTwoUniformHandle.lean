import AdS4CFT3.TwistedABJMRankTwoUniformPhysicalHandle
import AdS4CFT3.TwistedABJMBoundedPhysicalAnnulus
import AdS4CFT3.TwistedABJMBoundedRankTwoChiral
/-! # Rank-two complete original orbital weights on the finite-box safe locus
The genuine compact annulus and finite chiral boundary exclusion
now both use precisely the finite-box nonresonance criterion.
The verified full original quotient handle cancels all pure Weyl
degeneracies; hence all genus-three physical rank-two weights
are locally bounded on this open principal angle locus. -/
noncomputable section
open scoped Classical Matrix Polynomial Topology
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Finset Filter Matrix Polynomial Star

theorem finite_box_principal_rank_two_uniform_original_handle {θ:Angles}
    (P:principalAngles θ){k:ℕ}(hk:0<k){τ:ℂ}(nt:τ≠0)
    (NR:¬boundedDegreeResonance (phaseFugacity θ) τ k 2):
    ∃ε M:ℝ,0<ε∧0<M∧∀(Y:Flavors)(x y:Fin 2→ℂ),balanced Y→‖Y-phaseFugacity θ‖<ε→
      solutions k τ Y x y→configurationRegular Y x y→
      Function.Injective x→Function.Injective y→‖handleElement k τ Y x y‖≤M:=by
  let Y₀:=phaseFugacity θ
  obtain ⟨e,R,ep,rp,bnd⟩:=all_regular_original_spectra_finite_resonance_annulus (J:=Fin 2) k hk nt
    (phaseFugacity_nonzero θ) (phaseFugacity_balanced P)
    (by simpa using NR)
  by_contra! Bad
  have chooseSeq(n:ℕ):∃(Y:Flavors)(x y:Fin 2→ℂ),balanced Y∧
      ‖Y-Y₀‖<min e (1/((n:ℝ)+1))∧solutions k τ Y x y∧configurationRegular Y x y∧
      Function.Injective x∧Function.Injective y∧(n:ℝ)+1<‖handleElement k τ Y x y‖:=
    Bad (min e (1/((n:ℝ)+1))) ((n:ℝ)+1) (lt_min ep (by positivity)) (by positivity)
  choose Y x y BY close S Rg X Z big using chooseSeq
  have HY:Tendsto Y atTop (𝓝 Y₀):=by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    exact squeeze_zero (fun n=>norm_nonneg _) (fun n=>(close n).le.trans (min_le_right _ _))
      tendsto_one_div_add_atTop_nhds_zero_nat
  have annulus(n:ℕ):(∀i,R⁻¹≤‖x n i‖∧‖x n i‖≤R)∧(∀j,R⁻¹≤‖y n j‖∧‖y n j‖≤R):=
    bnd (Y n) (x n) (y n) (BY n) ((close n).trans_le (min_le_left _ _)) (S n) (Rg n)
  obtain ⟨φ,ξ,η,mono,nξ,nη,NX,NZ,C⟩:=compact_annulus_subsequence x y rp annulus
  let z(n:ℕ):CoeffPoint 2:=joinTuples (x (φ n)) (y (φ n))
  let z₀:CoeffPoint 2:=joinTuples ξ η
  have Hchiral:∀i j,regularEdge Y₀ (ξ i) (η j):=
    finite_box_principal_rank_two_limit_chirals_regular P nt NR (Y∘φ) (HY.comp mono.tendsto_atTop)
      (x∘φ) (y∘φ) ξ η NX NZ nξ nη (.of_forall (fun n=>S (φ n))) (.of_forall (fun n=>Rg (φ n)))
  have T:=actual_handle_through_pure_Weyl_limit k τ (Y∘φ) z Y₀ z₀
    (HY.comp mono.tendsto_atTop) C (phaseFugacity_nonzero θ)
    (fun i j=>(Hchiral i j).2)
    (.of_forall (fun n=>⟨BY (φ n),balanced_flavors_nonzero (BY (φ n))⟩))
    (.of_forall (fun n=>S (φ n))) (.of_forall (fun n=>Rg (φ n)))
    (.of_forall (fun n=>⟨X (φ n),Z (φ n)⟩))
  have escape:Tendsto (fun n:ℕ=>‖handleElement k τ (Y n) (x n) (y n)‖) atTop atTop:=
    tendsto_atTop_mono (fun n=>(big n).le)
      (tendsto_atTop_mono (fun n:ℕ=>le_add_of_nonneg_right (by norm_num)) tendsto_natCast_atTop_atTop)
  exact not_tendsto_atTop_of_tendsto_nhds T.norm (escape.comp mono.tendsto_atTop)

#print axioms finite_box_principal_rank_two_uniform_original_handle
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
