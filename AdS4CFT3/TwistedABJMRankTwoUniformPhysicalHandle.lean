import AdS4CFT3.TwistedABJMPhysicalWeylExtension
import AdS4CFT3.TwistedABJMGeneralAnnulusSequential
import AdS4CFT3.TwistedABJMRankTwoNoChiralBoundary
/-! # Uniform genuine rank-two weights near a generic principal angle
At rank two the earlier checkerboard obstruction excludes every
finite limiting chiral divisor. The all-rank nonescape theorem
excludes roots diverging or vanishing. The exact quotient-Jacobian
formula removes the remaining possible pure Weyl collisions.
Consequently every genuine original genus-three regular orbital
weight is uniformly bounded in a common parameter neighborhood
of generic principal angles at zero topological twist. This is
not an assertion of full-rank large-N uniformity or dominance. -/
noncomputable section
open scoped Classical Matrix Polynomial Topology
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Finset Filter Matrix Polynomial Star

theorem balanced_flavors_nonzero {Y:Flavors}(B:balanced Y):∀a,Y a≠0:=by
  unfold balanced at B
  have H:(∏a:Fin 4,Y a)≠0:=by rw [B];norm_num
  exact fun a=>prod_ne_zero_iff.mp H a (mem_univ _)

theorem generic_principal_rank_two_uniform_original_handle {θ:Angles}
    (P:principalAngles θ)(A:integerIndependent θ){k:ℕ}(hk:0<k):
    ∃ε M:ℝ,0<ε∧0<M∧∀(Y:Flavors)(x y:Fin 2→ℂ),balanced Y→‖Y-phaseFugacity θ‖<ε→
      solutions k 1 Y x y→configurationRegular Y x y→
      Function.Injective x→Function.Injective y→‖handleElement k 1 Y x y‖≤M:=by
  let Y₀:=phaseFugacity θ
  obtain ⟨e,R,ep,rp,bnd⟩:=all_regular_original_spectra_in_one_annulus (J:=Fin 2) k hk one_ne_zero
    (phaseFugacity_nonzero θ) (phaseFugacity_balanced P)
    (by simpa using generic_principal_angle_nonresonance P A hk 2)
  by_contra! Bad
  have chooseSeq(n:ℕ):∃(Y:Flavors)(x y:Fin 2→ℂ),balanced Y∧
      ‖Y-Y₀‖<min e (1/((n:ℝ)+1))∧solutions k 1 Y x y∧configurationRegular Y x y∧
      Function.Injective x∧Function.Injective y∧(n:ℝ)+1<‖handleElement k 1 Y x y‖:=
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
    generic_principal_rank_two_limit_chirals_regular P A hk (Y∘φ) (HY.comp mono.tendsto_atTop)
      (x∘φ) (y∘φ) ξ η NX NZ nξ nη (.of_forall (fun n=>S (φ n))) (.of_forall (fun n=>Rg (φ n)))
  have T:=actual_handle_through_pure_Weyl_limit k 1 (Y∘φ) z Y₀ z₀
    (HY.comp mono.tendsto_atTop) C (phaseFugacity_nonzero θ)
    (fun i j=>(Hchiral i j).2)
    (.of_forall (fun n=>⟨BY (φ n),balanced_flavors_nonzero (BY (φ n))⟩))
    (.of_forall (fun n=>S (φ n))) (.of_forall (fun n=>Rg (φ n)))
    (.of_forall (fun n=>⟨X (φ n),Z (φ n)⟩))
  have escape:Tendsto (fun n:ℕ=>‖handleElement k 1 (Y n) (x n) (y n)‖) atTop atTop:=
    tendsto_atTop_mono (fun n=>(big n).le)
      (tendsto_atTop_mono (fun n:ℕ=>le_add_of_nonneg_right (by norm_num)) tendsto_natCast_atTop_atTop)
  exact not_tendsto_atTop_of_tendsto_nhds T.norm (escape.comp mono.tendsto_atTop)

#print axioms generic_principal_rank_two_uniform_original_handle
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
