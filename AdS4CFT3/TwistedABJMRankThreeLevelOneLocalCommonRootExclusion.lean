import AdS4CFT3.TwistedABJMRankThreeLevelOneLocalRootCompactness
/-! # Compact elimination of common roots in the physical neighborhood
A local uniform bound on the roots of the first jointly
continuous test and absence of any common root at the center
imply absence of common roots at all sufficiently nearby
admissible parameters. Apply to the true universal square
polynomial pair and balanced chemical subspace. -/
noncomputable section
open scoped Classical Topology
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Filter Finset

theorem compact_local_common_root_exclusion
    (P Q : Flavors × ℂ → ℂ)(PC:Continuous P)(QC:Continuous Q)
    (C:Flavors→Prop)(Y₀:Flavors)(M:ℝ)
    (B:∀ᶠY in 𝓝 Y₀,C Y→∀z:ℂ,P (Y,z)=0→‖z‖≤M)
    (No:∀z:ℂ,P (Y₀,z)=0→Q (Y₀,z)=0→False):
    ∀ᶠY in 𝓝 Y₀,C Y→∀z:ℂ,P (Y,z)=0→Q (Y,z)≠0:=by
  obtain ⟨ε,ep,Bound⟩:=Metric.eventually_nhds_iff.mp B
  by_contra H
  have seq(n:ℕ):∃Y:Flavors,∃z:ℂ,
      dist Y Y₀<min ε (1/((n:ℝ)+1))∧C Y∧P (Y,z)=0∧Q (Y,z)=0:=by
    by_contra! E
    apply H
    apply Metric.eventually_nhds_iff.mpr
    refine ⟨min ε (1/((n:ℝ)+1)),lt_min ep (by positivity),?_⟩
    intro Y close HC z Z
    exact E Y z close HC Z
  choose Y z close HC pzero qzero using seq
  have T:Tendsto Y atTop (𝓝 Y₀):=tendsto_iff_dist_tendsto_zero.mpr
    (squeeze_zero (fun _=>dist_nonneg) (fun n=>(close n).le.trans (min_le_right _ _))
      tendsto_one_div_add_atTop_nhds_zero_nat)
  have Bz(n:ℕ):z n∈Metric.closedBall 0 M:=by
    rw [Metric.mem_closedBall,dist_zero_right]
    exact Bound ((close n).trans_le (min_le_left _ _)) (HC n) (z n) (pzero n)
  obtain ⟨z₀,_,φ,mono,Lz⟩:=(isCompact_closedBall (0:ℂ) M).tendsto_subseq Bz
  have Pair:Tendsto (fun n=>(Y (φ n),z (φ n))) atTop (𝓝 (Y₀,z₀)):=
    (T.comp mono.tendsto_atTop).prodMk_nhds Lz
  have P0:P (Y₀,z₀)=0:=tendsto_nhds_unique
    (PC.continuousAt.tendsto.comp Pair)
    (tendsto_const_nhds.congr (fun n=>(pzero (φ n)).symm))
  have Q0:Q (Y₀,z₀)=0:=tendsto_nhds_unique
    (QC.continuousAt.tendsto.comp Pair)
    (tendsto_const_nhds.congr (fun n=>(qzero (φ n)).symm))
  exact No z₀ P0 Q0

theorem level_one_joint_no_common_roots_near (Y₀:Flavors)
    (L:levelOneQuarticLeading Y₀≠0)
    (No:∀z:ℂ,levelOneSquareQuartic Y₀ z=0→levelOneSquareJointSecondary Y₀ z=0→False):
    ∀ᶠY in 𝓝 Y₀,balanced Y→∀z:ℂ,levelOneSquareQuartic Y z=0→
      levelOneSquareJointSecondary Y z≠0:=by
  obtain ⟨M,mp,B⟩:=level_one_quartic_uniform_local_root_bound Y₀ L
  exact compact_local_common_root_exclusion (fun p : Flavors × ℂ => levelOneSquareQuartic p.1 p.2)
    (fun p : Flavors × ℂ => levelOneSquareJointSecondary p.1 p.2) level_one_joint_quartic_continuous
    level_one_joint_secondary_continuous balanced Y₀ M B No

#print axioms level_one_joint_no_common_roots_near
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
