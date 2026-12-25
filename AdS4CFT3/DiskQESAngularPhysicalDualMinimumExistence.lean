import AdS4CFT3.DiskQESAngularWeakDualStrongLimit

/-!
# Any feasible physical affine dual problem has a unique minimizing current
The dual set comprises actual measured subcritical
or saturated weighted currents satisfying the full
periodic affine divergence pairing. If nonempty,
the exact dual cost is nonnegative and strongly
midpoint convex. A minimizing sequence is strongly
Cauchy in the actual L² Hilbert space, its limit
retains feasibility, and Fatou gives attainment.
Thus the dual minimum exists uniquely for prescribed
states with a feasible current, even when no smooth
or complete-gradient primal solution has been proved.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology InnerProductSpace
namespace AdS4CFT3.DiskQES.Angular
open Harmonic

def physicalAffineDualCostSet {h : ℝ→ℝ→ℝ} (H : PhysicalFiniteGraph h)
    (P : CirclePeriodicGraph h) (F : DiskGradientL2) (eps : ℝ):Set ℝ:=
  actualWeakAreaDualCost '' {j:DiskEnergyHilbert | PhysicalAffineQESDualCertificate H P F eps j}

theorem actual_affine_dual_cost_set_bddBelow {h : ℝ→ℝ→ℝ} (H : PhysicalFiniteGraph h)
    (P : CirclePeriodicGraph h) (F : DiskGradientL2) (eps : ℝ):
    BddBelow (physicalAffineDualCostSet H P F eps) := by
  refine ⟨0,?_⟩
  rintro _ ⟨j,J,rfl⟩
  exact actual_weak_dual_cost_nonneg j J.1

theorem actual_affine_dual_cost_minimizing_sequence {h : ℝ→ℝ→ℝ}
    (H : PhysicalFiniteGraph h) (P : CirclePeriodicGraph h) (F : DiskGradientL2) (eps : ℝ)
    (S : ∃j,PhysicalAffineQESDualCertificate H P F eps j):
    ∃j:ℕ→DiskEnergyHilbert,(∀n,PhysicalAffineQESDualCertificate H P F eps (j n)) ∧
      Tendsto (fun n=>actualWeakAreaDualCost (j n)) atTop (𝓝 (sInf (physicalAffineDualCostSet H P F eps))) := by
  let Z:=physicalAffineDualCostSet H P F eps
  let m:=sInf Z
  have B:BddBelow Z:=actual_affine_dual_cost_set_bddBelow H P F eps
  obtain ⟨j0,J0⟩:=S
  have N:Z.Nonempty:=⟨actualWeakAreaDualCost j0,⟨j0,J0,rfl⟩⟩
  have A:∀n:ℕ,∃j,PhysicalAffineQESDualCertificate H P F eps j ∧
      actualWeakAreaDualCost j<m+1/((n:ℝ)+1):=by
    intro n
    obtain ⟨c,⟨j,J,rfl⟩,C⟩:=exists_lt_of_csInf_lt N
      (show m<m+1/((n:ℝ)+1) from lt_add_of_pos_right m (by positivity))
    exact ⟨j,J,C⟩
  choose j J C using A
  refine ⟨j,J,?_⟩
  have L:∀n:ℕ,m≤actualWeakAreaDualCost (j n):=fun n=>csInf_le B ⟨j n,J n,rfl⟩
  have R:Tendsto (fun n:ℕ=>m+1/((n:ℝ)+1)) atTop (𝓝 m):=by
    simpa only [add_zero] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ)).const_add m
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds R L (fun n=>(C n).le)

theorem actual_affine_dual_minimizing_sequence_cauchy {h : ℝ→ℝ→ℝ}
    (H : PhysicalFiniteGraph h) (P : CirclePeriodicGraph h) (F : DiskGradientL2) (eps : ℝ)
    {j : ℕ→DiskEnergyHilbert} (J : ∀n,PhysicalAffineQESDualCertificate H P F eps (j n))
    (L : Tendsto (fun n=>actualWeakAreaDualCost (j n)) atTop (𝓝 (sInf (physicalAffineDualCostSet H P F eps)))):
    CauchySeq j := by
  let Z:=physicalAffineDualCostSet H P F eps
  let m:=sInf Z
  have B:BddBelow Z:=actual_affine_dual_cost_set_bddBelow H P F eps
  have K (p q : ℕ):‖j p-j q‖^2/8≤
      (actualWeakAreaDualCost (j p)+actualWeakAreaDualCost (j q))/2-m:=by
    have M:=actual_affine_dual_certificate_midpoint H P F eps (J p) (J q)
    have A:=actual_weak_dual_midpoint_strong_convexity (J p).1 (J q).1
    have N:m≤actualWeakAreaDualCost (physicalDualMidpoint (j p) (j q)):=csInf_le B ⟨_,M,rfl⟩
    linarith only [A,N]
  rw [Metric.cauchySeq_iff]
  intro η η0
  obtain ⟨N,HN⟩:=Metric.tendsto_atTop.mp L (η^2/8) (by positivity)
  refine ⟨N,?_⟩
  intro p P0 q Q0
  have Hp:=HN p P0
  have Hq:=HN q Q0
  rw [Real.dist_eq] at Hp Hq
  have A:actualWeakAreaDualCost (j p)-m<η^2/8:=(le_abs_self _).trans_lt Hp
  have C:actualWeakAreaDualCost (j q)-m<η^2/8:=(le_abs_self _).trans_lt Hq
  have R:‖j p-j q‖^2<η^2:=by linarith only [K p q,A,C]
  rw [dist_eq_norm]
  exact (sq_lt_sq₀ (norm_nonneg _) η0.le).mp R

theorem actual_physical_affine_dual_minimum_exists_unique {h : ℝ→ℝ→ℝ}
    (H : PhysicalFiniteGraph h) (P : CirclePeriodicGraph h) (F : DiskGradientL2) (eps : ℝ)
    (S : ∃j,PhysicalAffineQESDualCertificate H P F eps j):
    ∃!j:DiskEnergyHilbert,PhysicalAffineQESDualCertificate H P F eps j ∧
      ∀k,PhysicalAffineQESDualCertificate H P F eps k→actualWeakAreaDualCost j≤actualWeakAreaDualCost k := by
  obtain ⟨j,J,L⟩:=actual_affine_dual_cost_minimizing_sequence H P F eps S
  obtain ⟨v,V⟩:=cauchySeq_tendsto_of_complete (actual_affine_dual_minimizing_sequence_cauchy H P F eps J L)
  have W:=actual_affine_dual_certificate_strong_limit H P F eps V J
  have U:=actual_weak_dual_cost_lower_semicont_of_cost_limit V (fun n=>(J n).1) L
  have B:=actual_affine_dual_cost_set_bddBelow H P F eps
  have M:∀k,PhysicalAffineQESDualCertificate H P F eps k→actualWeakAreaDualCost v≤actualWeakAreaDualCost k:=
    fun k K=>U.trans (csInf_le B ⟨k,K,rfl⟩)
  refine ⟨v,⟨W,M⟩,?_⟩
  intro k K
  exact actual_affine_dual_minimum_unique H P F eps K.1 W K.2 M

#print axioms actual_physical_affine_dual_minimum_exists_unique
end AdS4CFT3.DiskQES.Angular
