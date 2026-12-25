import AdS4CFT3.DiskQESAngularRegularizedPrimalLowerBound

/-!
# Actual regularized full weak primal QES minimum exists uniquely
For every measured physical affine state and any positive
quadratic regularization, choose an actual minimizing
sequence in the complete periodic physical gradient
space. Exact strong midpoint convexity makes it
Cauchy in the genuine H¹-like energy norm. The
closed physical Hilbert space is complete and true
area/height/regularizer continuity gives attainment.
Uniqueness follows from the midpoint gap. The
regularized result does not assert an unregularized
primal QES.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology InnerProductSpace
namespace AdS4CFT3.DiskQES.Angular
open Harmonic

theorem actual_regularized_primal_minimizing_sequence {h : ℝ→ℝ→ℝ}
    (H : PhysicalFiniteGraph h) (P : CirclePeriodicGraph h) (F : DiskGradientL2) (eps : ℝ) {l : ℝ} (L : 0<l):
    ∃u:ℕ→periodicPhysicalClosure H P,
      Tendsto (fun n=>regularizedPhysicalAffinePrimal H P F eps l (u n)) atTop
        (𝓝 (sInf (range (regularizedPhysicalAffinePrimal H P F eps l)))) := by
  let f:=regularizedPhysicalAffinePrimal H P F eps l
  let m:=sInf (range f)
  have B:=actual_regularized_physical_primal_range_bddBelow H P F eps L
  have A:∀n:ℕ,∃u:periodicPhysicalClosure H P,f u<m+1/((n:ℝ)+1):=by
    intro n
    obtain ⟨_,⟨u,rfl⟩,U⟩:=exists_lt_of_csInf_lt (range_nonempty f)
      (show m<m+1/((n:ℝ)+1) from lt_add_of_pos_right m (by positivity))
    exact ⟨u,U⟩
  choose u U using A
  refine ⟨u,?_⟩
  have K:∀n:ℕ,m≤f (u n):=fun n=>csInf_le B ⟨u n,rfl⟩
  have T:Tendsto (fun n:ℕ=>m+1/((n:ℝ)+1)) atTop (𝓝 m):=by
    simpa only [add_zero] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ)).const_add m
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds T K (fun n=>(U n).le)

theorem actual_regularized_primal_minimizing_sequence_cauchy {h : ℝ→ℝ→ℝ}
    (H : PhysicalFiniteGraph h) (P : CirclePeriodicGraph h) (F : DiskGradientL2) (eps : ℝ) {l : ℝ} (L : 0<l)
    {u : ℕ→periodicPhysicalClosure H P}
    (T : Tendsto (fun n=>regularizedPhysicalAffinePrimal H P F eps l (u n)) atTop
        (𝓝 (sInf (range (regularizedPhysicalAffinePrimal H P F eps l))))):
    CauchySeq u := by
  let f:=regularizedPhysicalAffinePrimal H P F eps l
  let m:=sInf (range f)
  have B:=actual_regularized_physical_primal_range_bddBelow H P F eps L
  have K (p q : ℕ):l*‖u p-u q‖^2/8≤(f (u p)+f (u q))/2-m:=by
    have U:=actual_regularized_physical_primal_midpoint_strong H P F eps L (u p) (u q)
    have A:m≤f ((1/2:ℝ) • (u p+u q)):=csInf_le B ⟨_,rfl⟩
    linarith only [U,A]
  rw [Metric.cauchySeq_iff]
  intro η η0
  obtain ⟨N,HN⟩:=Metric.tendsto_atTop.mp T (l*η^2/8) (by positivity)
  refine ⟨N,?_⟩
  intro p P0 q Q0
  have Hp:=HN p P0
  have Hq:=HN q Q0
  rw [Real.dist_eq] at Hp Hq
  have A:f (u p)-m<l*η^2/8:=(le_abs_self _).trans_lt Hp
  have C:f (u q)-m<l*η^2/8:=(le_abs_self _).trans_lt Hq
  have R:l*‖u p-u q‖^2<l*η^2:=by linarith only [K p q,A,C]
  rw [dist_eq_norm]
  exact (sq_lt_sq₀ (norm_nonneg _) η0.le).mp (lt_of_mul_lt_mul_left R L.le)

theorem actual_regularized_physical_primal_exists_unique {h : ℝ→ℝ→ℝ}
    (H : PhysicalFiniteGraph h) (P : CirclePeriodicGraph h) (F : DiskGradientL2) (eps : ℝ) {l : ℝ} (L : 0<l):
    ∃!u:periodicPhysicalClosure H P,
      ∀v:periodicPhysicalClosure H P,regularizedPhysicalAffinePrimal H P F eps l u≤
        regularizedPhysicalAffinePrimal H P F eps l v := by
  let f:=regularizedPhysicalAffinePrimal H P F eps l
  obtain ⟨u,T⟩:=actual_regularized_primal_minimizing_sequence H P F eps L
  obtain ⟨v,V⟩:=cauchySeq_tendsto_of_complete (actual_regularized_primal_minimizing_sequence_cauchy H P F eps L T)
  have C:Continuous f:=actual_regularized_physical_primal_continuous H P F eps l
  have A:f v=sInf (range f):=tendsto_nhds_unique (C.continuousAt.tendsto.comp V) T
  have B:=actual_regularized_physical_primal_range_bddBelow H P F eps L
  have M:∀w:periodicPhysicalClosure H P,f v≤f w:=fun w=>A.trans_le (csInf_le B ⟨w,rfl⟩)
  refine ⟨v,M,?_⟩
  intro w W
  have Q:=actual_regularized_physical_primal_midpoint_strong H P F eps L w v
  have R:=M ((1/2:ℝ) • (w+v))
  have T0:=W v
  have Z:l*‖w-v‖^2≤0:=by linarith only [Q,R,T0]
  have W0:‖w-v‖^2=0:=le_antisymm (nonpos_of_mul_nonpos_right Z L) (sq_nonneg _)
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp W0))

#print axioms actual_regularized_physical_primal_exists_unique
end AdS4CFT3.DiskQES.Angular
