import AdS4CFT3.DiskQESAngularInfinitePhysicalForce

/-!
# Infinite physical weak stationarity, with finite-mode trials

The full infinite Green response obeys its actual self-work
identity and the weak equation against every finite mixed
physical harmonic trial. Both identities follow by strong
weighted energy convergence and dominated source work, not
boundary integration of an uncontrolled infinite series.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology
namespace AdS4CFT3.DiskQES.Angular
open Harmonic

theorem infinite_partial_is_phase_leading {n : ℕ→ℕ} {j : ℕ→ℝ→ℝ} {a C : ℝ}
    (H : UniformInteriorFourierData n j a C) (α : ℕ→ℝ) (N : ℕ):
    physicalFourierPartial n α j N=phaseFiniteLeading (Finset.range N) n α j := by
  unfold physicalFourierPartial phaseFiniteLeading
  have E:(fun i=>positiveLeadingResponse (n i) (j i))=fun i=>nonnegativeLeadingResponse (n i) (j i):=by
    funext i;unfold nonnegativeLeadingResponse;rw [if_neg (Nat.ne_of_gt (H.positive i))]
  rw [E]

theorem infinite_actual_self_work {n : ℕ→ℕ} {j : ℕ→ℝ→ℝ} {a C : ℝ} {M : ℕ→ℝ}
    (H : SummableInteriorFourierData n j a C M) (α : ℕ→ℝ) (O : OrthogonalPhaseFamily n α):
    2*graphQuadValue (infiniteClosedGraph n α j)+
      affineSourceValue (infiniteClosedForce n α j) (infiniteClosedGraph n α j)=0 := by
  have E:=((infinite_fourier_energy_converges H α O).const_mul 2).add (infinite_source_work_converges H α)
  have Z:Tendsto (fun N=>2*graphQuadValue (physicalFourierPartial n α j N)+
      affineSourceValue (phaseFiniteAffineForce (Finset.range N) n α j) (physicalFourierPartial n α j N)) atTop (𝓝 0):=by
    apply tendsto_const_nhds.congr
    intro N;rw [infinite_partial_is_phase_leading H.uniform α N]
    exact (phase_finite_leading_stationary (Finset.range N) n α j (fun i _=>H.uniform.source i)).symm
  exact tendsto_nhds_unique E Z

theorem graph_cross_symmetric (h g : ℝ→ℝ→ℝ):graphCrossValue h g=graphCrossValue g h := by
  unfold graphCrossValue
  apply integral_congr_ae
  exact ae_of_all _ fun x=>by unfold fullCross crossDensity;ring

theorem infinite_cross_tail_decomposition {n : ℕ→ℕ} {j : ℕ→ℝ→ℝ} {a C : ℝ} {M : ℕ→ℝ}
    (H : SummableInteriorFourierData n j a C M) (α : ℕ→ℝ) (O : OrthogonalPhaseFamily n α) (N : ℕ)
    {g : ℝ→ℝ→ℝ} (G : PhysicalFiniteGraph g):
    graphCrossValue (infiniteClosedGraph n α j) g=graphCrossValue (physicalFourierPartial n α j N) g+
      graphCrossValue (infiniteFourierTail n α j N) g := by
  rw [graph_cross_symmetric (physicalFourierPartial n α j N) g,graph_cross_symmetric (infiniteFourierTail n α j N) g,
    ←graph_cross_add_right G (physical_fourier_partial_contract H.uniform α N) (infinite_fourier_tail_physical H α O N),
    graph_cross_symmetric g _]
  unfold graphCrossValue
  apply integral_congr_ae
  filter_upwards [ae_actual_depth] with x X
  unfold fullCross measuredGraphR measuredGraphA
  rw [infinite_fourier_tail_radial_decomposition H.uniform α N X x.2,infinite_fourier_tail_angular_decomposition H.uniform α N X x.2]

theorem graph_value_nonneg {g : ℝ→ℝ→ℝ}:0≤graphQuadValue g := by
  unfold graphQuadValue
  exact integral_nonneg_of_ae (by filter_upwards [ae_actual_depth] with x X; exact quadratic_nonneg (Ioo_subset_Icc_self X) _ _)

theorem infinite_cross_with_fixed_graph_tail_zero {n : ℕ→ℕ} {j : ℕ→ℝ→ℝ} {a C : ℝ} {M : ℕ→ℝ}
    (H : SummableInteriorFourierData n j a C M) (α : ℕ→ℝ) (O : OrthogonalPhaseFamily n α)
    {g : ℝ→ℝ→ℝ} (G : PhysicalFiniteGraph g):
    Tendsto (fun N=>graphCrossValue (infiniteFourierTail n α j N) g) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε E
  let B:=graphQuadValue g
  have B0:0≤B:=graph_value_nonneg
  let δ:=ε/(2*(B+1))
  have δ0:0<δ:=div_pos E (by positivity)
  have A:δ*B<ε/2:=by
    have R:δ*(B+1)=ε/2:=by unfold δ;field_simp [show B+1≠0 by positivity]
    linarith only [R,δ0]
  have T:=infinite_fourier_tail_energy_tendsto_zero H α O
  rw [Metric.tendsto_atTop] at T
  obtain ⟨N0,HN⟩:=T (δ*(ε/2)) (by positivity)
  refine ⟨N0,?_⟩
  intro N N1
  rw [Real.dist_eq,sub_zero,graph_cross_symmetric]
  have F:=physical_cross_weighted_young G (infinite_fourier_tail_physical H α O N) δ0
  have Z:=HN N N1
  rw [Real.dist_eq,sub_zero] at Z
  have Z0:graphQuadValue (infiniteFourierTail n α j N)/δ<ε/2:=by
    apply (div_lt_iff₀ δ0).mpr
    exact (le_abs_self _).trans_lt (Z.trans_eq (mul_comm _ _))
  change |graphCrossValue g (infiniteFourierTail n α j N)|≤δ*B+_ at F
  linarith only [F,A,Z0]

theorem infinite_cross_with_fixed_graph_limit {n : ℕ→ℕ} {j : ℕ→ℝ→ℝ} {a C : ℝ} {M : ℕ→ℝ}
    (H : SummableInteriorFourierData n j a C M) (α : ℕ→ℝ) (O : OrthogonalPhaseFamily n α)
    {g : ℝ→ℝ→ℝ} (G : PhysicalFiniteGraph g):
    Tendsto (fun N=>graphCrossValue (physicalFourierPartial n α j N) g) atTop
      (𝓝 (graphCrossValue (infiniteClosedGraph n α j) g)) := by
  have K:Tendsto (fun _ : ℕ=>graphCrossValue (infiniteClosedGraph n α j) g) atTop
      (𝓝 (graphCrossValue (infiniteClosedGraph n α j) g)):=tendsto_const_nhds
  have E:=K.sub (infinite_cross_with_fixed_graph_tail_zero H α O G)
  rw [sub_zero] at E
  apply E.congr;intro N
  linarith only [infinite_cross_tail_decomposition H α O N G]

theorem infinite_actual_finite_test_weak {n : ℕ→ℕ} {j : ℕ→ℝ→ℝ} {a C : ℝ} {M : ℕ→ℝ}
    (H : SummableInteriorFourierData n j a C M) (α : ℕ→ℝ) (O : OrthogonalPhaseFamily n α)
    {ι : Type*} (s : Finset ι) (m : ι→ℕ) (β : ι→ℝ) (f v : ι→ℝ→ℝ)
    (S : ∀k∈s,MixedPhysicalModeResponse (m k) (f k) (v k)):
    graphCrossValue (infiniteClosedGraph n α j) (phaseFiniteGraph s m β v)+
      affineSourceValue (infiniteClosedForce n α j) (phaseFiniteGraph s m β v)=0 := by
  have G:=phase_finite_physical_graph s m β f v S
  have E:=(infinite_cross_with_fixed_graph_limit H α O G).add (infinite_source_value_converges H α G)
  have Z:Tendsto (fun N=>graphCrossValue (physicalFourierPartial n α j N) (phaseFiniteGraph s m β v)+
      affineSourceValue (phaseFiniteAffineForce (Finset.range N) n α j) (phaseFiniteGraph s m β v)) atTop (𝓝 0):=by
    apply tendsto_const_nhds.congr
    intro N;rw [infinite_partial_is_phase_leading H.uniform α N]
    exact (phase_finite_weak_cancellation (Finset.range N) s n m α β j f v (fun i _=>H.uniform.source i) S).symm
  exact tendsto_nhds_unique E Z

#print axioms infinite_actual_self_work
#print axioms infinite_actual_finite_test_weak
end AdS4CFT3.DiskQES.Angular
