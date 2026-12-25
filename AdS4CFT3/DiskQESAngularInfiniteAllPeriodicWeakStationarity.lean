import AdS4CFT3.DiskQESAngularInfinitePeriodicGreenStrip

/-!
# Full physical leading weak Jacobi equation on the periodic disk

The compact-strip Green identity has now been derived for
an arbitrary genuine physical test with circle periodicity.
All full cross energy and affine source work are integrable.
Shrinking the physical rim and axial cutoffs gives the
actual full disk by dominated convergence. The radial
boundary work tends to zero at each physical endpoint and
the angular seam already cancels exactly. This establishes
the complete periodic leading Jacobi weak identity, no
longer restricted to finite or infinite Green trial
families. No strong nonlinear correcting graph or new
quantum-state entropy model is assumed.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology
namespace AdS4CFT3.DiskQES.Angular
open Harmonic

theorem compact_green_strip_integral_limit {f : ℝ×ℝ→ℝ} (I : Integrable f diskMeasure):
    Tendsto (fun δ:ℝ=>∫x,f x ∂compactGreenMeasure δ (1-δ)) (𝓝[>] (0:ℝ)) (𝓝 (∫x,f x ∂diskMeasure)) := by
  let F:=fun δ:ℝ=>(compactGreenStrip δ (1-δ)).indicator f
  have M (δ:ℝ):MeasurableSet (compactGreenStrip δ (1-δ)):=measurableSet_Ioc.prod MeasurableSet.univ
  have L:Tendsto (fun δ:ℝ=>∫x,F δ x ∂diskMeasure) (𝓝[>] (0:ℝ)) (𝓝 (∫x,f x ∂diskMeasure)):=by
    apply tendsto_integral_filter_of_dominated_convergence (fun x=>‖f x‖)
    · exact Eventually.of_forall fun δ=>I.aestronglyMeasurable.indicator (M δ)
    · exact Eventually.of_forall fun δ=>ae_of_all _ fun x=>by
        unfold F;by_cases E:x∈compactGreenStrip δ (1-δ) <;>simp [Set.indicator,E]
    · exact I.norm
    · filter_upwards [ae_actual_depth] with x X
      apply tendsto_const_nhds.congr'
      have Z:0<min x.1 (1-x.1):=lt_min X.1 (sub_pos.mpr X.2)
      filter_upwards [Ioo_mem_nhdsGT Z] with δ E
      have δ1:δ<x.1:=E.2.trans_le (min_le_left _ _)
      have δ2:δ<1-x.1:=E.2.trans_le (min_le_right _ _)
      have T:x∈compactGreenStrip δ (1-δ):=⟨⟨δ1,by linarith only [δ2]⟩,mem_univ _⟩
      simp [F,Set.indicator_of_mem T]
  apply L.congr'
  filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ)<1/2 by norm_num)] with δ E
  have Z:1-δ<1:=by linarith only [E.1]
  unfold F
  rw [integral_indicator (M δ),compact_green_measure_restrict E.1 Z]

theorem physical_reflected_radial_cutoff_limit:
    Tendsto (fun δ:ℝ=>1-δ) (𝓝[>] (0:ℝ)) (𝓝[<] (1:ℝ)) := by
  apply tendsto_nhdsWithin_iff.mpr
  constructor
  · have A:Tendsto (fun δ:ℝ=>1-δ) (𝓝 (0:ℝ)) (𝓝 ((1:ℝ)-0)):=tendsto_const_nhds.sub tendsto_id
    simpa only [sub_zero] using A.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with δ D
    change 0<δ at D
    change 1-δ<1
    linarith only [D]

theorem infinite_actual_all_periodic_green_density_zero {n : ℕ→ℕ} {j : ℕ→ℝ→ℝ} {a b c C : ℝ} {M : ℕ→ℝ}
    (H : CommonSupportFourierData n j a b c C M) (α : ℕ→ℝ) (O : OrthogonalPhaseFamily n α)
    {g : ℝ→ℝ→ℝ} (G : PhysicalFiniteGraph g) (P : CirclePeriodicGraph g):
    (∫x,infiniteGreenDensity n α j g x ∂diskMeasure)=0 := by
  let h:=infiniteClosedGraph n α j
  have I:=infinite_green_density_integrable H.smooth α O G
  have L:=compact_green_strip_integral_limit I
  have ⟨_,R,S⟩:=actual_infinite_periodic_boundary_work H α O G P
  have T: Tendsto (fun δ:ℝ=>radialWeakBoundaryWork h g (1-δ)-radialWeakBoundaryWork h g δ)
      (𝓝[>] (0:ℝ)) (𝓝 0):=by
    have E:=((S.comp physical_reflected_radial_cutoff_limit).sub R)
    simpa only [sub_self,Function.comp_def] using E
  have V:Tendsto (fun δ:ℝ=>∫x,infiniteGreenDensity n α j g x ∂compactGreenMeasure δ (1-δ))
      (𝓝[>] (0:ℝ)) (𝓝 0):=by
    apply T.congr'
    filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ)<1/2 by norm_num)] with δ E
    exact (infinite_periodic_compact_green_identity H.smooth α O G P E.1 (by linarith only [E.2]) (by linarith only [E.1])).symm
  exact tendsto_nhds_unique L V

theorem infinite_actual_all_periodic_leading_weak {n : ℕ→ℕ} {j : ℕ→ℝ→ℝ} {a b c C : ℝ} {M : ℕ→ℝ}
    (H : CommonSupportFourierData n j a b c C M) (α : ℕ→ℝ) (O : OrthogonalPhaseFamily n α)
    {g : ℝ→ℝ→ℝ} (G : PhysicalFiniteGraph g) (P : CirclePeriodicGraph g):
    graphCrossValue (infiniteClosedGraph n α j) g+affineSourceValue (infiniteClosedForce n α j) g=0 := by
  have H0:=infinite_closed_graph_physical H.smooth α O
  have I:=full_cross_integrable H0.measuredR H0.measuredA G.measuredR G.measuredA H0.finiteQuad G.finiteQuad
  have J:=infinite_affine_source_integrable H.smooth α G
  have E:=infinite_actual_all_periodic_green_density_zero H α O G P
  unfold infiniteGreenDensity at E
  rw [integral_add I J] at E
  exact E

#print axioms infinite_actual_all_periodic_leading_weak
end AdS4CFT3.DiskQES.Angular
