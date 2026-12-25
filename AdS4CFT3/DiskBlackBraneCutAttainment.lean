import AdS4CFT3.DiskBlackBraneCommonDepth

/-!
# Realization of the fixed-depth cutoff by the physical disk

The physical disk has been proved to have strictly increasing
holographic height. Its exact inverse provides the actual location of
every sufficiently shallow Poincaré height cutoff. This also
verifies that the proper-cutoff minimum is attained; the minimizing
surface has no regulator chart assumed as a premise.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.DiskThermal.BlackBrane

def diskHeight (m t : ℝ) := exp ((physicalDisk m).1 t)*t

theorem diskHeight_zero (m : ℝ) : diskHeight m 0=0 := by simp [diskHeight]

theorem diskHeight_cont {m : ℝ} (hm : 0≤m) : ContinuousOn (diskHeight m) (Icc 0 1) :=
  (continuous_exp.comp_continuousOn (physical_disk_regular hm).continuous).mul continuousOn_id

theorem diskHeight_mono {m : ℝ} (hm : 0≤m) : StrictMonoOn (diskHeight m) (Icc 0 1) := by
  intro x hx y hy h
  simpa only [height,one_mul,diskHeight] using (height_strictMono (physical_disk_regular hm) zero_lt_one hx hy h)

def physicalCutParameter (m ζ : ℝ) := by
  classical
  exact if h:∃e∈Icc (0:ℝ) 1,diskHeight m e=ζ then h.choose else 0

theorem physicalCutParameter_spec {m ζ : ℝ} (hm : 0≤m) (hz : ζ∈Ioc (0:ℝ) (diskHeight m 1)) :
    physicalCutParameter m ζ∈Ioc (0:ℝ) 1 ∧ diskHeight m (physicalCutParameter m ζ)=ζ := by
  have Q := intermediate_value_Icc zero_le_one (diskHeight_cont hm)
    (show ζ∈Icc (diskHeight m 0) (diskHeight m 1) by rw [diskHeight_zero]; exact Ioc_subset_Icc_self hz)
  have h : ∃e∈Icc (0:ℝ) 1,diskHeight m e=ζ := Q
  unfold physicalCutParameter; rw [dite_eq_left h]
  have H := h.choose_spec
  refine ⟨⟨lt_of_le_of_ne H.1.1 ?_,H.1.2⟩,H.2⟩
  intro z; have Z := H.2; rw [←z,diskHeight_zero] at Z; exact hz.1.ne Z

theorem physicalCutParameter_limit {m : ℝ} (hm : 0≤m) :
    Tendsto (physicalCutParameter m) (𝓝[>] (0:ℝ)) (𝓝[>] (0:ℝ)) := by
  have hp : 0<diskHeight m 1 := mul_pos (exp_pos _) zero_lt_one
  have E : ∀ᶠ ζ in 𝓝[>] (0:ℝ), ζ∈Ioc (0:ℝ) (diskHeight m 1) :=
    mem_of_superset (Ioo_mem_nhdsGT hp) Ioo_subset_Ioc_self
  refine tendsto_nhdsWithin_iff.mpr ⟨tendsto_order.mpr ⟨?_,?_⟩,?_⟩
  · intro b hb
    filter_upwards [E] with ζ he; exact hb.trans (physicalCutParameter_spec hm he).1.1
  · intro b hb
    let a := min 1 (b/2)
    have ap : 0<a := lt_min zero_lt_one (by linarith)
    have a1 : a≤1 := min_le_left _ _
    have ab : a<b := (min_le_right _ _).trans_lt (by linarith)
    have hh : 0<diskHeight m a := mul_pos (exp_pos _) ap
    filter_upwards [E,Ioo_mem_nhdsGT hh] with ζ he h
    obtain ⟨I,K⟩ := physicalCutParameter_spec hm he
    have le := (diskHeight_mono hm).lt_iff_lt (Ioc_subset_Icc_self I) (show a∈Icc (0:ℝ) 1 from ⟨ap.le,a1⟩)
    exact (le.mp (K.trans_lt h.2)).trans ab
  · filter_upwards [E] with ζ he; exact (physicalCutParameter_spec hm he).1.1

theorem physical_disk_cut_chart {m : ℝ} (hm : 0≤m) :
    ProperCutChart m (fun _=>(physicalDisk m).1) (fun _=>(physicalDisk m).2) (fun _ _=>0)
      (fun ζ _=>physicalCutParameter m ζ) := by
  let u := (physicalDisk m).1
  have hp : 0<diskHeight m 1 := mul_pos (exp_pos _) zero_lt_one
  have E : ∀ᶠ ζ in 𝓝[>] (0:ℝ), ζ∈Ioc (0:ℝ) (diskHeight m 1) :=
    mem_of_superset (Ioo_mem_nhdsGT hp) Ioo_subset_Ioc_self
  have U := (uv_height (physical_disk_regular hm)).comp (physicalCutParameter_limit hm)
  have A := U.abs; rw [abs_zero] at A
  have cut := (tendsto_nhdsWithin_iff.mp (physicalCutParameter_limit hm)).1
  constructor
  · filter_upwards [E,cut.eventually_lt_const (by norm_num : (0:ℝ)<1/2),A.eventually_lt_const zero_lt_one] with ζ h hb hc
    exact fun _ _=>⟨(physicalCutParameter_spec hm h).1.1,hb.le,hc.le⟩
  · filter_upwards [E] with ζ h
    exact fun _ _=>(physicalCutParameter_spec hm h).2
  · filter_upwards [E] with ζ h
    intro _ _ t ht
    obtain ⟨s,eq⟩ := physicalCutParameter_spec hm h
    change ζ≤diskHeight m t ↔ _
    nth_rw 1 [←eq]
    exact (diskHeight_mono hm).le_iff_le (Ioc_subset_Icc_self s) ht
  · exact Eventually.of_forall fun _=>aestronglyMeasurable_const
  · exact Eventually.of_forall fun _=>intervalIntegrable_const

theorem attained_proper_disk_limit {m : ℝ} (hm : 0≤m) :
    Tendsto (fun ζ=>rawStarCut m (fun _=>(physicalDisk m).1) (fun _=>(physicalDisk m).2) (fun _ _=>0)
      (fun ξ _=>physicalCutParameter m ξ) ζ-2*π/ζ) (𝓝[>] (0:ℝ)) (𝓝 (2*π*(onShellArea m-1))) := by
  have H := same_height_star_counterterm hm (symmetric_graph_admissible hm) (physical_disk_cut_chart hm)
  rw [symmetric_graph_attains hm,←mul_sub_one] at H
  exact H

#print axioms physical_disk_cut_chart
#print axioms attained_proper_disk_limit
end AdS4CFT3.DiskThermal.BlackBrane
