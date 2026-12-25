import AdS4CFT3.DiskBlackBraneExteriorSupport
import AdS4CFT3.DiskBlackBraneShiftSupport

/-!
# Global minimization over all regular exterior meridional graphs

Off-shell competitors need only be anchored regular polar graphs in the
exterior with absolutely integrable subtracted density. They can turn in holographic
depth, have a positive slope, or leave the convexity sector entirely.
The full-disk support calibration integrates through the conformal
boundary using the *limiting* canonical flux, and equality fixes the
entire shape. The vacuum is included, where height independence of the
local Lagrangian needs a separate equality argument.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.DiskThermal.BlackBrane

structure ExteriorGraph (m : ℝ) (v r : ℝ→ℝ) : Prop where
  anchored : v 0=0
  continuous : ContinuousOn v (Icc 0 1)
  localDensity : ContinuousOn (excessDensity m v r) (Ioo 0 1)
  tangent : ∀t∈Ioo 0 1, HasDerivAt v (r t) t
  exterior : ∀t∈Ioo 0 1, load m t (v t)<1
  finite : IntegrableOn (excessDensity m v r) (Icc 0 1)

theorem ExteriorGraph.of_extremal {m : ℝ} {u p : ℝ→ℝ} (S : Extremal m u p) (hm : 0≤m) :
    ExteriorGraph m u p := ⟨S.anchored,S.continuous,(excess_cont S hm).mono Ioo_subset_Icc_self,S.tangent,
      fun t ht=>S.exterior t (Ioo_subset_Ioc_self ht),(excess_cont S hm).integrableOn_Icc⟩

theorem ExteriorGraph.of_sector_competitor {m : ℝ} {v r : ℝ→ℝ} (V : Competitor m v r) :
    ExteriorGraph m v r := ⟨V.anchored,V.continuous,V.finite.mono Ioo_subset_Icc_self,V.tangent,fun _ ht=>(V.sector _ ht).exterior,V.finite.integrableOn_Icc⟩

theorem graph_primitive_cont {m : ℝ} {v r : ℝ→ℝ} (V : ExteriorGraph m v r) :
    ContinuousOn (partialArea m v r) (Icc 0 1) := by
  have I : IntegrableOn (excessDensity m v r) (uIcc (0:ℝ) 1) := by rw [uIcc_of_le zero_le_one]; exact V.finite
  unfold partialArea
  simpa only [uIcc_of_le zero_le_one] using intervalIntegral.continuousOn_primitive_interval I

theorem graph_primitive_d {m t : ℝ} {v r : ℝ→ℝ} (V : ExteriorGraph m v r) (ht : t∈Ioo (0:ℝ) 1) :
    HasDerivAt (partialArea m v r) (excessDensity m v r t) t := by
  have I : IntervalIntegrable (excessDensity m v r) volume 0 t :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1.le).mpr (V.finite.mono_set (Icc_subset_Icc_right ht.2.le))
  exact intervalIntegral.integral_hasDerivAt_right I
    (ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioo V.localDensity t ht)
    (V.localDensity.continuousAt (Ioo_mem_nhds ht.1 ht.2))

def freeRemainder (m : ℝ) (u p v r : ℝ→ℝ) (t : ℝ) :=
  partialArea m v r t-partialArea m u p t-(v t-u t)*completeFlux m u p t

theorem freeRemainder_d {m t : ℝ} {u p v r : ℝ→ℝ} (S : Extremal m u p) (V : ExteriorGraph m v r)
    (hm : 0≤m) (ht : t∈Ioo (0:ℝ) 1) :
    HasDerivAt (freeRemainder m u p v r) (supportGap m u p v r t) t := by
  have B := ((V.tangent t ht).fun_sub (S.tangent t ht)).fun_mul (completeFlux_d S ht)
  apply (((graph_primitive_d V ht).fun_sub (partialArea_deriv (excess_cont S hm) ht)).fun_sub B).congr_deriv
  unfold supportGap firstVariation completeFlux radialFlux
  rw [ite_eq_right ht.1.ne']; ring

theorem freeSupportGap {m t : ℝ} {u p v r : ℝ→ℝ} (S : Extremal m u p) (V : ExteriorGraph m v r)
    (hm : 0≤m) (ht : t∈Ioo (0:ℝ) 1) : 0≤supportGap m u p v r t ∧
      (p t≠r t → 0<supportGap m u p v r t) := by
  unfold supportGap; rw [excess_difference]
  rcases eq_or_lt_of_le hm with eq|pos
  · subst m
    simp only [load,zero_mul,firstVariation,force,zero_div,mul_zero,zero_add]
    exact ⟨sub_nonneg.mpr (velocity_support ht zero_lt_one),fun ne=>sub_pos.mpr (velocity_support_strict ht zero_lt_one ne)⟩
  · have U := extremal_in_sector S pos.le ht
    exact ⟨sub_nonneg.mpr (exterior_support ht pos U (V.exterior _ ht)),
      fun ne=>sub_pos.mpr (exterior_support_strict ht pos U (V.exterior _ ht) (Or.inr ne))⟩

theorem freeRemainder_monotone {m : ℝ} {u p v r : ℝ→ℝ} (S : Extremal m u p) (V : ExteriorGraph m v r)
    (hm : 0≤m) : MonotoneOn (freeRemainder m u p v r) (Icc 0 1) := by
  have C : ContinuousOn (freeRemainder m u p v r) (Icc 0 1) :=
    ((graph_primitive_cont V).sub (partialArea_cont (excess_cont S hm))).sub
      ((V.continuous.sub S.continuous).mul (completeFlux_cont S hm))
  apply monotoneOn_of_deriv_nonneg (convex_Icc _ _) C
  · intro t h; rw [interior_Icc] at h; exact (freeRemainder_d S V hm h).differentiableAt.differentiableWithinAt
  · intro t h; rw [interior_Icc] at h
    rw [(freeRemainder_d S V hm h).deriv]; exact (freeSupportGap S V hm h).1

theorem freeRemainder_ends {m : ℝ} {u p v r : ℝ→ℝ} (S : Extremal m u p) (V : ExteriorGraph m v r) :
    freeRemainder m u p v r 0=0 ∧ freeRemainder m u p v r 1=excessArea m v r-excessArea m u p := by
  simp [freeRemainder,partialArea,excessArea,completeFlux,V.anchored,S.anchored,radialFlux,axis_momentum]

theorem free_graph_least_area {m : ℝ} {u p v r : ℝ→ℝ} (S : Extremal m u p) (V : ExteriorGraph m v r)
    (hm : 0≤m) : excessArea m u p≤excessArea m v r := by
  have Q := freeRemainder_monotone S V hm (show (0:ℝ)∈Icc 0 1 by norm_num) (show (1:ℝ)∈Icc 0 1 by norm_num) zero_le_one
  rwa [(freeRemainder_ends S V).1,(freeRemainder_ends S V).2,sub_nonneg] at Q

theorem free_graph_rigidity {m : ℝ} {u p v r : ℝ→ℝ} (S : Extremal m u p) (V : ExteriorGraph m v r)
    (hm : 0≤m) (eq : excessArea m u p=excessArea m v r) :
    EqOn u v (Icc 0 1) ∧ EqOn p r (Ioo 0 1) := by
  let F := freeRemainder m u p v r
  have M := freeRemainder_monotone S V hm
  have Z := freeRemainder_ends S V
  rw [eq,sub_self] at Z
  have W {t : ℝ} (ht : t∈Icc (0:ℝ) 1) : F t=0 :=
    le_antisymm ((M ht ⟨zero_le_one,le_rfl⟩ ht.2).trans_eq Z.2)
      ((M ⟨le_rfl,zero_le_one⟩ ht ht.1).trans' Z.1.ge)
  have E : EqOn p r (Ioo (0:ℝ) 1) := by
    intro t ht
    have flat : HasDerivAt F 0 t := (hasDerivAt_const t (0:ℝ)).congr_of_eventuallyEq (by
      filter_upwards [Ioo_mem_nhds ht.1 ht.2] with y hy; exact W (Ioo_subset_Icc_self hy))
    have zero := flat.unique (freeRemainder_d S V hm ht)
    exact Classical.byContradiction fun ne=>((freeSupportGap S V hm ht).2 ne).ne zero
  have C := V.continuous.sub S.continuous
  refine ⟨?_,E⟩
  intro t ht
  rcases eq_or_lt_of_le ht.1 with zero|tp
  · subst t; rw [V.anchored,S.anchored]
  have sub : Icc (0:ℝ) t⊆Icc 0 1 := Icc_subset_Icc_right ht.2
  obtain ⟨x,hx,D⟩ := exists_hasDerivAt_eq_slope (fun y=>v y-u y) (fun y=>r y-p y) tp (C.mono sub)
    (fun y hy=>(V.tangent y ⟨hy.1,hy.2.trans_le ht.2⟩).fun_sub (S.tangent y ⟨hy.1,hy.2.trans_le ht.2⟩))
  rw [E ⟨hx.1,hx.2.trans_le ht.2⟩,sub_self,S.anchored,V.anchored] at D
  simp only [sub_zero] at D
  have eq0 : v t-u t=0 := (div_eq_zero_iff.mp D.symm).resolve_right tp.ne'
  exact (sub_eq_zero.mp eq0).symm

/-- No restriction on off-shell radial slope, and no assumption about
the existence of a minimizing disk at the requested temperature. -/
theorem physical_free_minimum {m : ℝ} (hm : 0≤m) {v r : ℝ→ℝ} (V : ExteriorGraph m v r) :
    onShellArea m≤excessArea m v r ∧ (onShellArea m=excessArea m v r →
      EqOn (physicalDisk m).1 v (Icc 0 1) ∧ EqOn (physicalDisk m).2 r (Ioo 0 1)) := by
  rw [←physical_disk_area hm]
  exact ⟨free_graph_least_area (physical_disk_regular hm) V hm,free_graph_rigidity (physical_disk_regular hm) V hm⟩

#print axioms physical_free_minimum
end AdS4CFT3.DiskThermal.BlackBrane
