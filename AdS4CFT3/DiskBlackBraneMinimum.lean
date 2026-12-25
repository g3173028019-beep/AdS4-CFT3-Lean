import AdS4CFT3.DiskBlackBraneSupport

/-!
# Least renormalized area in the physical sector

An anchored regular extremal minimizes the actual area excess among
off-shell competitors which stay in its slope sector and for which the
subtracted density extends continuously to the cutoff. Equality forces
the whole competitor to coincide. This is a sector-constrained global
variational theorem, not minimization over nonaxisymmetric surfaces.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.DiskThermal.BlackBrane

structure Competitor (m : ℝ) (v q : ℝ→ℝ) : Prop where
  anchored : v 0=0
  continuous : ContinuousOn v (Icc 0 1)
  regular : ContinuousOn q (Ioc 0 1)
  tangent : ∀ t∈Ioo 0 1, HasDerivAt v (q t) t
  sector : ∀ t∈Ioo 0 1, DiskSector m t (v t) (q t)
  finite : ContinuousOn (excessDensity m v q) (Icc 0 1)

theorem extremal_competitor {m : ℝ} {u p : ℝ→ℝ} (s : Extremal m u p) (hm : 0≤m) :
    Competitor m u p := ⟨s.anchored,s.continuous,s.regular,s.tangent,
      fun _ ht=>extremal_in_sector s hm ht,excess_cont s hm⟩

def boundaryWork (m : ℝ) (u p v : ℝ→ℝ) (t : ℝ) : ℝ :=
  (v t-u t)*radialFlux m u p t

def partialArea (m : ℝ) (u p : ℝ→ℝ) (t : ℝ) : ℝ :=
  ∫ x in (0:ℝ)..t, excessDensity m u p x

def areaRemainder (m : ℝ) (u p v q : ℝ→ℝ) (t : ℝ) : ℝ :=
  partialArea m v q t-partialArea m u p t-boundaryWork m u p v t

theorem boundaryWork_cont {m : ℝ} {u p v q : ℝ→ℝ} (s : Extremal m u p) (c : Competitor m v q)
    (hm : 0≤m) : ContinuousOn (boundaryWork m u p v) (Icc 0 1) := by
  intro t ht
  rcases eq_or_lt_of_le ht.1 with z|t0
  · subst t
    have V := c.continuous 0 (show (0:ℝ)∈Icc 0 1 by norm_num)
    have atV := V.mono_of_mem_nhdsWithin (mem_of_superset (Ioo_mem_nhdsGT zero_lt_one) Ioo_subset_Icc_self)
    have L := (atV.tendsto.sub (uv_height s)).mul (radialFlux_boundary_limit s hm)
    apply ContinuousWithinAt.mono (s:=Icc (0:ℝ) 1) (t:=Ici 0) _ Icc_subset_Ici_self
    apply continuousWithinAt_Ioi_iff_Ici.mp
    change Tendsto (fun t=>(v t-u t)*radialFlux m u p t) _ (𝓝 ((v 0-u 0)*radialFlux m u p 0))
    simpa only [c.anchored,s.anchored,sub_self,zero_mul] using L
  · have C : ContinuousOn (boundaryWork m u p v) (Ioc 0 1) :=
      ((c.continuous.sub s.continuous).mono Ioc_subset_Icc_self).mul (flux_continuous s)
    apply (C t ⟨t0,ht.2⟩).mono_of_mem_nhdsWithin
    filter_upwards [self_mem_nhdsWithin, (eventually_gt_nhds t0).filter_mono
      (nhdsWithin_le_nhds (s:=Icc 0 1))] with x hx x0
    exact ⟨x0,hx.2⟩

theorem partialArea_cont {m : ℝ} {u p : ℝ→ℝ} (h : ContinuousOn (excessDensity m u p) (Icc 0 1)) :
    ContinuousOn (partialArea m u p) (Icc 0 1) := by
  have I : IntegrableOn (excessDensity m u p) (uIcc (0:ℝ) 1) := by
    rw [uIcc_of_le zero_le_one]; exact h.integrableOn_Icc
  unfold partialArea
  simpa only [uIcc_of_le zero_le_one] using intervalIntegral.continuousOn_primitive_interval I

theorem partialArea_deriv {m : ℝ} {u p : ℝ→ℝ} (h : ContinuousOn (excessDensity m u p) (Icc 0 1))
    {t : ℝ} (ht : t∈Ioo (0:ℝ) 1) : HasDerivAt (partialArea m u p) (excessDensity m u p t) t := by
  have I : IntervalIntegrable (excessDensity m u p) volume 0 t := by
    apply ContinuousOn.intervalIntegrable; rw [uIcc_of_le ht.1.le]
    exact h.mono (fun x hx=>⟨hx.1,hx.2.trans ht.2.le⟩)
  have C := h.mono Ioo_subset_Icc_self
  exact intervalIntegral.integral_hasDerivAt_right I
    (ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioo C t ht) (C.continuousAt (Ioo_mem_nhds ht.1 ht.2))

def supportGap (m : ℝ) (u p v q : ℝ→ℝ) (t : ℝ) : ℝ :=
  excessDensity m v q t-excessDensity m u p t-
    firstVariation t (load m t (u t)) (p t) (v t-u t) (q t-p t)

theorem areaRemainder_deriv {m : ℝ} {u p v q : ℝ→ℝ} (s : Extremal m u p) (c : Competitor m v q)
    (hm : 0≤m) {t : ℝ} (ht : t∈Ioo (0:ℝ) 1) :
    HasDerivAt (areaRemainder m u p v q) (supportGap m u p v q t) t := by
  have B := ((c.tangent t ht).fun_sub (s.tangent t ht)).fun_mul (s.equation t ht)
  apply (((partialArea_deriv c.finite ht).fun_sub (partialArea_deriv (excess_cont s hm) ht)).fun_sub B).congr_deriv
  unfold supportGap firstVariation radialFlux
  ring

theorem areaRemainder_mono {m : ℝ} {u p v q : ℝ→ℝ} (s : Extremal m u p) (c : Competitor m v q)
    (hm : 0<m) : MonotoneOn (areaRemainder m u p v q) (Icc 0 1) := by
  apply monotoneOn_of_deriv_nonneg (f:=areaRemainder m u p v q) (convex_Icc _ _)
    (((partialArea_cont c.finite).sub (partialArea_cont (excess_cont s hm.le))).sub (boundaryWork_cont s c hm.le))
  · intro t ht; rw [interior_Icc] at ht
    exact (areaRemainder_deriv s c hm.le ht).differentiableAt.differentiableWithinAt
  · intro t ht; rw [interior_Icc] at ht
    rw [(areaRemainder_deriv s c hm.le ht).deriv,supportGap,excess_difference]
    exact sub_nonneg.mpr (sector_tangent_le (extremal_in_sector s hm.le ht) (c.sector t ht) hm ht)

theorem areaRemainder_endpoints {m : ℝ} {u p v q : ℝ→ℝ} (s : Extremal m u p) (c : Competitor m v q) :
    areaRemainder m u p v q 0=0 ∧ areaRemainder m u p v q 1=excessArea m v q-excessArea m u p := by
  simp [areaRemainder,partialArea,excessArea,boundaryWork,c.anchored,s.anchored,radialFlux,axis_momentum]

theorem least_area {m : ℝ} {u p v q : ℝ→ℝ} (s : Extremal m u p) (c : Competitor m v q)
    (hm : 0<m) : excessArea m u p ≤ excessArea m v q := by
  have M := areaRemainder_mono s c hm (show (0:ℝ)∈Icc 0 1 by norm_num)
    (show (1:ℝ)∈Icc 0 1 by norm_num) zero_le_one
  rw [(areaRemainder_endpoints s c).1,(areaRemainder_endpoints s c).2] at M
  exact sub_nonneg.mp M

theorem least_area_rigid {m : ℝ} {u p v q : ℝ→ℝ} (s : Extremal m u p) (c : Competitor m v q)
    (hm : 0<m) (eq : excessArea m u p=excessArea m v q) : EqOn u v (Icc 0 1) ∧ EqOn p q (Ioc 0 1) := by
  have M := areaRemainder_mono s c hm
  have Z := areaRemainder_endpoints s c
  have W {t : ℝ} (ht : t∈Icc (0:ℝ) 1) : areaRemainder m u p v q t=0 := by
    have lo := M (show (0:ℝ)∈Icc 0 1 by norm_num) ht ht.1
    have hi := M ht (show (1:ℝ)∈Icc 0 1 by norm_num) ht.2
    rw [Z.1] at lo; rw [Z.2,eq,sub_self] at hi
    exact le_antisymm hi lo
  have E (t : ℝ) (ht : t∈Ioo (0:ℝ) 1) : u t=v t ∧ p t=q t := by
    have A : areaRemainder m u p v q =ᶠ[𝓝 t] fun _=>0 := by
      filter_upwards [Ioo_mem_nhds ht.1 ht.2] with x hx; exact W (Ioo_subset_Icc_self hx)
    have D := ((hasDerivAt_const t (0:ℝ)).congr_of_eventuallyEq A).unique (areaRemainder_deriv s c hm.le ht)
    rw [supportGap,excess_difference] at D
    by_contra n
    have pos := sector_tangent_strict (extremal_in_sector s hm.le ht) (c.sector t ht) hm ht
      (show u t≠v t ∨ p t≠q t from by tauto)
    linarith
  have cl : Icc (0:ℝ) 1 ⊆ closure (Ioo 0 1) := by rw [closure_Ioo zero_ne_one]
  exact ⟨(show EqOn u v (Ioo 0 1) from fun x hx=>(E x hx).1).of_subset_closure
    s.continuous c.continuous Ioo_subset_Icc_self cl,
    (show EqOn p q (Ioo 0 1) from fun x hx=>(E x hx).2).of_subset_closure
    s.regular c.regular Ioo_subset_Ioc_self (Ioc_subset_Icc_self.trans cl)⟩

#print axioms least_area
#print axioms least_area_rigid
end AdS4CFT3.DiskThermal.BlackBrane
