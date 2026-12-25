import AdS4CFT3.DiskBlackBraneMinimum

/-!
# Calibration for piecewise radial trial disks

The tangency inequality extends continuously to zero inclination (a
constant-height cap). On a closed ray segment it yields an upper area
comparison with explicit canonical endpoint work. Adjacent segments
therefore require only matching heights, not fictitious derivatives
through the corner of a trial surface.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.DiskThermal.BlackBrane

theorem top_incline {t k : ℝ} (ht : t∈Ioo (0:ℝ) 1) (hk : k<1) :
    1+t*(-t*loadRatio t k)=(1-k)/taper t k := by
  unfold loadRatio
  field_simp [(taper_pos ht hk).ne']
  unfold taper ang; ring

theorem tangent_on_closed_sector {m t u p v q : ℝ} (h : DiskSector m t u p) (hm : 0<m)
    (ht : t∈Ioo (0:ℝ) 1) (ex : load m t v<1) (J : 0≤1+t*q)
    (Q : q≤ -t*loadRatio t (load m t v)) :
    firstVariation t (load m t u) p (v-u) (q-p) ≤
      lagrangian t (load m t v) q-lagrangian t (load m t u) p := by
  let top := -t*loadRatio t (load m t v)
  have jtop : 0<1+t*top := by rw [top_incline ht ex]; exact div_pos (sub_pos.mpr ex) (taper_pos ht ex)
  have S {x : ℝ} (hx : x∈Ioo (0:ℝ) 1) : DiskSector m t v (mix q top x) := by
    refine ⟨ex,?_,?_⟩
    · rw [show 1+t*mix q top x=(1-x)*(1+t*q)+x*(1+t*top) by unfold mix; ring]
      exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr hx.2.le) J) (mul_pos hx.1 jtop)
    · change mix q top x ≤ top
      unfold mix
      linarith [mul_le_mul_of_nonneg_left Q (sub_nonneg.mpr hx.2.le),
        show (1-x)*top+x*top=top by ring]
  have C : Tendsto (mix q top) (𝓝[>] (0:ℝ)) (𝓝 q) := by
    have d := ((mix_d q top 0).continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ))))
    simpa [mix] using d
  have L : Tendsto (fun x=>firstVariation t (load m t u) p (v-u) (mix q top x-p))
      (𝓝[>] (0:ℝ)) (𝓝 (firstVariation t (load m t u) p (v-u) (q-p))) :=
    tendsto_const_nhds.add ((C.sub_const p).mul_const _)
  have R := (((lagrangian_slope ht ex q).continuousAt.tendsto.comp C).sub_const (lagrangian t (load m t u) p))
  apply le_of_tendsto_of_tendsto L R
  filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ)<1 by norm_num)] with x hx
  exact sector_tangent_le h (S hx) hm ht

def closedFlux (m : ℝ) (u p : ℝ→ℝ) (t : ℝ) : ℝ :=
  if t=0 then boundaryMomentum m u p else radialFlux m u p t

theorem closedFlux_cont {m : ℝ} {u p : ℝ→ℝ} (s : Extremal m u p) (hm : 0≤m) :
    ContinuousOn (closedFlux m u p) (Icc 0 1) := by
  intro t ht
  rcases eq_or_lt_of_le ht.1 with z|t0
  · subst t
    apply ContinuousWithinAt.mono (s:=Icc (0:ℝ) 1) (t:=Ici 0) _ Icc_subset_Ici_self
    apply continuousWithinAt_Ioi_iff_Ici.mp
    change Tendsto (closedFlux m u p) _ (𝓝 (closedFlux m u p 0))
    have z : closedFlux m u p 0=boundaryMomentum m u p := by simp [closedFlux]
    rw [z]
    apply (radialFlux_boundary_limit s hm).congr'
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact (if_neg (show t≠0 from (show 0<t from ht).ne')).symm
  · have C : ContinuousOn (closedFlux m u p) (Ioc 0 1) := (flux_continuous s).congr
      (fun x hx=>if_neg hx.1.ne')
    apply (C t ⟨t0,ht.2⟩).mono_of_mem_nhdsWithin
    filter_upwards [self_mem_nhdsWithin,(eventually_gt_nhds t0).filter_mono
      (nhdsWithin_le_nhds (s:=Icc 0 1))] with x hx x0
    exact ⟨x0,hx.2⟩

theorem closedFlux_deriv {m : ℝ} {u p : ℝ→ℝ} (s : Extremal m u p)
    {t : ℝ} (ht : t∈Ioo (0:ℝ) 1) :
    HasDerivAt (closedFlux m u p) (force t (load m t (u t)) (p t)) t := by
  apply (s.equation t ht).congr_of_eventuallyEq
  filter_upwards [eventually_gt_nhds ht.1] with x hx; exact if_neg hx.ne'

/-- A comparison segment may use any continuous density majorant d.
Only pointwise tangency on its open interior enters the integral. -/
theorem calibrated_piece {m a b : ℝ} {u p v d : ℝ→ℝ} (s : Extremal m u p) (hm : 0<m)
    (a0 : 0≤a) (ab : a≤b) (b1 : b≤1) (cv : ContinuousOn v (Icc a b)) (cd : ContinuousOn d (Icc a b))
    (H : ∀ t∈Ioo a b, ∃ q, HasDerivAt v q t ∧
      firstVariation t (load m t (u t)) (p t) (v t-u t) (q-p t) ≤ d t-excessDensity m u p t) :
    partialArea m u p b-partialArea m u p a ≤ (∫ t in a..b, d t) +
      (v a-u a)*closedFlux m u p a-(v b-u b)*closedFlux m u p b := by
  let F (t : ℝ) := (∫ x in a..t,d x)-partialArea m u p t-(v t-u t)*closedFlux m u p t
  have sub : Icc a b ⊆ Icc (0:ℝ) 1 := fun _ h=>⟨a0.trans h.1,h.2.trans b1⟩
  have cu : ContinuousOn d (uIcc a b) := by rwa [uIcc_of_le ab]
  have ci : ContinuousOn (fun t=>∫ x in a..t,d x) (Icc a b) := by
    simpa only [uIcc_of_le ab] using intervalIntegral.continuousOn_primitive_interval cu.integrableOn_Icc
  have dF {t : ℝ} (ht : t∈Ioo a b) : ∃ y, 0≤y ∧ HasDerivAt F y t := by
    obtain ⟨q,dv,Q⟩ := H t ht
    have I : t∈Ioo (0:ℝ) 1 := ⟨a0.trans_lt ht.1,ht.2.trans_le b1⟩
    have A : IntervalIntegrable d volume a t := by
      apply ContinuousOn.intervalIntegrable; rw [uIcc_of_le ht.1.le]
      exact cd.mono (fun x h=>⟨h.1,h.2.trans ht.2.le⟩)
    have cdi := cd.mono Ioo_subset_Icc_self
    have V := intervalIntegral.integral_hasDerivAt_right A
      (ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioo cdi t ht) (cdi.continuousAt (Ioo_mem_nhds ht.1 ht.2))
    have B := (dv.fun_sub (s.tangent t I)).fun_mul (closedFlux_deriv s I)
    refine ⟨d t-excessDensity m u p t-firstVariation t (load m t (u t)) (p t) (v t-u t) (q-p t),by linarith,?_⟩
    apply ((V.fun_sub (partialArea_deriv (excess_cont s hm.le) I)).fun_sub B).congr_deriv
    simp only [closedFlux,if_neg I.1.ne',radialFlux,firstVariation]
    ring
  have M : MonotoneOn F (Icc a b) := by
    apply monotoneOn_of_deriv_nonneg (f:=F) (convex_Icc _ _)
      ((ci.sub ((partialArea_cont (excess_cont s hm.le)).mono sub)).sub
        ((cv.sub (s.continuous.mono sub)).mul ((closedFlux_cont s hm.le).mono sub)))
    · intro t ht; rw [interior_Icc] at ht; obtain ⟨_,_,D⟩ := dF ht
      exact D.differentiableAt.differentiableWithinAt
    · intro t ht; rw [interior_Icc] at ht; obtain ⟨y,hy,D⟩ := dF ht; rwa [D.deriv]
  have E := M (show a∈Icc a b from ⟨le_rfl,ab⟩) (show b∈Icc a b from ⟨ab,le_rfl⟩) ab
  simp only [F,intervalIntegral.integral_same,zero_sub] at E
  linarith

#print axioms tangent_on_closed_sector
#print axioms calibrated_piece
end AdS4CFT3.DiskThermal.BlackBrane
