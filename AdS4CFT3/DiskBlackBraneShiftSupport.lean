import AdS4CFT3.DiskBlackBraneAllTemperature

/-!
# Area comparison under a finite logarithmic mass shift

Replacing m by m exp(3d) is exactly the same change in the bulk
Lagrangian as translating the second logarithmic height by d. The
slope sector is preserved. Its nonzero UV endpoint variation pairs
with the *limiting* canonical momentum, giving an exact finite
support inequality between two different physical disks.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.DiskThermal.BlackBrane

def completeFlux (m : ℝ) (u p : ℝ→ℝ) (t : ℝ) :=
  if t=0 then boundaryMomentum m u p else radialFlux m u p t

theorem completeFlux_cont {m : ℝ} {u p : ℝ→ℝ} (S : Extremal m u p) (hm : 0≤m) :
    ContinuousOn (completeFlux m u p) (Icc 0 1) := by
  intro t ht
  rcases eq_or_lt_of_le ht.1 with r|pos
  · subst t
    apply ContinuousWithinAt.mono (s:=Icc (0:ℝ) 1) (t:=Ici 0) _ Icc_subset_Ici_self
    apply continuousWithinAt_Ioi_iff_Ici.mp
    change Tendsto (completeFlux m u p) _ (𝓝 (completeFlux m u p 0))
    rw [completeFlux,ite_eq_left rfl]
    apply (radialFlux_boundary_limit S hm).congr'
    filter_upwards [self_mem_nhdsWithin] with x hx
    simp only [completeFlux,ite_eq_right (show 0<x from hx).ne']
  · have C := (flux_continuous S) t (show t∈Ioc (0:ℝ) 1 from ⟨pos,ht.2⟩)
    have I : Ioc (0:ℝ) 1∈𝓝[Icc 0 1] t := by
      filter_upwards [self_mem_nhdsWithin,(eventually_gt_nhds pos).filter_mono (nhdsWithin_le_nhds (s:=Icc 0 1))]
        with y hy hp; exact ⟨hp,hy.2⟩
    have C' := C.mono_of_mem_nhdsWithin I
    apply C'.congr_of_eventuallyEq
    filter_upwards [I] with y hy
    simp only [completeFlux,ite_eq_right hy.1.ne']
    simp only [completeFlux,ite_eq_right pos.ne']

theorem completeFlux_d {m t : ℝ} {u p : ℝ→ℝ} (S : Extremal m u p) (ht : t∈Ioo (0:ℝ) 1) :
    HasDerivAt (completeFlux m u p) (force t (load m t (u t)) (p t)) t := by
  apply (S.equation t ht).congr_of_eventuallyEq
  filter_upwards [eventually_gt_nhds ht.1] with y hy
  simp [completeFlux,hy.ne']

theorem translated_load (m d t u : ℝ) :
    load m t (u+d)=load (m*exp (3*d)) t u := by
  unfold load; rw [mul_add,Real.exp_add]; ring

def translationWork (m n d : ℝ) (u p v r : ℝ→ℝ) (t : ℝ) :=
  partialArea n v r t-partialArea m u p t-(v t+d-u t)*completeFlux m u p t

def translationGap (m n d : ℝ) (u p v r : ℝ→ℝ) (t : ℝ) :=
  excessDensity n v r t-excessDensity m u p t-firstVariation t (load m t (u t)) (p t) (v t+d-u t) (r t-p t)

theorem translation_d {m n d t : ℝ} {u p v r : ℝ→ℝ} (S : Extremal m u p) (T : Extremal n v r)
    (hm : 0≤m) (hn : 0≤n) (ht : t∈Ioo (0:ℝ) 1) :
    HasDerivAt (translationWork m n d u p v r) (translationGap m n d u p v r t) t := by
  have D := (((T.tangent t ht).add_const d).fun_sub (S.tangent t ht)).fun_mul (completeFlux_d S ht)
  apply (((partialArea_deriv (excess_cont T hn) ht).fun_sub (partialArea_deriv (excess_cont S hm) ht)).fun_sub D).congr_deriv
  unfold translationGap firstVariation completeFlux radialFlux
  rw [ite_eq_right ht.1.ne']; ring

theorem translation_convex {m n d t : ℝ} {u p v r : ℝ→ℝ} (S : Extremal m u p) (T : Extremal n v r)
    (hm : 0<m) (hn : n=m*exp (3*d)) (ht : t∈Ioo (0:ℝ) 1) :
    0≤translationGap m n d u p v r t ∧
    (u t≠v t+d → 0<translationGap m n d u p v r t) := by
  have np : 0<n := hn ▸ mul_pos hm (exp_pos _)
  have V := extremal_in_sector T np.le ht
  have e : load m t (v t+d)=load n t (v t) := by rw [translated_load,←hn]
  have Z : DiskSector m t (v t+d) (r t) := ⟨by rw [e]; exact V.exterior,V.incline,by rw [e]; exact V.decay⟩
  have U := extremal_in_sector S hm.le ht
  have B := sector_tangent_le U Z hm ht
  have A : excessDensity n v r t-excessDensity m u p t=
      lagrangian t (load n t (v t)) (r t)-lagrangian t (load m t (u t)) (p t) := by unfold excessDensity lagrangian; ring
  rw [e] at B
  unfold translationGap; rw [A]
  exact ⟨sub_nonneg.mpr B,fun ne=>by
    have D := sector_tangent_strict U Z hm ht (Or.inl ne)
    rw [e] at D; exact sub_pos.mpr D⟩

theorem translation_support_strict {m n d : ℝ} {u p v r : ℝ→ℝ} (S : Extremal m u p) (T : Extremal n v r)
    (hm : 0<m) (hn : n=m*exp (3*d)) (hd : d≠0) :
    -(d*boundaryMomentum m u p)<excessArea n v r-excessArea m u p := by
  have np : 0<n := hn ▸ mul_pos hm (exp_pos _)
  let W := translationWork m n d u p v r
  have C : ContinuousOn W (Icc 0 1) := ((partialArea_cont (excess_cont T np.le)).sub
    (partialArea_cont (excess_cont S hm.le))).sub (((T.continuous.add continuousOn_const).sub S.continuous).mul
      (completeFlux_cont S hm.le))
  have D (t : ℝ) (ht : t∈Ioo (0:ℝ) 1) := translation_d (d:=d) S T hm.le np.le ht
  have M : MonotoneOn W (Icc 0 1) := monotoneOn_of_deriv_nonneg (convex_Icc _ _) C
    (fun x h=>(D x (by rwa [interior_Icc] at h)).differentiableAt.differentiableWithinAt)
    (fun x h=>by have h' : x∈Ioo (0:ℝ) 1 := by rwa [interior_Icc] at h
                 rw [(D x h').deriv]; exact (translation_convex S T hm hn h').1)
  have zero : W 0= -(d*boundaryMomentum m u p) := by simp [W,translationWork,partialArea,completeFlux,S.anchored,T.anchored]
  have cap : W 1=excessArea n v r-excessArea m u p := by simp [W,translationWork,partialArea,excessArea,completeFlux,radialFlux,axis_momentum]
  rw [←zero,←cap]
  have h0 : (0:ℝ)∈Icc 0 1 := ⟨le_rfl,zero_le_one⟩
  have h1 : (1:ℝ)∈Icc 0 1 := ⟨zero_le_one,le_rfl⟩
  apply lt_of_le_of_ne (M h0 h1 zero_le_one)
  intro eq
  have flat (x : ℝ) (hx : x∈Icc (0:ℝ) 1) : W x=W 0 := by
    exact le_antisymm ((M hx h1 hx.2).trans_eq eq.symm) (M h0 hx hx.1)
  have same (x : ℝ) (hx : x∈Ioo (0:ℝ) 1) : u x=v x+d := by
    by_contra ne
    have A : HasDerivAt W 0 x := (hasDerivAt_const x (W 0)).congr_of_eventuallyEq (by
      filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy; exact flat y (Ioo_subset_Icc_self hy))
    have e := A.unique (D x hx)
    exact ((translation_convex S T hm hn hx).2 ne).ne e
  have T0 := (uv_height T).add_const d
  have V : Tendsto u (𝓝[>] (0:ℝ)) (𝓝 (0+d)) := T0.congr' (by
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0:ℝ)<1)] with y hy; exact (same y hy).symm)
  exact hd (by have h := tendsto_nhds_unique (uv_height S) V; linarith)

#print axioms translation_support_strict
end AdS4CFT3.DiskThermal.BlackBrane
