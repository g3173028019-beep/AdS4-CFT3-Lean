import AdS4CFT3.DiskBlackBraneTipCriticalMerger

/-!
# Quadratic detuning law between internal and external last contact

Move the center spacing d through the critical value D for which the two
surfaces last touch at the smaller tip T. On either side, the physical
inverse curvature of the tip fixes the leading separation:
(T−z*)/(d−D)² tends to (1−M T³)/(2T).
The statement allows switching freely between the internal and external
branches while approaching the critical tip; no analytic dependence of
the extremal solution on its boundary data is assumed.
-/
noncomputable section
open Real Set Filter
open scoped Topology
namespace AdS4CFT3.DiskThermal.BlackBrane

theorem outer_cap_flat_scaled {M r R : ℝ} (hM : 0≤M) (hr : 0<r) (rR : r<R) :
    Tendsto (fun z=>(transverseExtent M R z-tipRadiusThreshold M r R)/sqrt (capDepth M r-z))
      (𝓝[<] (capDepth M r)) (𝓝 0) := by
  let T := capDepth M r
  let d := tipRadiusThreshold M r R
  have I : T∈Ioo (0:ℝ) (capDepth M R) := ⟨capDepth_positive hr,capDepth_strict hM hr rR⟩
  have H := (hasDerivAt_iff_tendsto_slope_left_right.mp (fixedDepth_dimension_derivative hM (hr.trans rR) I)).1
  have J : Tendsto (fun z=>(transverseExtent M R z-d)/(z-T)) (𝓝[<] T) (𝓝 (transverseSlope M R T)) :=
    H.congr (fun z=>slope_def_field _ _ _)
  have idl : Tendsto (fun z:ℝ=>z) (𝓝[<] T) (𝓝 T) := nhdsWithin_le_nhds
  have sq : Tendsto (fun z:ℝ=>sqrt (T-z)) (𝓝[<] T) (𝓝 0) := by
    simpa only [sub_self,sqrt_zero] using (idl.const_sub T).sqrt
  have K := J.neg.mul sq; rw [mul_zero] at K; apply K.congr'
  filter_upwards [self_mem_nhdsWithin] with z (p : z<T)
  have sp := sub_pos.mpr p
  have ss := sq_sqrt sp.le
  change -((transverseExtent M R z-d)/(z-T))*sqrt (T-z)=(transverseExtent M R z-d)/sqrt (T-z)
  rw [←neg_sub T z,div_neg,neg_neg]
  field_simp [sp.ne',(sqrt_pos.mpr sp).ne']; rw [ss]

theorem critical_spacing_branches {M r R : ℝ} (hM : 0≤M) (hr : 0<r) (rR : r<R) :
    Tendsto (fun z=>(contactGap M r R z-tipRadiusThreshold M r R)/sqrt (capDepth M r-z))
      (𝓝[<] (capDepth M r)) (𝓝 (-sqrt (capOpening M r))) ∧
    Tendsto (fun z=>(contactSum M r R z-tipRadiusThreshold M r R)/sqrt (capDepth M r-z))
      (𝓝[<] (capDepth M r)) (𝓝 (sqrt (capOpening M r))) := by
  have A := outer_cap_flat_scaled hM hr rR
  have B := transverse_cap_square_root hM hr
  constructor
  · have L := A.sub B; rw [zero_sub] at L; apply L.congr; intro z; dsimp [contactGap]; ring
  · have L := A.add B; rw [zero_add] at L; apply L.congr; intro z; dsimp [contactSum]; ring

theorem critical_spacing_quadratic {M r R : ℝ} (hM : 0≤M) (hr : 0<r) (rR : r<R) {d : ℝ→ℝ}
    (tangent : ∀ᶠ z in 𝓝[<] (capDepth M r),d z=contactGap M r R z ∨ d z=contactSum M r R z) :
    Tendsto (fun z=>(capDepth M r-z)/(d z-tipRadiusThreshold M r R)^2) (𝓝[<] (capDepth M r))
      (𝓝 ((1-M*(capDepth M r)^3)/(2*capDepth M r))) := by
  classical
  let T := capDepth M r
  let D := tipRadiusThreshold M r R
  have ⟨L,H⟩ := critical_spacing_branches hM hr rR
  have Left := L.pow 2; have Right := H.pow 2
  rw [neg_sq,sq_sqrt (capOpening_pos hM hr).le] at Left
  rw [sq_sqrt (capOpening_pos hM hr).le] at Right
  have G := Left.if' (p:=fun z=>d z=contactGap M r R z) Right
  have K : Tendsto (fun z=>(d z-D)^2/(T-z)) (𝓝[<] T) (𝓝 (capOpening M r)) := by
    apply G.congr'
    filter_upwards [tangent,self_mem_nhdsWithin] with z either (p : z<T)
    change (if d z=contactGap M r R z then ((contactGap M r R z-D)/sqrt (T-z))^2 else ((contactSum M r R z-D)/sqrt (T-z))^2)=_
    by_cases c : d z=contactGap M r R z
    · rw [ite_eq_left c,div_pow,sq_sqrt (sub_nonneg.mpr p.le),←c]
    · rw [ite_eq_right c,div_pow,sq_sqrt (sub_nonneg.mpr p.le),←either.resolve_left c]
  have Q := K.inv₀ (capOpening_pos hM hr).ne'
  simpa only [capOpening,inv_div] using Q

#print axioms critical_spacing_quadratic
end AdS4CFT3.DiskThermal.BlackBrane
