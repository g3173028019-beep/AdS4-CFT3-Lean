import AdS4CFT3.DiskBlackBraneCapOpeningAtDepth

/-!
# Tip-critical merger of displaced disks: drift and opening

At the separating value d=ρ_R(z*) the outer disk passes through the
inner tip z*. The inner cylindrical slope diverges, so the finite-slope
Heron derivative proof cannot be used. Here the axis cap supplies the
leading area radius instead. The transverse opening depends only on
the smaller disk. The drift along the line of centers also records the
slope of the larger disk at that same depth.
-/
noncomputable section
open Real Set Filter
open scoped Topology
namespace AdS4CFT3.DiskThermal.BlackBrane

def tipChordDrift (M r R : ℝ) :=
  capOpening M r/(2*tipRadiusThreshold M r R)+transverseSlope M R (capDepth M r)

theorem threshold_positive {M r R : ℝ} (hM : 0≤M) (hr : 0<r) (rR : r<R) :
    0<tipRadiusThreshold M r R := (sub_pos.mpr rR).trans (tipRadiusThreshold_bounds hM hr rR).1

theorem threshold_axial_drift {M r R : ℝ} (hM : 0≤M) (hr : 0<r) (rR : r<R) :
    Tendsto (fun z=>thermalChordX M r R (tipRadiusThreshold M r R) z/(capDepth M r-z))
      (𝓝[<] (capDepth M r)) (𝓝 (tipChordDrift M r R)) := by
  let T := capDepth M r
  let d := tipRadiusThreshold M r R
  have dp : 0<d := threshold_positive hM hr rR
  have I : T∈Ioo (0:ℝ) (capDepth M R) := ⟨capDepth_positive hr,capDepth_strict hM hr rR⟩
  have D : HasDerivAt (fun x=>(transverseExtent M R x)^2) (2*d*transverseSlope M R T) T := by
    apply ((fixedDepth_dimension_derivative hM (hr.trans rR) I).fun_pow 2).congr_deriv
    change (2:ℝ)*(transverseExtent M R T)^1*transverseSlope M R T=2*(transverseExtent M R T)*transverseSlope M R T
    rw [pow_one]
  have J := (hasDerivAt_iff_tendsto_slope_left_right.mp D).1
  have L : Tendsto (fun z=>((transverseExtent M R z)^2-d^2)/(z-T)) (𝓝[<] T) (𝓝 (2*d*transverseSlope M R T)) := by
    exact J.congr (fun z=>slope_def_field (fun x:ℝ=>(transverseExtent M R x)^2) T z)
  have H := ((transverse_cap_opening hM hr).add L).div_const (2*d)
  have e : (capOpening M r+2*d*transverseSlope M R T)/(2*d)=tipChordDrift M r R := by
    change _=capOpening M r/(2*d)+transverseSlope M R T; field_simp [dp.ne']
  rw [e] at H; apply H.congr'
  filter_upwards [self_mem_nhdsWithin] with z (zt : z<T)
  change ((transverseExtent M r z)^2/(T-z)+((transverseExtent M R z)^2-d^2)/(z-T))/(2*d)=
    chordAbscissa (transverseExtent M r z) (transverseExtent M R z) d/(T-z)
  rw [←neg_sub T z]; unfold chordAbscissa
  field_simp [dp.ne',(sub_pos.mpr zt).ne']; ring

theorem threshold_squared_opening {M r R : ℝ} (hM : 0≤M) (hr : 0<r) (rR : r<R) :
    Tendsto (fun z=>(thermalChordY M r R (tipRadiusThreshold M r R) z)^2/(capDepth M r-z))
      (𝓝[<] (capDepth M r)) (𝓝 (capOpening M r)) := by
  let T := capDepth M r
  let d := tipRadiusThreshold M r R
  let X := thermalChordX M r R d
  let Y := thermalChordY M r R d
  have dp : 0<d := threshold_positive hM hr rR
  have H := threshold_axial_drift hM hr rR
  have gz : Tendsto (fun z:ℝ=>T-z) (𝓝[<] T) (𝓝 0) := by
    have j : Tendsto (fun x:ℝ=>x) (𝓝[<] T) (𝓝 T) := nhdsWithin_le_nhds
    simpa only [sub_self] using j.const_sub T
  have x0 : Tendsto X (𝓝[<] T) (𝓝 0) := by
    have J := H.mul gz; rw [mul_zero] at J
    apply J.congr'; filter_upwards [self_mem_nhdsWithin] with z (zt : z<T)
    exact div_mul_cancel₀ _ (sub_pos.mpr zt).ne'
  have K := (transverse_cap_opening hM hr).sub (H.mul x0)
  rw [mul_zero,sub_zero] at K; apply K.congr'
  filter_upwards [Ioo_mem_nhdsLT (capDepth_positive (M:=M) hr)] with z I
  obtain ⟨_,A⟩ := shared_radius_bounds hM hr rR (Ioo_subset_Icc_self I)
  have C := tip_last_contact hM hr rR (Ioo_subset_Ico_self I)
  have eq := (commonRim_two_points A.le dp C.1 (C.2.trans_eq (add_comm _ _))).2.1.1
  change (X z)^2+(Y z)^2=(transverseExtent M r z)^2 at eq
  change (transverseExtent M r z)^2/(T-z)-X z/(T-z)*X z=(Y z)^2/(T-z)
  rw [←eq]; ring

theorem threshold_vertical_opening {M r R : ℝ} (hM : 0≤M) (hr : 0<r) (rR : r<R) :
    Tendsto (fun z=>thermalChordY M r R (tipRadiusThreshold M r R) z/sqrt (capDepth M r-z))
      (𝓝[<] (capDepth M r)) (𝓝 (sqrt (capOpening M r))) := by
  apply (threshold_squared_opening hM hr rR).sqrt.congr'
  apply Eventually.of_forall; intro z
  have p : 0≤thermalChordY M r R (tipRadiusThreshold M r R) z :=
    div_nonneg (sqrt_nonneg _) (mul_nonneg (by norm_num) (threshold_positive hM hr rR).le)
  exact (sqrt_div (sq_nonneg _) _).trans (by rw [sqrt_sq p])

#print axioms threshold_axial_drift
#print axioms threshold_vertical_opening
end AdS4CFT3.DiskThermal.BlackBrane
