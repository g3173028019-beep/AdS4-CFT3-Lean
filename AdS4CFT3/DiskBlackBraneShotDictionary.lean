import AdS4CFT3.DiskBlackBraneRunningMass

/-!
# Translation of the shooting equations back to the RT Euler system

The horizon-regular load/charge chart was obtained after cancelling
powers of the blackening factor. On an actual subhorizon trajectory
the inverse equations restore both the original slope and radial force.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.DiskThermal.BlackBrane

theorem square_axis_gap (t k y : ℝ) : axisGap t k (-y)=squareGap t k (t^2*y) := by unfold axisGap squareGap; ring
theorem square_axis_norm (t k y : ℝ) : axisNorm t k (-y)=squareNorm t k (t^2*y) := by
  unfold axisNorm squareNorm; rw [square_axis_gap]

theorem square_axis_velocity (t k y : ℝ) :
    axisVelocity t k (-y)= -runningRate t k (t^2*y)/3 := by
  unfold axisVelocity runningRate; rw [square_axis_norm]; ring

theorem square_axis_incline {t k : ℝ} (τ : taper t k≠0) (y : ℝ) :
    1+t*axisVelocity t k (-y)=(1-k)*squareDrive t k (t^2*y)/taper t k := by
  unfold axisVelocity squareDrive; rw [square_axis_norm]
  field_simp [τ]; unfold taper ang; ring

theorem square_axis_source {t k y : ℝ} (ht : t∈Ioc (0:ℝ) 1) (hk : k∈Ico (0:ℝ) 1)
    (hj : t^2*y∈Icc (0:ℝ) 1) : axisSource t k (-y)=inwardCharge t k (t^2*y) := by
  have G := square_gap_bounds (Ioc_subset_Icc_self ht) ⟨hk.1,hk.2.le⟩ hj
  have d := (sq_pos_of_pos ht.1).trans_le G.1
  have τ := d.trans_le G.2.1
  have N := (sqrt_pos.mpr (one_div_pos.mpr d))
  unfold axisSource inwardCharge
  rw [square_axis_incline τ.ne',square_axis_norm]
  field_simp [ht.1.ne',τ.ne',(sub_pos.mpr hk.2).ne'] <;> ring

theorem SlabShot.weighted_derivative {a q : ℝ} {A : ℝ→ℝ×ℝ} (S : SlabShot a q A) {x : ℝ} (h : x∈Ioo (0:ℝ) (1-a)) :
    HasDerivAt (fun z=>axisWeight z*(A z).2) (axisWeight x*(rawShot A x).2) x := by
  obtain ⟨K,L⟩ := clipShoot_regular S.floorPositive S.floorLeOne
  let G (z : ℝ) := clipShoot S.floorLeOne (z,A z)
  have cG : Continuous G := Continuous.comp (f:=fun z:ℝ=>(z,A z)) L.continuous (continuous_id.prodMk S.continuous)
  have x1 : x<1 := by linarith [h.2,S.floorPositive]
  have D := axisPrimitive_weighted_deriv cG.snd (show x∈Ioo (0:ℝ) 1 from ⟨h.1,x1⟩)
  rw [←S.original (Ioo_subset_Icc_self h)]
  apply D.congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds h.1 h.2] with z hz
  exact congrArg ((axisWeight z)*·) (congrArg Prod.snd (S.flow z (Ioo_subset_Icc_self hz)))

theorem orbit_continuous_half {q : ℝ} (hq : q∈Icc (0:ℝ) 1) : ContinuousOn (capOrbit q) (Ico 0 1) := by
  intro x hx
  let a := (1-x)/2
  have a0 : 0<a := by unfold a; linarith [hx.2]
  have a1 : a≤1 := by unfold a; linarith [hx.1]
  have xx : x<1-a := by unfold a; linarith [hx.2]
  have M : Icc (0:ℝ) (1-a) ∈ 𝓝[Ico 0 1] x := by
    filter_upwards [self_mem_nhdsWithin,(eventually_lt_nhds xx).filter_mono (nhdsWithin_le_nhds (s:=Ico 0 1))] with y hy yd
    exact ⟨hy.1,yd.le⟩
  exact ((orbit_continuousOn a0 a1 hq) x ⟨hx.1,xx.le⟩).mono_of_mem_nhdsWithin M

theorem orbit_square {q x : ℝ} (hq : q∈Icc (0:ℝ) 1) (hx : x∈Ico (0:ℝ) 1) :
    0≤(capOrbit q x).1 ∧ (capOrbit q x).1≤q ∧ shotTilt (capOrbit q) x∈Icc (0:ℝ) 1 := by
  have S := chooseShot_spec (a:=1-x) (sub_pos.mpr hx.2) (by linarith [hx.1]) hq
  have H : x∈Icc (0:ℝ) (1-(1-x)) := ⟨hx.1,by simp⟩
  unfold shotTilt
  rw [S.orbit_eq H]
  exact S.square x H

theorem orbit_mass_derivative {q x : ℝ} (hq : q∈Icc (0:ℝ) 1) (hx : x∈Ioo (0:ℝ) 1) :
    HasDerivAt (runningMass (capOrbit q)) (runningMass (capOrbit q) x*
      runningRate (1-x) (capOrbit q x).1 (shotTilt (capOrbit q) x)) x := by
  let a := (1-x)/2
  have a0 : 0<a := by unfold a; linarith [hx.2]
  have a1 : a≤1 := by unfold a; linarith [hx.1]
  have S := chooseShot_spec a0 a1 hq
  have xx : x∈Ioo (0:ℝ) (1-a) := ⟨hx.1,by unfold a; linarith [hx.2]⟩
  have D := S.mass_derivative xx
  unfold runningMass shotTilt
  rw [S.orbit_eq (Ioo_subset_Icc_self xx)]
  apply D.congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds xx.1 xx.2] with z hz
  rw [S.orbit_eq (Ioo_subset_Icc_self hz)]
  rfl

theorem orbit_weighted_derivative {q x : ℝ} (hq : q∈Icc (0:ℝ) 1) (hx : x∈Ioo (0:ℝ) 1) :
    HasDerivAt (fun z=>axisWeight z*(capOrbit q z).2) (axisWeight x*(rawShot (capOrbit q) x).2) x := by
  let a := (1-x)/2
  have a0 : 0<a := by unfold a; linarith [hx.2]
  have a1 : a≤1 := by unfold a; linarith [hx.1]
  have S := chooseShot_spec a0 a1 hq
  have xx : x∈Ioo (0:ℝ) (1-a) := ⟨hx.1,by unfold a; linarith [hx.2]⟩
  have D := S.weighted_derivative xx
  unfold rawShot shotTilt
  rw [S.orbit_eq (Ioo_subset_Icc_self xx)]
  apply D.congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds xx.1 xx.2] with z hz

  rw [S.orbit_eq (Ioo_subset_Icc_self hz)]

#print axioms orbit_weighted_derivative
end AdS4CFT3.DiskThermal.BlackBrane
