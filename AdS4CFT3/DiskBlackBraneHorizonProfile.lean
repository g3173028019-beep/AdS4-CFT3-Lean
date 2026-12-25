import AdS4CFT3.DiskBlackBraneWedgeNesting

/-!
# Uniform approach to the plane of the planar horizon

The coordinate-invariant blackening deficit is 1−M z³. A growing disk
approaches the horizon along every ray with nonzero inward angle;
indeed the limit is uniform on any closed non-grazing angular sector.
This upgrades convergence of a single turning point to convergence of
the full inner surface on every fixed compact set of viewing angles.
The UV endpoint is correctly excluded: its blackening load is zero.
-/
noncomputable section
open Real Set Filter
open scoped Topology
namespace AdS4CFT3.DiskThermal.BlackBrane

def diskLoad (m t : ℝ) := load m t ((physicalDisk m).1 t)

theorem diskLoad_from_tip {m t : ℝ} (hm : 0<m) (ht : t∈Ioc (0:ℝ) 1) :
    diskLoad m t=(capOrbit (physicalTip m) (1-t)).1 := by
  obtain ⟨hq,inv⟩ := physicalTip_inverse hm
  have T := tip_disk_extremal hq
  have K := orbit_load hq ht
  rw [inv] at T K
  have U := (extremal_unique (physical_disk_regular hm.le) T hm.le).1
  unfold diskLoad
  rw [U (Ioc_subset_Icc_self ht)]
  exact K

theorem horizon_orbit_load {x : ℝ} (hx : x∈Ico (0:ℝ) 1) : (capOrbit 1 x).1=1 := by
  have S := chooseShot_spec (a:=1-x) (sub_pos.mpr hx.2) (by linarith [hx.1]) (q:=1) ⟨zero_le_one,le_rfl⟩
  have h : x∈Icc (0:ℝ) (1-(1-x)) := ⟨hx.1,by simp⟩
  rw [S.orbit_eq h]; exact S.horizon_static x h

theorem angular_horizon_error {a : ℝ} (a0 : 0<a) (a1 : a≤1) :
    ∃L≥0, ∀m>0, ∀t∈Icc a 1, dist (diskLoad m t) 1≤L*dist (physicalTip m) 1 := by
  obtain ⟨L,L0,H⟩ := orbit_parameter_bound a0 a1
  refine ⟨L,L0,?_⟩
  intro m hm t ht
  have t0 := a0.trans_le ht.1
  have q := (physicalTip_inverse hm).1
  have hx : 1-t∈Icc (0:ℝ) (1-a) := ⟨sub_nonneg.mpr ht.2,by linarith [ht.1]⟩
  have U := H (physicalTip m) ⟨q.1.le,q.2.le⟩ 1 ⟨zero_le_one,le_rfl⟩ (1-t) hx
  have V := (le_max_left (dist (capOrbit (physicalTip m) (1-t)).1 (capOrbit 1 (1-t)).1)
    (dist (capOrbit (physicalTip m) (1-t)).2 (capOrbit 1 (1-t)).2)).trans (by simpa only [Prod.dist_eq] using U)
  rwa [←diskLoad_from_tip hm ⟨t0,ht.2⟩,horizon_orbit_load (reverse_mem ⟨t0,ht.2⟩)] at V

theorem angular_horizon_uniform {a ε : ℝ} (a0 : 0<a) (a1 : a≤1) (e : 0<ε) :
    ∀ᶠ m in atTop, ∀t∈Icc a 1, dist (diskLoad m t) 1<ε := by
  obtain ⟨L,_,H⟩ := angular_horizon_error a0 a1
  have A := (physicalTip_horizon.dist (tendsto_const_nhds (x:=(1:ℝ)))).const_mul L
  rw [dist_self,mul_zero] at A
  filter_upwards [A.eventually_lt_const e,eventually_gt_atTop (0:ℝ)] with m hm mp
  exact fun t ht=>(H m mp t ht).trans_lt hm

theorem angular_horizon_limit {t : ℝ} (ht : t∈Ioc (0:ℝ) 1) :
    Tendsto (fun m=>diskLoad m t) atTop (𝓝 1) := by
  apply Metric.tendsto_nhds.mpr
  intro ε e
  filter_upwards [angular_horizon_uniform ht.1 ht.2 e] with m hm
  exact hm t ⟨le_rfl,ht.2⟩

/-- Reduced blackening evaluated at the physical dimensional height z.
Here z=R exp(u) t, rather than the dimensionless orbit coordinate. -/
theorem dimensional_disk_load (M R t : ℝ) :
    M*(rayLength M R t*t)^3=diskLoad (M*R^3) t := by
  unfold rayLength diskLoad load
  let u := (physicalDisk (M*R^3)).1 t
  change M*(R*exp u*t)^3=M*R^3*exp (3*u)*t^3
  rw [show 3*u=u+u+u by ring,exp_add,exp_add]; ring

theorem physical_disk_exterior {M R t : ℝ} (hM : 0≤M) (hR : 0<R) (ht : t∈Icc (0:ℝ) 1) :
    M*(rayLength M R t*t)^3<1 := by
  rcases eq_or_lt_of_le ht.1 with z|tp
  · subst t; norm_num
  rw [dimensional_disk_load]
  exact (physical_disk_regular (mul_nonneg hM (pow_nonneg hR.le 3))).exterior t ⟨tp,ht.2⟩

theorem thermal_blackening_limit {M t : ℝ} (hM : 0<M) (ht : t∈Ioc (0:ℝ) 1) :
    Tendsto (fun R=>M*(rayLength M R t*t)^3) atTop (𝓝 1) := by
  have large : Tendsto (fun R:ℝ=>M*R^3) atTop atTop :=
    (tendsto_pow_atTop (by decide : 3≠0)).const_mul_atTop hM
  exact ((angular_horizon_limit ht).comp large).congr fun R=>(dimensional_disk_load M R t).symm

theorem thermal_blackening_uniform {M a ε : ℝ} (hM : 0<M) (a0 : 0<a) (a1 : a≤1) (e : 0<ε) :
    ∀ᶠ R in atTop, ∀t∈Icc a 1, dist (M*(rayLength M R t*t)^3) 1<ε := by
  have large : Tendsto (fun R:ℝ=>M*R^3) atTop atTop :=
    (tendsto_pow_atTop (by decide : 3≠0)).const_mul_atTop hM
  filter_upwards [large.eventually (angular_horizon_uniform a0 a1 e)] with R h
  intro t ht; rw [dimensional_disk_load]; exact h t ht

#print axioms thermal_blackening_uniform
end AdS4CFT3.DiskThermal.BlackBrane
