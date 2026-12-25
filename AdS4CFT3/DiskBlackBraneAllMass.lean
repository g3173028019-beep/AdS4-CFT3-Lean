import AdS4CFT3.DiskBlackBraneReconstruction
import AdS4CFT3.DiskBlackBraneSmallExistence

/-!
# Global existence and uniqueness of thermal RT disks at all masses

A strictly subhorizon tip is selected by the continuous shooting map,
then reconstructed into the strong unexpanded RT Euler system. The
result holds for every dimensionless planar mass, not only perturbative
masses and not only a conditional family. Uniqueness is in the regular
rotationally symmetric exterior polar-graph class.
-/
noncomputable section
open Real Set Filter
open scoped Topology
namespace AdS4CFT3.DiskThermal.BlackBrane

theorem shot_tangent {q t : ℝ} (hq : q∈Ioo (0:ℝ) 1) (ht : t∈Ioo (0:ℝ) 1) :
    HasDerivAt (shotHeight q) (shotSlope q t) t := by
  let x := 1-t
  let M := boundaryMass q
  let D := runningMass (capOrbit q)
  let R := runningRate t (rayState q t).1 (t^2*(rayState q t).2)
  have hx : x∈Ioo (0:ℝ) 1 := ⟨sub_pos.mpr ht.2,by unfold x; linarith [ht.1]⟩
  have d := orbit_mass_derivative ⟨hq.1.le,hq.2.le⟩ hx
  have mpos : 0<M := hq.1.trans_le (boundaryMass_ge_tip ⟨hq.1.le,hq.2⟩)
  have dpos : 0<D x := by
    have S := completedMass_pos hq (Ioo_subset_Icc_self hx)
    simpa only [completedMass,if_neg hx.2.ne,orbitMass,D] using S
  have D1 : HasDerivAt D (D x*R) x := by
    simpa only [x,sub_sub_cancel,shotTilt,rayState,D,R] using d
  have Dt : HasDerivAt D (D x*R) (1-t) := D1
  have V : HasDerivAt (fun z:ℝ=>D (1-z)/M) (D x*R*(-1)/M) t :=
    (Dt.comp t ((hasDerivAt_id' t).const_sub 1)).div_const M
  have U := (V.log (div_pos dpos mpos).ne').div_const 3
  apply U.congr_of_eventuallyEq ?_ |>.congr_deriv
  · change ((D x*R*(-1)/M)/(D x/M))/3=axisVelocity t (rayState q t).1 (-(rayState q t).2)
    rw [square_axis_velocity]
    change ((D x*R*(-1)/M)/(D x/M))/3= -R/3
    field_simp [dpos.ne',mpos.ne'] <;> ring
  · filter_upwards [Ioo_mem_nhds ht.1 ht.2] with y hy
    have y1 : 1-y<1 := by linarith [hy.1]
    change log (completedMass q (1-y)/M)/3=log (D (1-y)/M)/3
    rw [completedMass,if_neg y1.ne]; rfl

theorem shot_equation {q t : ℝ} (hq : q∈Ioo (0:ℝ) 1) (ht : t∈Ioo (0:ℝ) 1) :
    HasDerivAt (radialFlux (boundaryMass q) (shotHeight q) (shotSlope q))
      (force t (load (boundaryMass q) t (shotHeight q t)) (shotSlope q t)) t := by
  have H (y : ℝ) (hy : y∈Ioo (0:ℝ) 1) :
      (rayState q y).1<1 ∧ 0<axisGap y (rayState q y).1 (-(rayState q y).2) := by
    obtain ⟨K,J⟩ := ray_square ⟨hq.1.le,hq.2⟩ (Ioo_subset_Ioc_self hy)
    rw [square_axis_gap]
    exact ⟨K.2,(sq_pos_of_pos hy.1).trans_le (square_gap_bounds (Ioo_subset_Icc_self hy) ⟨K.1,K.2.le⟩ J).1⟩
  have hx : 1-t∈Ioo (0:ℝ) 1 := ⟨sub_pos.mpr ht.2,by linarith [ht.1]⟩
  have D := (orbit_weighted_derivative (q:=q) ⟨hq.1.le,hq.2.le⟩ hx).neg.comp t ((hasDerivAt_id' t).const_sub 1)
  apply D.congr_of_eventuallyEq ?_ |>.congr_deriv
  · have J := ray_square (q:=q) ⟨hq.1.le,hq.2⟩ (Ioo_subset_Ioc_self ht)
    change -(axisWeight (1-t)*(rawShot (capOrbit q) (1-t)).2)*(-1)=_
    rw [orbit_load hq (Ioo_subset_Ioc_self ht)]
    unfold rawShot shotTilt
    rw [weight_ray,sub_sub_cancel]
    change -(ang t*inwardCharge t (rayState q t).1 (t^2*(rayState q t).2))*(-1)=
      force t (rayState q t).1 (axisVelocity t (rayState q t).1 (-(rayState q t).2))
    rw [axis_force_chart ht (H t ht).1 (H t ht).2,square_axis_source (Ioo_subset_Ioc_self ht) J.1 J.2]
    ring
  · filter_upwards [Ioo_mem_nhds ht.1 ht.2] with y hy
    change momentum y (load (boundaryMass q) y (shotHeight q y)) (axisVelocity y (rayState q y).1 (-(rayState q y).2))=
      -(axisWeight (1-y)*(rayState q y).2)
    rw [orbit_load hq (Ioo_subset_Ioc_self hy),axis_momentum_chart hy (H y hy).1 (H y hy).2,weight_ray,sub_sub_cancel]
    ring

theorem tip_disk_extremal {q : ℝ} (hq : q∈Ioo (0:ℝ) 1) :
    Extremal (boundaryMass q) (shotHeight q) (shotSlope q) := by
  refine ⟨shot_anchor hq,shotHeight_cont hq,shotSlope_cont ⟨hq.1.le,hq.2⟩,fun _=>shot_tangent hq,?_,fun _=>shot_equation hq⟩
  intro t ht; rw [orbit_load hq ht]
  exact (ray_square ⟨hq.1.le,hq.2⟩ ht).1.2

theorem all_mass_disk_exists {m : ℝ} (hm : 0≤m) : ∃ u p : ℝ→ℝ, Extremal m u p := by
  rcases eq_or_lt_of_le hm with r|mp
  · subst m; obtain ⟨ε,e,H⟩ := small_disk_exists; exact H 0 ⟨le_rfl,e.le⟩
  · obtain ⟨q,hq,rfl⟩ := shoot_prescribed_mass mp
    exact ⟨_,_,tip_disk_extremal hq⟩

theorem all_mass_disk_exists_unique {m : ℝ} (hm : 0≤m) :
    ∃ u p : ℝ→ℝ, Extremal m u p ∧ ∀ v r, Extremal m v r →
      EqOn u v (Icc 0 1) ∧ EqOn p r (Ioc 0 1) := by
  obtain ⟨u,p,E⟩ := all_mass_disk_exists hm
  exact ⟨u,p,E,fun _ _ T=>extremal_unique E T hm⟩

#print axioms tip_disk_extremal
#print axioms all_mass_disk_exists_unique
end AdS4CFT3.DiskThermal.BlackBrane
