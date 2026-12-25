import AdS4CFT3.DiskBlackBraneTipOrder
import AdS4CFT3.DiskBlackBraneLogConvex
import Mathlib.Topology.Order.MonotoneContinuity

/-!
# Continuity of the renormalized UV momentum with temperature

The raw pointwise formula has the wrong endpoint value at the conformal
boundary. Instead take a *uniform* cutoff limit on every compact
subhorizon tip range, using the O(t²) radial-flux tail and the
horizon-clearance bound. Shooting then transfers this result to the
actual positive-mass family.
-/
noncomputable section
open Real Set Metric Filter
open scoped Topology
namespace AdS4CFT3.DiskThermal.BlackBrane

def tipMomentum (q : ℝ) := boundaryMomentum (boundaryMass q) (shotHeight q) (shotSlope q)
def cutMomentum (t q : ℝ) := -ang t*(rayState q t).2

theorem physicalTip_contAt {m : ℝ} (hm : 0<m) : ContinuousAt physicalTip m := by
  have M := physicalTip_inverse hm
  apply physicalTip_strictMono.continuousAt_of_image_mem_nhds (Ici_mem_nhds hm)
  apply mem_of_superset (Ioo_mem_nhds M.1.1 M.1.2)
  intro q hq
  exact ⟨boundaryMass q,hq.1.le.trans (boundaryMass_ge_tip ⟨hq.1.le,hq.2⟩),physicalTip_eq hq⟩

theorem shot_flux {q t : ℝ} (hq : q∈Ioo (0:ℝ) 1) (ht : t∈Ioo (0:ℝ) 1) :
    radialFlux (boundaryMass q) (shotHeight q) (shotSlope q) t=cutMomentum t q := by
  obtain ⟨K,J⟩ := ray_square ⟨hq.1.le,hq.2⟩ (Ioo_subset_Ioc_self ht)
  have d : 0<axisGap t (rayState q t).1 (-(rayState q t).2) := by
    rw [square_axis_gap]
    exact (sq_pos_of_pos ht.1).trans_le (square_gap_bounds (Ioo_subset_Icc_self ht) ⟨K.1,K.2.le⟩ J).1
  unfold radialFlux shotSlope cutMomentum
  rw [orbit_load hq (Ioo_subset_Ioc_self ht),axis_momentum_chart ht K.2 d]; ring

theorem tipMomentum_uniform {l Q : ℝ} (l0 : 0<l) (Q1 : Q<1) :
    TendstoUniformlyOn cutMomentum tipMomentum (𝓝[>] (0:ℝ)) (Icc l Q) := by
  let M := Q*exp (rateCap Q)
  let c := 3*M/(4*(1-Q)^2)
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro e ep
  have L : Tendsto (fun t:ℝ=>c*t^2) (𝓝[>] 0) (𝓝 0) := by simpa using (uv_id.pow 2).const_mul c
  filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0:ℝ)<1),L.eventually_lt_const ep] with t ht small
  intro q hq
  have H : q∈Ioo (0:ℝ) 1 := ⟨l0.trans_le hq.1,hq.2.trans_lt Q1⟩
  have mp := H.1.trans_le (boundaryMass_ge_tip (show q∈Ico (0:ℝ) 1 from ⟨H.1.le,H.2⟩))
  have mb : boundaryMass q≤M :=
    (boundaryMass_bounds ⟨H.1.le,hq.2⟩ Q1 (x:=0) ⟨le_rfl,zero_lt_one⟩).2.trans
      (mul_le_mul_of_nonneg_right hq.2 (exp_pos _).le)
  have clear (z : ℝ) (hz : z∈Icc (0:ℝ) 1) : 1-Q≤1-load (boundaryMass q) z (shotHeight q z) := by
    rcases eq_or_lt_of_le hz.1 with r|p
    · subst z; simp only [load,zero_pow (by decide : 3≠0),mul_zero,sub_zero]; linarith [H.1,hq.2]
    · rw [orbit_load H ⟨p,hz.2⟩]
      exact sub_le_sub_left ((orbit_square (show q∈Icc (0:ℝ) 1 from ⟨H.1.le,H.2.le⟩) (reverse_mem ⟨p,hz.2⟩)).2.1.trans hq.2) 1
  have B := radialFlux_boundary_rate (tip_disk_extremal H) mp.le (sub_pos.mpr Q1) clear (Ioo_subset_Ioc_self ht)
  rw [shot_flux H ht] at B
  rw [dist_comm,Real.dist_eq,show |cutMomentum t q-tipMomentum q|=cutMomentum t q-tipMomentum q from abs_of_nonneg B.1]
  have bc : 3*boundaryMass q/(4*(1-Q)^2)≤c :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left mb (by norm_num)) (by positivity)
  exact (B.2.trans (mul_le_mul_of_nonneg_right bc (sq_nonneg _))).trans_lt small

theorem tipMomentum_contAt {q : ℝ} (hq : q∈Ioo (0:ℝ) 1) : ContinuousAt tipMomentum q := by
  let l:=q/2; let Q:=(q+1)/2
  have lo : 0<l := by unfold l; linarith [hq.1]
  have hi : Q<1 := by unfold Q; linarith [hq.2]
  have C : ContinuousOn tipMomentum (Icc l Q) := by
    apply (tipMomentum_uniform lo hi).continuousOn; apply Eventually.frequently
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0:ℝ)<1)] with t ht
    have H := (orbit_section_cont (reverse_mem (Ioo_subset_Ioc_self ht))).snd
    exact (continuousOn_const.mul H).mono (Icc_subset_Icc lo.le hi.le)
  exact C.continuousAt (Icc_mem_nhds (by unfold l; linarith [hq.1]) (by unfold Q; linarith [hq.2]))

theorem extremal_boundaryMomentum_eq {m : ℝ} {u p v r : ℝ→ℝ} (S : Extremal m u p) (T : Extremal m v r) (hm : 0≤m) :
    boundaryMomentum m u p=boundaryMomentum m v r := by
  obtain ⟨H,J⟩ := extremal_unique S T hm
  apply tendsto_nhds_unique (radialFlux_boundary_limit S hm)
  apply (radialFlux_boundary_limit T hm).congr'
  filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0:ℝ)<1)] with t ht
  unfold radialFlux; rw [H (Ioo_subset_Icc_self ht),J (Ioo_subset_Ioc_self ht)]

theorem logResponse_tip (θ : ℝ) : logResponse θ= -tipMomentum (physicalTip (expMass θ)) := by
  let m := expMass θ
  have mp := expMass_pos θ
  have H := physicalTip_inverse mp
  have S := tip_disk_extremal H.1
  rw [H.2] at S
  unfold logResponse tipMomentum
  rw [H.2,extremal_boundaryMomentum_eq (physical_disk_regular mp.le) S mp.le]

theorem logResponse_continuous : Continuous logResponse := by
  have e : Continuous expMass := by unfold expMass; fun_prop
  apply continuous_iff_continuousAt.mpr; intro θ
  have m := expMass_pos θ
  have x := (physicalTip_contAt m).comp (x:=θ) e.continuousAt
  have z := (tipMomentum_contAt (physicalTip_inverse m).1).comp (x:=θ) x
  rw [funext logResponse_tip]; exact z.neg

#print axioms logResponse_continuous
end AdS4CFT3.DiskThermal.BlackBrane
