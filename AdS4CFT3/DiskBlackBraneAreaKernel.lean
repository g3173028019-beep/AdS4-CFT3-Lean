import AdS4CFT3.DiskBlackBraneAreaTangent
import AdS4CFT3.DiskBlackBraneBranchTangent

/-!
# Pointwise convergence and a common majorant for actual disks

A quadratic remainder in the regular state is sufficient. In the area
chart it is multiplied by one additional mass. No m-derivative of a
chosen nonlinear branch is assumed, nor is there any UV cutoff in the
uniform majorant.
-/
noncomputable section
open Real Set Metric Filter MeasureTheory
open scoped Topology Interval NNReal
namespace AdS4CFT3.DiskThermal.BlackBrane

def branchSecond {ε C : ℝ} (B : SmallDiskBranch ε C) (m t : ℝ) : ℝ :=
  (areaD (t,m,B.state m t)-vacuumDensity t)/m+
  ((B.state m t).2/m)^2*areaE (t,m,B.state m t)

theorem SmallDiskBranch.near {ε C : ℝ} (B : SmallDiskBranch ε C) :
    ∀ᶠ m in 𝓝[>] (0:ℝ), 0<m ∧ m∈Icc (0:ℝ) ε ∧ 3*m≤1 := by
  filter_upwards [Ioo_mem_nhdsGT (lt_min B.positive (by norm_num : (0:ℝ)<1/3))] with m hm
  exact ⟨hm.1,⟨hm.1.le,hm.2.le.trans (min_le_left _ _)⟩,by linarith [hm.2.le.trans (min_le_right ε (1/3))]⟩

private theorem vacuum_mem {t : ℝ} (ht : t∈Icc (0:ℝ) 1) : (t,0,(0,0))∈vacuumTube :=
  ⟨ht,⟨le_rfl,tubeMass_pos.le⟩,mem_closedBall_self zero_le_one⟩

theorem SmallDiskBranch.coeff_bound {ε C : ℝ} (B : SmallDiskBranch ε C) {L : ℝ≥0}
    (hL : LipschitzOnWith L areaCoeffs vacuumTube) {m t : ℝ}
    (hm : m∈Icc (0:ℝ) ε) (ht : t∈Icc (0:ℝ) 1) :
    dist (areaCoeffs (t,m,B.state m t)) (areaCoeffs (t,0,(0,0)))≤(L:ℝ)*((C+3)*m) := by
  have d : dist (t,m,B.state m t) (t,0,(0,0))≤(C+3)*m := by
    rw [dist_prod_same_left,Prod.dist_eq,Real.dist_eq,sub_zero,abs_of_nonneg hm.1]
    exact max_le (by nlinarith [hm.1,mul_nonneg B.errorNonneg hm.1])
      (by simpa only [show ((0:ℝ),0)=(0:ℝ×ℝ) from rfl,dist_zero_right] using B.norm_le hm ht)
  exact (hL.dist_le_mul _ (B.tube m hm t ht) _ (vacuum_mem ht)).trans (mul_le_mul_of_nonneg_left d L.coe_nonneg)

private theorem quadratic_div_zero {f : ℝ→ℝ} {c : ℝ}
    (H : ∀ᶠ m in 𝓝[>] (0:ℝ), |f m|≤c*m^2) :
    Tendsto (fun m=>f m/m) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  have T : Tendsto (fun m:ℝ=>c*m) (𝓝[>] 0) (𝓝 0) := by simpa using uv_id.const_mul c
  apply squeeze_zero_norm' _ T
  filter_upwards [H,self_mem_nhdsWithin] with m hm hp
  have mp : 0<m := hp
  rw [Real.norm_eq_abs,abs_div,abs_of_pos mp,div_le_iff₀ mp]
  linarith [show c*m^2=c*m*m by ring]

theorem SmallDiskBranch.second_point {ε C : ℝ} (B : SmallDiskBranch ε C) {t : ℝ} (ht : t∈Icc (0:ℝ) 1) :
    Tendsto (fun m=>branchSecond B m t) (𝓝[>] (0:ℝ)) (𝓝 (quadraticDensity t)) := by
  obtain ⟨L,hL⟩ := area_lipschitz
  let Z (m : ℝ) := B.state m t
  let T (m : ℝ) := tangentState m t
  have Q : Tendsto (fun m=>(areaD (t,m,Z m)-areaD (t,m,T m))/m) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    apply quadratic_div_zero (c:=(L:ℝ)*C)
    filter_upwards [B.near] with m hm
    have h := B.tube m hm.2.1 t ht
    have tm : (t,m,T m)∈vacuumTube := ⟨ht,h.2.1,by simpa only [mem_closedBall,dist_zero_right]
      using ((tangentState_norm ht hm.1.le).trans hm.2.2)⟩
    have l := hL.dist_le_mul _ h _ tm
    rw [dist_prod_same_left,dist_prod_same_left] at l
    have e := (le_max_left _ _).trans (l.trans (mul_le_mul_of_nonneg_left (B.error m hm.2.1 t ht) L.coe_nonneg))
    exact e.trans_eq (by ring)
  have D := Q.add (tangent_areaD_slope t)
  have w : Tendsto (fun m=>((Z m).2-m*diskLinearCharge t)/m) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    apply quadratic_div_zero (c:=C)
    filter_upwards [B.near] with m hm
    exact (le_max_right _ _).trans (B.error m hm.2.1 t ht)
  have W : Tendsto (fun m=>(Z m).2/m) (𝓝[>] (0:ℝ)) (𝓝 (diskLinearCharge t)) := by
    have a := w.add_const (diskLinearCharge t)
    rw [zero_add] at a
    apply a.congr'
    filter_upwards [B.near] with m hm
    field_simp [hm.1.ne'] <;> ring
  have z0 : Tendsto Z (𝓝[>] (0:ℝ)) (𝓝 0) := by
    have h : Tendsto (fun m:ℝ=>(C+3)*m) (𝓝[>] 0) (𝓝 0) := by simpa using uv_id.const_mul (C+3)
    apply squeeze_zero_norm' _ h
    filter_upwards [B.near] with m hm
    exact B.norm_le hm.2.1 ht
  have x : Tendsto (fun m=>(t,m,Z m)) (𝓝[>] (0:ℝ)) (𝓝 (t,0,(0:ℝ×ℝ))) :=
    tendsto_const_nhds.prodMk_nhds (uv_id.prodMk_nhds z0)
  have ev : areaE (t,0,(0,0))=ang t*t^2/128 := congrArg Prod.snd (area_vacuum t)
  have et := ((valley_area_smooth (vacuum_mem ht)).continuousAt.snd.tendsto.comp x)
  change Tendsto (fun m=>areaE (t,m,Z m)) _ (𝓝 (areaE (t,0,(0,0)))) at et
  rw [ev] at et
  rw [zero_add] at D
  have N := D.add ((W.pow 2).mul et)
  apply N.congr'
  exact Eventually.of_forall fun m=>by unfold branchSecond; dsimp only [Z,T]; ring

theorem SmallDiskBranch.second_majorant {ε C : ℝ} (B : SmallDiskBranch ε C) :
    ∃ M≥0, ∀ m∈Ioc (0:ℝ) ε, ∀ t∈Icc (0:ℝ) 1, |branchSecond B m t|≤M := by
  obtain ⟨L,hL⟩ := area_lipschitz
  obtain ⟨Q,Q0,hQ⟩ := areaE_uniform
  let s := C+3
  have s0 : 0≤s := by unfold s; linarith [B.errorNonneg]
  refine ⟨(L:ℝ)*s+s^2*Q,by positivity,?_⟩
  intro m hm t ht
  have mc : m∈Icc (0:ℝ) ε := ⟨hm.1.le,hm.2⟩
  let z := B.state m t
  have D := B.coeff_bound hL mc ht
  rw [area_vacuum] at D
  have D1 : |areaD (t,m,z)-vacuumDensity t|≤(L:ℝ)*(s*m) := (le_max_left _ _).trans D
  have D2 : |(areaD (t,m,z)-vacuumDensity t)/m|≤(L:ℝ)*s := by
    rw [abs_div,abs_of_pos hm.1,div_le_iff₀ hm.1]; linarith [mul_assoc (L:ℝ) s m]
  have w : |z.2/m|≤s := by
    rw [abs_div,abs_of_pos hm.1,div_le_iff₀ hm.1]
    exact (norm_snd_le z).trans (B.norm_le mc ht)
  have E := hQ _ (B.tube m mc t ht)
  unfold branchSecond
  refine (abs_add_le _ _).trans (add_le_add D2 ?_)
  rw [abs_mul,abs_pow]
  exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) w 2) E (abs_nonneg _) (sq_nonneg _)

#print axioms SmallDiskBranch.second_point
#print axioms SmallDiskBranch.second_majorant
end AdS4CFT3.DiskThermal.BlackBrane
