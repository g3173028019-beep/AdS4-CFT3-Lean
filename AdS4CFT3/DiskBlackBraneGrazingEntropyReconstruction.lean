import AdS4CFT3.DiskBlackBraneGrazingThermometry
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Reconstructing the renormalized RT entropy from grazing-pair data

For one fixed neutral planar state, let c(ρ) be the measured subleading
grazing-depth coefficient of two radius-ρ disks. Integrating −3c(ρ)/ρ
over radii from zero to R reconstructs the *whole* disk area excess,
not merely its derivative. The UV endpoint is regular: the integrand
is O(ρ²), and the additive vacuum entropy is restored explicitly.
-/
noncomputable section
open Real Filter Set MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.DiskThermal.BlackBrane

def grazingAreaDensity (M r : ℝ) := -3*grazingResponse (M*r^3)/r

theorem grazingAreaDensity_vacuum_edge (M : ℝ) : grazingAreaDensity M 0=0 := by
  simp [grazingAreaDensity]

theorem mass_at_small_radius {M : ℝ} (mp : 0<M) :
    Tendsto (fun r:ℝ=>M*r^3) (𝓝[>] 0) (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
  · simpa using (uv_id.pow 3).const_mul M
  · filter_upwards [self_mem_nhdsWithin] with r (rp : 0<r)
    change 0<M*r^3
    exact mul_pos mp (pow_pos rp 3)

theorem grazingAreaDensity_edge_limit {M : ℝ} (mp : 0<M) :
    Tendsto (fun r=>grazingAreaDensity M r/r^2) (𝓝[>] (0:ℝ)) (𝓝 (3*M/8)) := by
  have H := (grazingResponse_cold.comp (mass_at_small_radius mp)).const_mul (-3*M)
  rw [show -3*M* -(1/8:ℝ)=3*M/8 by ring] at H
  apply H.congr'
  filter_upwards [self_mem_nhdsWithin] with r (rp : 0<r)
  change -3*M*(grazingResponse (M*r^3)/(M*r^3))= -3*grazingResponse (M*r^3)/r/r^2
  field_simp [mp.ne',rp.ne']

theorem grazingAreaDensity_limit_zero {M : ℝ} (mp : 0<M) :
    Tendsto (grazingAreaDensity M) (𝓝[>] 0) (𝓝 0) := by
  have H := (grazingAreaDensity_edge_limit mp).mul (uv_id.pow 2); norm_num at H
  apply H.congr'
  filter_upwards [self_mem_nhdsWithin] with r (rp : 0<r)
  exact div_mul_cancel₀ _ (pow_ne_zero _ rp.ne')

theorem grazingAreaDensity_bulk {M r : ℝ} (mp : 0<M) (rp : 0<r) :
    grazingAreaDensity M r=3*M*r^2*physicalSensitivity (M*r^3) := by
  have x := mul_pos mp (pow_pos rp 3)
  rw [grazingAreaDensity,grazingResponse_mass_first_law x,(onShellArea_mass_deriv x).deriv]
  field_simp [rp.ne']

theorem grazingAreaDensity_cont {M R : ℝ} (mp : 0<M) : ContinuousOn (grazingAreaDensity M) (Icc 0 R) := by
  intro r h
  rcases eq_or_lt_of_le h.1 with e|rp
  · subst r
    have H : ContinuousWithinAt (grazingAreaDensity M) (Ioi 0) 0 := by
      unfold ContinuousWithinAt; rw [grazingAreaDensity_vacuum_edge]; exact grazingAreaDensity_limit_zero mp
    exact (continuousWithinAt_Ioi_iff_Ici.mp H).mono (fun _ q=>q.1)
  have D : ContinuousAt (fun y:ℝ=>M*y^3) r := continuousAt_const.mul (continuousAt_id.pow 3)
  have Q := (physicalSensitivity_contAt (mul_pos mp (pow_pos rp 3))).comp (x:=r) D
  have K : ContinuousAt (fun y:ℝ=>3*M*y^2*physicalSensitivity (M*y^3)) r :=
    (continuousAt_const.mul (continuousAt_id.pow 2)).mul Q
  exact (K.congr_of_eventuallyEq (by filter_upwards [eventually_gt_nhds rp] with y yp; exact grazingAreaDensity_bulk mp yp)).continuousWithinAt

theorem grazingArea_primitive {M r : ℝ} (mp : 0<M) (rp : 0<r) :
    HasDerivAt (fun u=>onShellArea (M*u^3)) (grazingAreaDensity M r) r := by
  have D := (onShellArea_mass_deriv (mul_pos mp (pow_pos rp 3))).comp r (((hasDerivAt_id' r).fun_pow 3).const_mul M)
  rw [grazingAreaDensity_bulk mp rp]
  apply D.congr_deriv; ring

theorem grazingArea_edge_zero {M : ℝ} (mp : 0<M) :
    Tendsto (fun r=>onShellArea (M*r^3)) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  have H := onShellArea_first.mul uv_id
  rw [mul_zero] at H
  have J : Tendsto onShellArea (𝓝[>] (0:ℝ)) (𝓝 0) := by
    apply H.congr'; filter_upwards [self_mem_nhdsWithin] with m (hm : 0<m)
    exact div_mul_cancel₀ _ hm.ne'
  exact J.comp (mass_at_small_radius mp)

theorem integral_grazing_data_area {M R : ℝ} (mp : 0<M) (hr : 0<R) :
    (∫r in 0..R,grazingAreaDensity M r)=onShellArea (M*R^3) := by
  have C := grazingAreaDensity_cont (R:=R) mp
  have i : IntervalIntegrable (grazingAreaDensity M) volume 0 R := by
    apply ContinuousOn.intervalIntegrable; rwa [uIcc_of_le hr.le]
  have F := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto hr
    (fun r (rp : r∈Ioo (0:ℝ) R)=>grazingArea_primitive mp rp.1) i (grazingArea_edge_zero mp)
    ((grazingArea_primitive mp hr).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
  simpa only [sub_zero] using F

theorem entropy_reconstructed_from_pair_data {M R L G : ℝ} (mp : 0<M) (hr : 0<R) :
    onShellEntropy L G (M*R^3)=(2*π*L^2/(4*G))*((∫r in 0..R,-3*grazingResponse (M*r^3)/r)-1) := by
  change _= (2*π*L^2/(4*G))*((∫r in 0..R,grazingAreaDensity M r)-1)
  rw [integral_grazing_data_area mp hr]; rfl

#print axioms entropy_reconstructed_from_pair_data
end AdS4CFT3.DiskThermal.BlackBrane
