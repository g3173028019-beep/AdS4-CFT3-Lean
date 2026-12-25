import AdS4CFT3.DiskBlackBraneAreaKernel
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# On-shell thermal disk entropy and relative entropy through second order

The area in this file is evaluated on an actual exact Euler–Lagrange
disk. Existence and uniqueness near vacuum are proved, not hypotheses.
The vacuum-subtracted area is m/8 − m²/280 + o(m²). Consequently the
dimensionless relative entropy (modular excess m/8 minus the exact
area excess) has the strictly positive coefficient 1/280.
-/
noncomputable section
open Real Set Metric Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.DiskThermal.BlackBrane

theorem SmallDiskBranch.second_continuous {ε C : ℝ} (B : SmallDiskBranch ε C) {m : ℝ} (hm : m∈Icc (0:ℝ) ε) :
    ContinuousOn (branchSecond B m) (Icc 0 1) := by
  have a := B.continuous m hm
  have c : Continuous (fun t:ℝ=>(t,m,B.state m t)) := continuous_id.prodMk (continuous_const.prodMk a)
  have jc : ContinuousOn (fun t=>areaCoeffs (t,m,B.state m t)) (Icc (0:ℝ) 1) := by
    intro t ht
    exact (ContinuousAt.comp (f:=fun r:ℝ=>(r,m,B.state m r)) (x:=t) (valley_area_smooth (B.tube m hm t ht)).continuousAt c.continuousAt).continuousWithinAt
  have v : Continuous vacuumDensity := by unfold vacuumDensity ang; fun_prop
  exact ((jc.fst.sub v.continuousOn).div_const m).add (((a.snd.div_const m).pow 2).continuousOn.mul jc.snd)

theorem SmallDiskBranch.second_integral_limit {ε C : ℝ} (B : SmallDiskBranch ε C) :
    Tendsto (fun m=>∫ t in Ioo (0:ℝ) 1,branchSecond B m t) (𝓝[>] (0:ℝ)) (𝓝 (-1/280)) := by
  obtain ⟨M,_,H⟩ := B.second_majorant
  let μ := volume.restrict (Ioo (0:ℝ) 1)
  have T := tendsto_integral_filter_of_dominated_convergence (μ:=μ) (F:=branchSecond B) (f:=quadraticDensity)
    (fun _=>M) (B.near.mono fun _ h=>((B.second_continuous h.2.1).mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo)
    (B.near.mono fun m hm=>by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      exact H m ⟨hm.1,hm.2.1.2⟩ t (Ioo_subset_Icc_self ht))
    (by dsimp [μ]; simp)
    (by filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht; exact B.second_point (Ioo_subset_Icc_self ht))
  have Q := quadraticDensity_integral
  rw [intervalIntegral.integral_of_le zero_le_one,integral_Ioc_eq_integral_Ioo] at Q
  exact Q ▸ T

theorem SmallDiskBranch.second_exact {ε C : ℝ} (B : SmallDiskBranch ε C) {m : ℝ} (hm : m∈Ioc (0:ℝ) ε) :
    excessArea m (chartHeight (B.state m)) (chartSlope m (B.state m))=
      m/8+m^2*(∫ t in Ioo (0:ℝ) 1,branchSecond B m t) := by
  have hc := Ioc_subset_Icc_self hm
  have V : IntegrableOn vacuumDensity (Ioo (0:ℝ) 1) :=
    ((show Continuous vacuumDensity by unfold vacuumDensity ang; fun_prop).continuousOn.integrableOn_Icc).mono_set Ioo_subset_Icc_self
  have I : IntegrableOn (branchSecond B m) (Ioo (0:ℝ) 1) :=
    (B.second_continuous hc).integrableOn_Icc.mono_set Ioo_subset_Icc_self
  unfold excessArea
  rw [intervalIntegral.integral_of_le zero_le_one,integral_Ioc_eq_integral_Ioo]
  have H : (∫t in Ioo (0:ℝ) 1,excessDensity m (chartHeight (B.state m)) (chartSlope m (B.state m)) t)=
      ∫t in Ioo (0:ℝ) 1,m*vacuumDensity t+m^2*branchSecond B m t := by
    apply setIntegral_congr_fun measurableSet_Ioo
    intro t ht
    have G := chart_density ht (B.tube m hc t (Ioo_subset_Icc_self ht))
    change (sqrt (gram t (load m t (B.state m t).1) (jetV (t,m,B.state m t)))-1)/t^2=_
    rw [G]
    unfold chartExcess branchSecond
    field_simp [hm.1.ne']; ring
  have Q := vacuumDensity_integral
  rw [intervalIntegral.integral_of_le zero_le_one,integral_Ioc_eq_integral_Ioo] at Q
  rw [H,integral_add (V.const_mul _) (I.const_mul _),integral_const_mul,integral_const_mul,Q]
  ring

/-- Beyond existence this total function has no intended meaning.
Near zero there is a unique physical polar-disk value. -/
def onShellArea (m : ℝ) : ℝ := by
  classical
  exact if h:∃ w:(ℝ→ℝ)×(ℝ→ℝ), Extremal m w.1 w.2 then
    excessArea m h.choose.1 h.choose.2 else 0

theorem onShellArea_eq {m : ℝ} (hm : 0≤m) {u p : ℝ→ℝ} (s : Extremal m u p) :
    onShellArea m=excessArea m u p := by
  classical
  have H : ∃ w:(ℝ→ℝ)×(ℝ→ℝ), Extremal m w.1 w.2 := ⟨(u,p),s⟩
  obtain ⟨ue,pe⟩ := extremal_unique H.choose_spec s hm
  unfold onShellArea; rw [dite_eq_left H]
  apply intervalIntegral.integral_congr_ae
  rw [uIoc_of_le zero_le_one]
  filter_upwards with t ht
  unfold excessDensity
  rw [ue (Ioc_subset_Icc_self ht),pe ht]

theorem onShellArea_second :
    Tendsto (fun m=>(onShellArea m-m/8)/m^2) (𝓝[>] (0:ℝ)) (𝓝 (-1/280)) := by
  obtain ⟨ε,C,⟨B⟩⟩ := actual_small_branch
  apply B.second_integral_limit.congr'
  filter_upwards [B.near] with m hm
  rw [onShellArea_eq hm.1.le (B.extremal m hm.2.1),B.second_exact ⟨hm.1,hm.2.1.2⟩]
  field_simp [hm.1.ne']; ring

theorem onShellArea_first :
    Tendsto (fun m=>onShellArea m/m) (𝓝[>] (0:ℝ)) (𝓝 (1/8)) := by
  have H := (onShellArea_second.mul uv_id).add_const (1/8:ℝ)
  rw [mul_zero,zero_add] at H
  apply H.congr'
  filter_upwards [self_mem_nhdsWithin] with m hm
  have nz : m≠0 := (show 0<m from hm).ne'
  field_simp [nz]; ring

def relativeDeficit (m : ℝ) : ℝ := m/8-onShellArea m

theorem small_relative_entropy :
    Tendsto (fun m=>relativeDeficit m/m^2) (𝓝[>] (0:ℝ)) (𝓝 (1/280)) := by
  have H := onShellArea_second.neg
  rw [show - (-(1:ℝ)/280)=1/280 by ring] at H
  apply H.congr'
  exact Eventually.of_forall fun m=>by unfold relativeDeficit; ring

theorem small_relative_strict : ∀ᶠ m in 𝓝[>] (0:ℝ), 0<relativeDeficit m := by
  have Q := small_relative_entropy.eventually (Ioi_mem_nhds (by norm_num : (0:ℝ)<1/280))
  filter_upwards [Q,self_mem_nhdsWithin] with m hm hp
  exact (div_pos_iff_of_pos_right (sq_pos_of_pos (show 0<m from hp))).mp hm

#print axioms onShellArea_second
#print axioms onShellArea_first
#print axioms small_relative_entropy
end AdS4CFT3.DiskThermal.BlackBrane
