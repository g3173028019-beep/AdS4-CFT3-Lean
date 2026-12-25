import AdS4CFT3.DiskQESNonradialTwoModeJets
import AdS4CFT3.DiskQESAngularSmoothResponseRim
import AdS4CFT3.DiskQESAngularResponseGlobalTrace

/-!
# Finite physical Jacobi energy of smooth supported harmonic Green responses

At the UV rim the actual height is O(t³) and slope O(t²), so the
weighted radial and angular Jacobi densities both tend to zero.
At the axis the true normalized response is the regular branch
times a continuous Green coefficient; the branch energy is
proportional to (1-t)^(n-1). For n>1 it vanishes. Thus the actual
weighted energy extends continuously across both endpoints and
is integrable, not an independent regularity premise.
-/
noncomputable section
open Real Filter Set MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.DiskQES.Angular
open Renyi.Disk

def responseEnergy (n : ℝ) (j : ℝ→ℝ) (t : ℝ) :=
  p t*(responseSlope n j t)^2+n^2*w t*(response n j t)^2

theorem response_energy_nonneg (n : ℝ) (j : ℝ→ℝ) {t : ℝ} (T : t∈Ioo (0:ℝ) 1):
    0≤responseEnergy n j t := by
  have P:0≤p t:=div_nonneg (gap T.1.le T.2).le (sq_nonneg _)
  have W:0≤w t:=one_div_nonneg.mpr (mul_nonneg (sq_nonneg _) (gap T.1.le T.2).le)
  unfold responseEnergy;positivity

theorem response_energy_rim_limit {n : ℝ} (N : 1<n) {j : ℝ→ℝ} (S : InteriorSource j):
    Tendsto (responseEnergy n j) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  have V:=response_slope_rim_asymptotic N S
  have H:=exact_response_cubic_rim N S
  have X:Tendsto (fun t:ℝ=>t) (𝓝[>] (0:ℝ)) (𝓝 0):=tendsto_id.mono_left nhdsWithin_le_nhds
  have C:Continuous (fun t:ℝ=>1-t^2):=by fun_prop
  have G:=C.continuousAt.continuousWithinAt.tendsto (x:=(0:ℝ)) (s:=Ioi (0:ℝ))
  norm_num at G
  have A:=((G.mul (X.pow 2)).mul (V.pow 2))
  norm_num at A
  have B:=(((X.pow 4).mul (H.pow 2)).div G one_ne_zero).const_mul (n^2)
  norm_num at B
  have L:=A.add B;rw [zero_add] at L
  apply L.congr'
  filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ)<1 by norm_num)] with t T
  change (1-t^2)*t^2*(responseSlope n j t/t^2)^2+
    n^2*(t^4*(response n j t/t^3)^2/(1-t^2))=responseEnergy n j t
  unfold responseEnergy p w
  field_simp [T.1.ne',(gap T.1.le T.2).ne'] <;>ring

def axisBranchEnergy (n t : ℝ) := p t*(vel n t)^2+n^2*w t*(U n t)^2

theorem axis_factor_identity {n t : ℝ} (T : t∈Ioo (0:ℝ) 1):
    (B n t)^2/(1-t^2)=(1-t)^(n-1)/(1+t)^(n+1) := by
  have A:0<1-t:=sub_pos.mpr T.2
  have C:0<1+t:=by linarith only [T.1]
  unfold B ratio
  rw [←rpow_two,←rpow_mul (div_nonneg A.le C.le),show n/2*(2:ℝ)=n by ring,
    div_rpow A.le C.le]
  rw [show 1-t^2=(1-t)*(1+t) by ring,
    rpow_sub_one A.ne' n,rpow_add_one C.ne' n]
  field_simp [(rpow_pos_of_pos C n).ne',A.ne',C.ne'] <;>ring

theorem axis_factor_vanishes {n : ℝ} (N : 1<n):
    Tendsto (fun t:ℝ=>(B n t)^2/(1-t^2)) (𝓝[<] (1:ℝ)) (𝓝 0) := by
  have C:ContinuousAt (fun t:ℝ=>(1-t)^(n-1)/(1+t)^(n+1)) 1 := by
    apply (continuousAt_const.sub continuousAt_id).rpow_const (Or.inr (by linarith only [N])) |>.div
      ((continuousAt_const.add continuousAt_id).rpow_const (Or.inl (by norm_num)))
    norm_num;exact (rpow_pos_of_pos (by norm_num) _).ne'
  have E : ((1:ℝ)-1)^(n-1)/(1+1)^(n+1)=0:=by rw [sub_self,zero_rpow (by linarith only [N]),zero_div]
  have H:=C.continuousWithinAt.tendsto (s:=Iio (1:ℝ))
  rw [E] at H
  apply H.congr'
  filter_upwards [Ioo_mem_nhdsLT (show (0:ℝ)<1 by norm_num)] with t T
  exact (axis_factor_identity T).symm

theorem regular_branch_energy_formula {n t : ℝ} (T : t∈Ioo (0:ℝ) 1):
    axisBranchEnergy n t=
      n^2*((n+t)^2+(1+n*t)^2/t^2)*((B n t)^2/(1-t^2)) := by
  unfold axisBranchEnergy p w vel U
  field_simp [T.1.ne',(gap T.1.le T.2).ne'] <;>ring

theorem axis_branch_energy_limit {n : ℝ} (N : 1<n):
    Tendsto (axisBranchEnergy n) (𝓝[<] (1:ℝ)) (𝓝 0) := by
  have C:ContinuousAt (fun t:ℝ=>n^2*((n+t)^2+(1+n*t)^2/t^2)) 1:=by fun_prop (disch:=norm_num)
  have D:=C.continuousWithinAt.tendsto (s:=Iio (1:ℝ))
  have H:=D.mul (axis_factor_vanishes N)
  rw [mul_zero] at H
  apply H.congr'
  filter_upwards [Ioo_mem_nhdsLT (show (0:ℝ)<1 by norm_num)] with t T
  exact (regular_branch_energy_formula T).symm

theorem response_energy_axis_limit {n : ℝ} (N : 1<n) {j : ℝ→ℝ} (S : InteriorSource j):
    Tendsto (responseEnergy n j) (𝓝[<] (1:ℝ)) (𝓝 0) := by
  have C:=(coef_deriv n S 1).1.continuousAt.continuousWithinAt.tendsto (s:=Iio (1:ℝ))
  have H:=(axis_branch_energy_limit N).mul (C.pow 2);rw [zero_mul] at H
  apply H.congr'
  filter_upwards [(to_axis_zero_eventually n S).filter_mono nhdsWithin_le_nhds] with t T
  unfold responseEnergy responseSlope response axisBranchEnergy
  rw [T,mul_zero,sub_zero,mul_zero,sub_zero]
  ring

theorem response_energy_continuous_closed {n : ℝ} (N : 1<n) {j : ℝ→ℝ} (S : InteriorSource j):
    ContinuousOn (responseEnergy n j) (Icc (0:ℝ) 1) := by
  intro t T
  rcases T.1.lt_or_eq with A|rfl
  · rcases T.2.lt_or_eq with B|rfl
    · have X:t∈Ioo (0:ℝ) 1:=⟨A,B⟩
      have R : ContinuousAt (response n j) t:=(response_deriv n S X).continuousAt
      have D : ContinuousAt (responseSlope n j) t:=by
        have C := (response_radial_C2 N S t X).2.continuousAt
        apply C.congr_of_eventuallyEq
        filter_upwards [Ioo_mem_nhds A B] with x X using (response_deriv n S X).deriv.symm
      have U : ContinuousAt (fun t:ℝ=>t^2) t:=continuousAt_id.pow 2
      have V : ContinuousAt (fun t:ℝ=>1-t^2) t:=continuousAt_const.sub U
      have Cp : ContinuousAt p t:=V.div U (pow_ne_zero _ A.ne')
      have NZ : t^2*(1-t^2)≠0:=mul_ne_zero (pow_ne_zero 2 A.ne') (gap A.le B).ne'
      have Cw : ContinuousAt w t:=continuousAt_const.div (U.mul V) NZ
      exact ((Cp.mul (D.pow 2)).add ((Cw.const_mul (n^2)).mul (R.pow 2))).continuousWithinAt
    · apply ContinuousWithinAt.mono _ (show Icc (0:ℝ) 1⊆Iic 1 from fun _ X=>X.2)
      apply continuousWithinAt_Iio_iff_Iic.mp
      change Tendsto _ _ (𝓝 (responseEnergy n j 1))
      have E:responseEnergy n j 1=0:=by unfold responseEnergy p w;norm_num
      rw [E];exact response_energy_axis_limit N S
  · apply ContinuousWithinAt.mono _ (show Icc (0:ℝ) 1⊆Ici 0 from fun _ X=>X.1)
    apply continuousWithinAt_Ioi_iff_Ici.mp
    change Tendsto _ _ (𝓝 (responseEnergy n j 0))
    have E:responseEnergy n j 0=0:=by unfold responseEnergy p w;norm_num
    rw [E];exact response_energy_rim_limit N S

theorem actual_response_energy_integrable {n : ℝ} (N : 1<n) {j : ℝ→ℝ} (S : InteriorSource j):
    IntervalIntegrable (responseEnergy n j) volume 0 1 :=
  (response_energy_continuous_closed N S).intervalIntegrable_of_Icc zero_le_one

#print axioms actual_response_energy_integrable
end AdS4CFT3.DiskQES.Angular
