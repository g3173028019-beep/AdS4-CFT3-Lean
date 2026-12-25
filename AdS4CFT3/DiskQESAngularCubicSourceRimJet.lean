import AdS4CFT3.DiskQESAngularSmoothResponseEnergy

/-!
# The true second radial jet of the supported Green response at the rim

For a compact-interior source the exact equation relates the
actual derivative of the radial slope to the regular current.
With u′/t²→v₀ and u/t³→v₀/3, it follows that u″/t→2v₀.
This is the derivative-level asymptotic needed to control the
generated nonlinear cubic source even outside the original support.
-/
noncomputable section
open Real Filter Set
open scoped Topology
namespace AdS4CFT3.DiskQES.Angular
open Renyi.Disk

theorem jacobi_radial_weight_d {t : ℝ} (T : t∈Ioo (0:ℝ) 1):
    HasDerivAt p (-2/t^3) t := by
  have H:=((hasDerivAt_const t (1:ℝ)).fun_div ((hasDerivAt_id' t).fun_pow 2) (pow_ne_zero _ T.1.ne')).sub_const 1
  have E : ∀ᶠ x in 𝓝 t,(1/x^2-1)=p x := by
    filter_upwards [Ioi_mem_nhds T.1] with x (X:0<x)
    unfold p;field_simp [X.ne'] <;>ring
  apply (H.congr_deriv (by field_simp [T.1.ne'] <;>ring)).congr_of_eventuallyEq
  filter_upwards [E] with x X using X.symm

theorem response_slope_actual_diff {n : ℝ} (N : 1<n) {j : ℝ→ℝ} (S : InteriorSource j)
    {t : ℝ} (T : t∈Ioo (0:ℝ) 1):
    DifferentiableAt ℝ (responseSlope n j) t := by
  apply (response_radial_C2 N S t T).2.congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds T.1 T.2] with x X using (response_deriv n S X).deriv.symm

theorem response_slope_second_jet {n : ℝ} (N : 1<n) {j : ℝ→ℝ} (S : InteriorSource j)
    {t : ℝ} (T : t∈Ioo (0:ℝ) 1):
    deriv (responseSlope n j) t/t=
      (n^2*(response n j t/t^3)*t^2/(1-t^2)+t*j t+2*(responseSlope n j t/t^2))/(1-t^2) := by
  have J:=response_equation N S T
  have JD : HasDerivAt (fun x=>p x*responseSlope n j x) (n^2*w t*response n j t+j t) t := by
    apply J.congr_of_eventuallyEq
    filter_upwards [Ioo_mem_nhds T.1 T.2] with x X
    rw [(response_deriv n S X).deriv]
  have H:=((jacobi_radial_weight_d T).fun_mul (response_slope_actual_diff N S T).hasDerivAt).unique JD
  unfold p w at H
  have E : 0<1-t^2:=gap T.1.le T.2
  field_simp [T.1.ne',E.ne'] at H ⊢
  linear_combination H

theorem actual_second_slope_rim {n : ℝ} (N : 1<n) {j : ℝ→ℝ} (S : InteriorSource j):
    Tendsto (fun t:ℝ=>deriv (responseSlope n j) t/t) (𝓝[>] (0:ℝ)) (𝓝 (-2*toAxis n j 0)) := by
  have V:=response_slope_rim_asymptotic N S
  have U:=exact_response_cubic_rim N S
  have X:Tendsto (fun t:ℝ=>t) (𝓝[>] (0:ℝ)) (𝓝 0):=tendsto_id.mono_left nhdsWithin_le_nhds
  have C:Continuous (fun t:ℝ=>1-t^2):=by fun_prop
  have G:=C.continuousAt.continuousWithinAt.tendsto (x:=(0:ℝ)) (s:=Ioi (0:ℝ))
  norm_num at G
  have A:=((U.const_mul (n^2)).mul (X.pow 2)).div G one_ne_zero
  norm_num at A
  have B:=X.mul (S.continuous.continuousAt.continuousWithinAt.tendsto (x:=0) (s:=Ioi (0:ℝ)))
  rw [zero_mul] at B
  have R:=((A.add B).add (V.const_mul 2)).div G one_ne_zero
  norm_num at R
  rw [show -(2*toAxis n j 0)= -2*toAxis n j 0 by ring] at R
  apply R.congr'
  filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ)<1 by norm_num)] with t T
  exact (response_slope_second_jet N S T).symm

#print axioms actual_second_slope_rim
end AdS4CFT3.DiskQES.Angular
