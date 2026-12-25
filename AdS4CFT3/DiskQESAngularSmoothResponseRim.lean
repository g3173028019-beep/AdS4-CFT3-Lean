import AdS4CFT3.DiskQESAngularWeakSmoothSource
import Mathlib.Analysis.Calculus.LHopital

/-!
# True cubic UV anchoring of arbitrary smooth harmonic Green responses

The finite unit-normalized radial current at the physical rim
implies u'(t)/t²→−∫U_n(s)j(s)ds. By the actual anchor and
one-sided L'Hôpital theorem, u(t)/t³→−(∫U_n j)/3. This is
the real asymptotic Green-response height, and proves the
O(t²) rim trace required for the physical spatial z-cutoff
without assuming it as a property of an arbitrary regular graph.
-/
noncomputable section
open Real Filter Set MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.DiskQES.Angular
open Renyi.Disk

theorem response_slope_rim_asymptotic {n : ℝ} (N : 1<n) {j : ℝ→ℝ} (S : InteriorSource j):
    Tendsto (fun t:ℝ=>responseSlope n j t/t^2) (𝓝[>] (0:ℝ)) (𝓝 (-toAxis n j 0)) := by
  have C:Continuous (fun t:ℝ=>1-t^2):=by fun_prop
  have D:=C.continuousAt.continuousWithinAt.tendsto (x:=(0:ℝ)) (s:=Ioi (0:ℝ))
  norm_num at D
  have L:=(response_flux_rim N S).div D one_ne_zero;rw [div_one] at L
  apply L.congr'
  filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ)<1 by norm_num)] with t T
  have E:=response_current n S T
  rw [(response_deriv n S T).deriv] at E
  change responseFlux n j t/(1-t^2)=responseSlope n j t/t^2
  rw [←E]
  unfold p
  have A:1-t^2≠0:=(gap T.1.le T.2).ne'
  field_simp [T.1.ne',A] <;>ring

theorem exact_response_cubic_rim {n : ℝ} (N : 1<n) {j : ℝ→ℝ} (S : InteriorSource j):
    Tendsto (fun t:ℝ=>response n j t/t^3) (𝓝[>] (0:ℝ)) (𝓝 (-toAxis n j 0/3)) := by
  have H:=(response_slope_rim_asymptotic N S).div_const 3
  have V:Tendsto (fun t:ℝ=>responseSlope n j t/(3*t^2)) (𝓝[>] (0:ℝ)) (𝓝 (-toAxis n j 0/3)):=by
    apply H.congr
    intro t
    ring
  have G:Continuous (fun t:ℝ=>t^3):=by fun_prop
  have G0:=G.continuousAt.continuousWithinAt.tendsto (x:=(0:ℝ)) (s:=Ioi (0:ℝ))
  norm_num at G0
  apply HasDerivAt.lhopital_zero_right_on_Ioo (b:=1) (by norm_num)
    (fun t T=>response_deriv n S T) _ _ (physical_anchors N S).1 G0 V
  · intro t T
    convert (hasDerivAt_id' t).fun_pow 3 using 1 <;>norm_num
  · intro t T;exact mul_ne_zero (by norm_num) (pow_ne_zero _ T.1.ne')

theorem response_small_rim_bound {n : ℝ} (N : 1<n) {j : ℝ→ℝ} (S : InteriorSource j):
    ∃b>0,∃C≥0,∀t∈Ioo (0:ℝ) b,|response n j t|≤C*t^3 := by
  have H:=(exact_response_cubic_rim N S).norm
  have V:=H.eventually_lt_const (show ‖-toAxis n j 0/3‖<‖-toAxis n j 0/3‖+1 by linarith)
  obtain ⟨b,B,J⟩:=mem_nhdsGT_iff_exists_Ioo_subset.mp V
  refine ⟨b,B,‖-toAxis n j 0/3‖+1,by positivity,?_⟩
  intro t T
  have E:=J T
  change ‖response n j t/t^3‖<‖-toAxis n j 0/3‖+1 at E
  rw [norm_div,Real.norm_of_nonneg (pow_nonneg T.1.le _),Real.norm_eq_abs] at E
  exact ((div_lt_iff₀ (pow_pos T.1 _)).mp E).le

#print axioms exact_response_cubic_rim
end AdS4CFT3.DiskQES.Angular
