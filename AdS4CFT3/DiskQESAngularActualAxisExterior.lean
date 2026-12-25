import AdS4CFT3.DiskQESAngularCubicAxisCancellation

/-!
# The actual supported Green response in its regular axial exterior

The compact support of the leading physical entropy force forces
the axis-side Green coefficient to vanish close to the axis, and
the rim-side coefficient to become the full integral. The genuine
response and slope are therefore one common multiple of U_n and
vel_n on a neighborhood of the axis. The exact nonlinear third
harmonic cancellation applies to the actual generated source
on that region, not only an abstract regular mode.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.DiskQES.Angular
open Renyi.Disk Harmonic

def exteriorAmplitude (n : ℝ) (j : ℝ→ℝ) := -fromRim n j 1

theorem exterior_rim_coefficient_constant (n : ℝ) {j : ℝ→ℝ} (S : InteriorSource j):
    ∀ᶠ t in 𝓝[<] (1:ℝ),fromRim n j t=fromRim n j 1 := by
  have H := tail_integral_zero (a:=1) (fun h=>(lt_irrefl (1:ℝ)) (S.support h).2) (anchorMode n)
  have A := (integrands_cont n S).1
  filter_upwards [H.filter_mono nhdsWithin_le_nhds] with t T
  unfold fromRim
  have E:=intervalIntegral.integral_add_adjacent_intervals (A.intervalIntegrable (μ:=volume) 0 t) (A.intervalIntegrable (μ:=volume) t 1)
  rw [T,add_zero] at E
  exact E

theorem actual_axis_exterior (n : ℝ) {j : ℝ→ℝ} (S : InteriorSource j):
    ∀ᶠ t in 𝓝[<] (1:ℝ),
      response n j t=exteriorAmplitude n j*U n t ∧
      responseSlope n j t=exteriorAmplitude n j*vel n t := by
  filter_upwards [exterior_rim_coefficient_constant n S,
    (to_axis_zero_eventually n S).filter_mono nhdsWithin_le_nhds] with t C Z
  unfold response responseSlope exteriorAmplitude
  rw [C,Z,mul_zero,sub_zero,mul_zero,sub_zero]
  constructor <;>ring

theorem actual_axis_third_source (n : ℝ) {j : ℝ→ℝ} (S : InteriorSource j):
    ∀ᶠ t in 𝓝[<] (1:ℝ),
      sourceThree n (response n j) (responseSlope n j) t=
        -(exteriorAmplitude n j^3*n^3/8)*(axisF' n t+3*n*axisPoly n t/t^2)*(B n t)^3 := by
  obtain ⟨a,A,H⟩:=mem_nhdsLT_iff_exists_Ioo_subset.mp (actual_axis_exterior n S)
  filter_upwards [Ioo_mem_nhdsLT (show max 0 a<1 from max_lt zero_lt_one A)] with t T
  have V:t∈Ioo (0:ℝ) 1:=⟨(le_max_left _ _).trans_lt T.1,T.2⟩
  have W:t∈Ioo a 1:=⟨(le_max_right _ _).trans_lt T.1,T.2⟩
  have E:deriv (radThree n (response n j) (responseSlope n j)) t=
      deriv (radThree n (fun x=>exteriorAmplitude n j*U n x) (fun x=>exteriorAmplitude n j*vel n x)) t := by
    apply Filter.EventuallyEq.deriv_eq
    filter_upwards [Ioo_mem_nhds W.1 W.2] with x X
    obtain ⟨A,B⟩:=H X
    unfold radThree modeRadialEnergy modeAngularEnergy
    rw [A,B]
  have F:angThree n (response n j) (responseSlope n j) t=
      angThree n (fun x=>exteriorAmplitude n j*U n x) (fun x=>exteriorAmplitude n j*vel n x) t:=by
    obtain ⟨A,B⟩:=H W
    unfold angThree modeRadialEnergy modeAngularEnergy;rw [A,B]
  unfold sourceThree
  rw [E,F]
  exact regular_third_source_exact n (exteriorAmplitude n j) V

#print axioms actual_axis_third_source
end AdS4CFT3.DiskQES.Angular
