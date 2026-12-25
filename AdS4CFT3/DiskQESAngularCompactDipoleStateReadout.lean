import AdS4CFT3.DiskQESAngularCompactDipoleQESExample

/-!
# The exact manufactured dipole state source is genuinely nonuniform
In the plateau collar at physical depth t=1/2 the
radial derivative of the actual compact bump graph
vanishes, so the genuine radial current divergence is
zero there. At the two angular extrema 0 and π the
nonlinear Gram root is exactly one and the angular
current divergence is respectively −(16/3)α and
+(16/3)α. Therefore the actual affine state source
F=div J/ε takes these two different physical chart
representative values for α≠0, in the exact nonlinear
full-periodic QES example.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology
namespace AdS4CFT3.DiskQES.Angular
open Harmonic AnnularRT

theorem compact_dipole_radial_plateau_zero {α t φ : ℝ}
    (T : t∈Metric.ball (1/2:ℝ) compactDipoleBump.rIn):
    graphRadial (compactChartGraph (compactDipoleChart α)) t φ=0 := by
  have E:(fun s=>compactChartGraph (compactDipoleChart α) s φ)=ᶠ[𝓝 t] fun _=>α*cos φ:=by
    filter_upwards [compactDipoleBump.eventuallyEq_one_of_mem_ball T] with s S
    change compactDipoleBump s=1 at S
    unfold compactChartGraph compactDipoleChart
    rw [S,mul_one]
  unfold graphRadial
  rw [E.deriv_eq,deriv_const]

theorem compact_dipole_radial_current_plateau_zero {α t φ : ℝ}
    (T : t∈Metric.ball (1/2:ℝ) compactDipoleBump.rIn):
    smoothCompactRadialCurrent (compactDipoleChart α) t φ=0 := by
  have E:=compact_dipole_radial_plateau_zero (α:=α) (φ:=φ) T
  rw [compact_chart_radial_eq (compact_dipole_chart_contDiff α)] at E
  unfold smoothCompactRadialCurrent smoothCompactRadialMomentum
  rw [E]
  by_cases X:t∈Ioo (0:ℝ) 1
  · rw [if_pos X]
    unfold radialMomentum
    simp
  · rw [if_neg X]

theorem compact_dipole_radial_div_center_zero (α φ : ℝ):
    compactCurrentRadialDiv (smoothCompactRadialCurrent (compactDipoleChart α)) (1/2,φ)=0 := by
  have E:(fun t=>smoothCompactRadialCurrent (compactDipoleChart α) t φ)=ᶠ[𝓝 (1/2:ℝ)] fun _=>0:=by
    filter_upwards [Metric.ball_mem_nhds (1/2:ℝ) compactDipoleBump.rIn_pos] with t T
    exact compact_dipole_radial_current_plateau_zero T
  unfold compactCurrentRadialDiv
  rw [E.deriv_eq,deriv_const]

theorem compact_dipole_angular_derivative_center (α φ : ℝ):
    graphAngular (compactChartGraph (compactDipoleChart α)) (1/2) φ= -α*sin φ := by
  have E:compactChartGraph (compactDipoleChart α) (1/2)=fun s=>α*cos s:=by
    funext s
    unfold compactChartGraph compactDipoleChart
    rw [compact_dipole_chart_center_bump_one,mul_one]
  unfold graphAngular
  rw [E]
  exact ((hasDerivAt_cos φ).const_mul α).deriv.trans (by ring)

theorem compact_dipole_angular_current_center (α φ : ℝ):
    smoothCompactAngularCurrent (compactDipoleChart α) (1/2) φ=
      (16/3:ℝ)*(-α*sin φ)/sqrt (1+(4/3:ℝ)*α^2*(sin φ)^2) := by
  have X:(1/2:ℝ)∈Ioo (0:ℝ) 1:=by norm_num
  have T:(1/2:ℝ)∈Metric.ball (1/2:ℝ) compactDipoleBump.rIn:=
    Metric.mem_ball_self compactDipoleBump.rIn_pos
  unfold smoothCompactAngularCurrent smoothCompactAngularMomentum
  rw [if_pos X,←compact_chart_radial_eq (compact_dipole_chart_contDiff α),
    ←compact_chart_angular_eq (compact_dipole_chart_contDiff α),
    compact_dipole_radial_plateau_zero T,compact_dipole_angular_derivative_center]
  unfold angularMomentum gramRoot K angularWeight ang
  norm_num
  congr 1 <;>ring

theorem compact_dipole_angular_div_center_extremum (α φ : ℝ) (Z : sin φ=0):
    compactCurrentAngularDiv (smoothCompactAngularCurrent (compactDipoleChart α)) (1/2,φ)=
      -(16/3:ℝ)*α*cos φ := by
  have N:=((hasDerivAt_sin φ).const_mul (-(16/3:ℝ)*α))
  have D:=((((hasDerivAt_sin φ).pow 2).const_mul ((4/3:ℝ)*α^2)).const_add 1)
  have P:0<1+(4/3:ℝ)*α^2*(sin φ)^2:=by rw [Z];norm_num
  have Q:=D.sqrt P.ne'
  have L:=N.div Q (sqrt_pos.mpr P).ne'
  have E:(fun t=> smoothCompactAngularCurrent (compactDipoleChart α) (1/2) t)=
      fun t=> (-(16/3:ℝ)*α*sin t)/sqrt (1+(4/3:ℝ)*α^2*(sin t)^2):=by
    funext t
    rw [compact_dipole_angular_current_center]
    ring
  unfold compactCurrentAngularDiv
  change deriv (fun t=>smoothCompactAngularCurrent (compactDipoleChart α) (1/2) t) φ=_
  rw [E]
  change HasDerivAt (fun t:ℝ=>(-(16/3:ℝ)*α*sin t)/sqrt (1+(4/3:ℝ)*α^2*(sin t)^2)) _ φ at L
  rw [L.deriv]
  simp only [Pi.pow_apply,Z]
  norm_num

theorem actual_compact_dipole_source_center_zero_angle (α eps : ℝ):
    compatibleNonradialFluxSource eps
      (smoothCompactRadialCurrent (compactDipoleChart α)) (smoothCompactAngularCurrent (compactDipoleChart α)) (1/2,0)=
      -(16/3:ℝ)*α/eps := by
  unfold compatibleNonradialFluxSource
  rw [compact_dipole_radial_div_center_zero,compact_dipole_angular_div_center_extremum α 0 sin_zero,zero_add,cos_zero,mul_one]

theorem actual_compact_dipole_source_center_pi_angle (α eps : ℝ):
    compatibleNonradialFluxSource eps
      (smoothCompactRadialCurrent (compactDipoleChart α)) (smoothCompactAngularCurrent (compactDipoleChart α)) (1/2,π)=
      (16/3:ℝ)*α/eps := by
  unfold compatibleNonradialFluxSource
  rw [compact_dipole_radial_div_center_zero,compact_dipole_angular_div_center_extremum α π sin_pi,zero_add,cos_pi]
  ring

theorem actual_compact_dipole_source_is_nonuniform {α eps : ℝ} (A : α≠0) (E : eps≠0):
    compatibleNonradialFluxSource eps
      (smoothCompactRadialCurrent (compactDipoleChart α)) (smoothCompactAngularCurrent (compactDipoleChart α)) (1/2,0)≠
    compatibleNonradialFluxSource eps
      (smoothCompactRadialCurrent (compactDipoleChart α)) (smoothCompactAngularCurrent (compactDipoleChart α)) (1/2,π) := by
  rw [actual_compact_dipole_source_center_zero_angle,actual_compact_dipole_source_center_pi_angle]
  intro Q
  apply A
  field_simp [E] at Q
  linarith only [Q]

#print axioms actual_compact_dipole_source_is_nonuniform
end AdS4CFT3.DiskQES.Angular
