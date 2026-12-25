import AdS4CFT3.HydroElectricRNFiniteKExtremalHomogeneousStaticOptical
import AdS4CFT3.HydroElectricRNFiniteKExtremalAxialEFReflect
import AdS4CFT3.HydroElectricRNFiniteKExtremalTransverseEFEinsteinPhysical
/-!
# Exact full covariant homogeneous static momentum family

The zero-frequency momentum constant is a genuine independent
normal direction at the same external UV electric and metric
sources. With B′=4u²(L+C), the exact extremal solution is
L=(L₀+C)(1−u)−C and B=B₀+4(L₀+C)(u³/3−u⁴/4).
All actual derivative jets and covariant Einstein/Maxwell
components are proven without division by frequency.
-/
noncomputable section
set_option maxHeartbeats 400000
open Real Complex Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.ExtremalAxial
open Polar.ComponentCompat
namespace StaticHomogeneous
open HomogeneousStatic

def value (B L C:ℂ) (u:ℝ):AxialEFComponents:=
  ⟨metric 3 B L C u,0,gauge 3 L C u⟩
def slope (L C:ℂ) (u:ℝ):AxialEFComponents:=
  ⟨metricD 3 L C u,0,opticalD 3 (L+C)⟩
def second (L C:ℂ) (u:ℝ):AxialEFComponents:=
  ⟨metricDD 3 L C u,0,0⟩

theorem actual_static_metric_jets (B L C:ℂ) (u:ℝ) (i j:Fin 4):
    HasDerivAt (fun v=>axialOddMetric (value B L C v) i j)
      (axialOddMetric (slope L C u) i j) u∧
    HasDerivAt (fun v=>axialOddMetric (slope L C v) i j)
      (axialOddMetric (second L C u) i j) u:=by
  constructor
  · fin_cases i <;>fin_cases j <;>simp [axialOddMetric,value,slope] <;>
      first | exact metric_deriv 3 B L C u | exact hasDerivAt_const _ _
  · fin_cases i <;>fin_cases j <;>simp [axialOddMetric,slope,second] <;>
      first | exact metric_second 3 L C u | exact hasDerivAt_const _ _

theorem actual_static_gauge_jets (B L C:ℂ) (u:ℝ) (i:Fin 4):
    HasDerivAt (fun v=>axialOddGauge (value B L C v) i) (axialOddGauge (slope L C u) i) u∧
    HasDerivAt (fun v=>axialOddGauge (slope L C v) i) (axialOddGauge (second L C u) i) u:=by
  constructor
  · fin_cases i <;>simp [axialOddGauge,value,slope] <;>
      first | exact gauge_deriv 3 L C u | exact hasDerivAt_const _ _
  · fin_cases i <;>simp [axialOddGauge,slope,second] <;>exact hasDerivAt_const _ _

theorem actual_static_all_Einstein (B L C:ℂ) {u:ℝ} (U:u∈Ioo 0 1):
    ∀i j:Fin 4,axialOddEinstein (axialEFBackground 0 0 u) 0 0 (value B L C u) (slope L C u) (second L C u) i j=0:=by
  let b:=axialEFBackground 0 0 u
  let e:=value B L C u
  let d:=slope L C u
  let dd:=second L C u
  have a0:b.a≠0:=by change (3:ℂ)≠0;norm_num
  have x0:b.x≠0:=ofReal_ne_zero.mpr U.1.ne'
  obtain ⟨_,_,_,_,BG⟩:=axial_EF_background_identity 0 0 U.1.ne'
  have Y:axialEinsteinUY b 0 0 e d dd=0:=by
    rw [axial_einstein_uy_constraint b 0 0 e d dd BG]
    dsimp [b,e,d,dd,axialEFBackground,value,slope,second]
    have H:=radial_einstein 3 L C U.1.ne'
    linear_combination (norm:=ring) H
  have V:axialEinsteinVY b 0 0 e d dd=0:=by
    have H:=axial_einstein_vy_constraint b 0 0 e d dd BG
    rw [Y,mul_zero,sub_zero] at H
    simpa using H
  have Z:axialEinsteinZY b 0 0 e d=0:=by unfold axialEinsteinZY;ring
  exact axial_odd_all_einstein_zero b 0 0 e d dd a0 x0
    ((axial_einstein_vy_direct b 0 0 e d dd a0 x0).trans V)
    ((axial_einstein_uy_direct b 0 0 e d dd a0 x0).trans Y)
    ((axial_einstein_zy_direct b 0 0 e d dd a0 x0).trans Z)

theorem actual_static_density_current (B L C:ℂ) (u:ℝ):
    axialOddDensity 3 (f 3 u:ℂ) 0 0 (value B L C u) (slope L C u) 1 3= -3*B-L-C:=by
  rw [axial_odd_density_components]
  simp [axialOddDensityMatrix,value,slope]
  have H:=exact_static_current (by norm_num:0≤(3:ℝ)) B L C u
  unfold current at H
  rw [lapse_eq] at H
  norm_num [gamma] at H
  linear_combination (norm:=ring) H

theorem actual_static_all_Maxwell (B L C:ℂ) (u:ℝ) (j:Fin 4):
    HasDerivAt (fun v=>axialOddDensity 3 (f 3 v:ℂ) 0 0 (value B L C v) (slope L C v) 1 j) 0 u:=by
  by_cases H:j=3
  · subst j
    apply (hasDerivAt_const u (-3*B-L-C)).congr_of_eventuallyEq
    filter_upwards [] with v
    exact actual_static_density_current B L C v
  · apply (hasDerivAt_const u (0:ℂ)).congr_of_eventuallyEq
    filter_upwards [] with v
    rw [axial_odd_density_components]
    simp [axialOddDensityMatrix,H]

theorem actual_extremal_static_homogeneous_odd (B L C:ℂ):
    (value B L C 0).vy=B∧(value B L C 0).gaugeY=L∧
    (∀u,∀i j:Fin 4,HasDerivAt (fun v=>axialOddMetric (value B L C v) i j)
      (axialOddMetric (slope L C u) i j) u∧
      HasDerivAt (fun v=>axialOddMetric (slope L C v) i j) (axialOddMetric (second L C u) i j) u)∧
    (∀u,∀i:Fin 4,HasDerivAt (fun v=>axialOddGauge (value B L C v) i)
      (axialOddGauge (slope L C u) i) u∧
      HasDerivAt (fun v=>axialOddGauge (slope L C v) i) (axialOddGauge (second L C u) i) u)∧
    (∀u∈Ioo (0:ℝ) 1,∀i j:Fin 4,axialOddEinstein (axialEFBackground 0 0 u) 0 0
      (value B L C u) (slope L C u) (second L C u) i j=0)∧
    (∀u,∀j:Fin 4,HasDerivAt (fun v=>axialOddDensity 3 (f 3 v:ℂ) 0 0
      (value B L C v) (slope L C v) 1 j) 0 u)∧
    (value B L C 1).vy=B+(L+C)/3∧(value B L C 1).gaugeY= -C∧
    (∀u,axialOddDensity 3 (f 3 u:ℂ) 0 0 (value B L C u) (slope L C u) 1 3= -3*B-L-C):=by
  obtain ⟨g,b⟩:=boundary_sources 3 B L C
  obtain ⟨g1,b1,_⟩:=extremal_horizon B L C
  exact ⟨b,g,actual_static_metric_jets B L C,actual_static_gauge_jets B L C,
    fun u U=>actual_static_all_Einstein B L C U,actual_static_all_Maxwell B L C,
    b1,g1,actual_static_density_current B L C⟩

end StaticHomogeneous
end AdS4CFT3.Planar.Hydro.FiniteKStability.ExtremalAxial
