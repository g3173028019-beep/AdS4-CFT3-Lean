import AdS4CFT3.HydroElectricRNFiniteKPolarActualUVMetric
import AdS4CFT3.HydroElectricRNFiniteKPolarFullLimits
/-!
# Analyticity and limiting absorption of the actual raw normal readout

The physical normal coefficients just proved from the actual
global original radial solution differ from the previously used
printed Ward convention by explicit local source contacts only.
We reuse the true analytic master density curve and all six
printed normal component analytic/continuity results, rather than
reconstruct arbitrary frequency functions or assume analyticity
of the newly derived component fields.
-/
noncomputable section
open Complex Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.Polar

def PhysicalFamily.rawNormalCurve (F:PhysicalFamily) (M:MetricSources)
    (A:ElectricSources) (s:ℂ):NormalCoefficients:=
  rawWardReadout F.a F.μ F.q (F.w s) M A
    (F.normalCurve M A s).tt (F.normalCurve M A s).a_t

theorem PhysicalFamily.actual_raw_normal_curve (F:PhysicalFamily) {s:ℂ}
    (S:s∈closedRight) (M:MetricSources) (A:ElectricSources):
    F.rawNormalCurve M A s=F.rawNormal S M A:=by
  unfold PhysicalFamily.rawNormalCurve PhysicalFamily.rawNormal
  rw [F.actual_normal_curve S M A]

def PhysicalFamily.rawContact (F:PhysicalFamily) (M:MetricSources)
    (A:ElectricSources) (i:NormalIndex) (s:ℂ):ℂ:=
  let pressure:=4*((F.a:ℂ)-(F.a:ℂ)/(F.μ:ℂ))/(3*(F.q:ℂ))*
      ((F.q:ℂ)*A.atSource+F.w s*A.axSource)
  match i with
  | .energy=>0
  | .energyFlux=>0
  | .density=>0
  | .transversePressure=>pressure
  | .longitudinalPressure=> -pressure
  | .longitudinalCurrent=>((F.μ:ℂ)-1)*(M.tx+F.w s/(2*(F.q:ℂ))*(M.xx+M.yy-M.tt))

/-- The physical raw response differs from the printed
normal-coordinate response only by a frequency-polynomial source
contact, at every complex frequency (no denominator in s). -/
theorem PhysicalFamily.raw_contact_exact (F:PhysicalFamily) (M:MetricSources)
    (A:ElectricSources) (i:NormalIndex) (s:ℂ):
    (F.rawNormalCurve M A s).component i=(F.normalCurve M A s).component i+
      F.rawContact M A i s:=by
  have H:=raw_printed_contact F.a F.μ F.q (F.w s) M A
    (F.normalCurve M A s).tt (F.normalCurve M A s).a_t
  have R:wardReadout F.a F.q (F.w s) M A
      (F.normalCurve M A s).tt (F.normalCurve M A s).a_t=F.normalCurve M A s:=by
    unfold PhysicalFamily.normalCurve
    rfl
  dsimp only at H
  rw [R] at H
  obtain ⟨E,J,X,A₁,Y,XX⟩:=H
  cases i
  · change (F.rawNormalCurve M A s).tt=(F.normalCurve M A s).tt+0
    unfold PhysicalFamily.rawNormalCurve
    simpa only [add_zero] using E
  · change (F.rawNormalCurve M A s).tx=(F.normalCurve M A s).tx+0
    unfold PhysicalFamily.rawNormalCurve
    simpa only [add_zero] using X
  · change (F.rawNormalCurve M A s).xx=(F.normalCurve M A s).xx+
      F.rawContact M A .longitudinalPressure s
    rw [←sub_eq_iff_eq_add']
    unfold PhysicalFamily.rawContact PhysicalFamily.rawNormalCurve
    dsimp only
    rw [XX,Y]
  · change (F.rawNormalCurve M A s).yy=(F.normalCurve M A s).yy+
      F.rawContact M A .transversePressure s
    unfold PhysicalFamily.rawContact PhysicalFamily.rawNormalCurve
    dsimp only
    linear_combination Y
  · change (F.rawNormalCurve M A s).a_t=(F.normalCurve M A s).a_t+0
    unfold PhysicalFamily.rawNormalCurve
    simpa only [add_zero] using J
  · change (F.rawNormalCurve M A s).a_x=(F.normalCurve M A s).a_x+
      F.rawContact M A .longitudinalCurrent s
    unfold PhysicalFamily.rawContact PhysicalFamily.rawNormalCurve
    dsimp only
    linear_combination A₁

theorem PhysicalFamily.raw_contact_diff (F:PhysicalFamily) (M:MetricSources)
    (A:ElectricSources) (i:NormalIndex):
    Differentiable ℂ (F.rawContact M A i):=by
  have W:=F.w_diff
  have P:Differentiable ℂ (fun s:ℂ=>4*((F.a:ℂ)-(F.a:ℂ)/(F.μ:ℂ))/(3*(F.q:ℂ))*
      ((F.q:ℂ)*A.atSource+F.w s*A.axSource)):=
    ((W.mul_const _).const_add _).const_mul _
  have J:Differentiable ℂ (fun s:ℂ=>((F.μ:ℂ)-1)*
      (M.tx+F.w s/(2*(F.q:ℂ))*(M.xx+M.yy-M.tt))):=
    (((W.div_const _).mul_const _).const_add _).const_mul _
  cases i
  · exact differentiable_const _
  · exact differentiable_const _
  · exact P.neg
  · exact P
  · exact differentiable_const _
  · exact J

theorem PhysicalFamily.actual_raw_component_hol (F:PhysicalFamily) (M:MetricSources)
    (A:ElectricSources) (i:NormalIndex):
    DifferentiableOn ℂ (fun s=>(F.rawNormalCurve M A s).component i) openRight:=by
  exact ((F.component_hol M A i).add (F.raw_contact_diff M A i).differentiableOn).congr
    (fun s _=>F.raw_contact_exact M A i s)

theorem PhysicalFamily.actual_raw_component_closed (F:PhysicalFamily) (M:MetricSources)
    (A:ElectricSources) (i:NormalIndex):
    ContinuousOn (fun s=>(F.rawNormalCurve M A s).component i) closedRight:=by
  exact ((F.component_closed M A i).add (F.raw_contact_diff M A i).continuous.continuousOn).congr
    (fun s _=>F.raw_contact_exact M A i s)

/-- Each of the six raw normal coefficients has the genuine
boundary limit from damped retarded response at every real
frequency, including the static point. The limit on the RHS is
the readout proved directly from the true undamped original fields. -/
theorem PhysicalFamily.actual_raw_limiting_absorption (F:PhysicalFamily)
    (M:MetricSources) (A:ElectricSources) (ω:ℝ) (i:NormalIndex):
    Tendsto (fun ε:ℝ=>(F.rawNormalCurve M A (realAxis ω+(ε:ℂ))).component i) (𝓝[>](0:ℝ))
      (𝓝 ((F.rawNormal (realAxis_mem ω) M A).component i)):=by
  rw [←F.actual_raw_normal_curve (realAxis_mem ω) M A]
  exact ((F.actual_raw_component_closed M A i) _ (realAxis_mem ω)).tendsto.comp (approach_axis ω)

/-- Static raw current has precisely the μ contact needed
to cancel the metric contribution in the covariant current. -/
theorem PhysicalFamily.raw_static_current (F:PhysicalFamily) (M:MetricSources) (A:ElectricSources):
    (F.rawNormal (s:=0) (show (0:ℂ)∈closedRight by simp [closedRight]) M A).a_x=(F.μ:ℂ)*M.tx:=by
  unfold PhysicalFamily.rawNormal rawWardReadout rawSpatialCurrent PhysicalFamily.w
  simp

end AdS4CFT3.Planar.Hydro.FiniteKStability.Polar
