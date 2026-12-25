import AdS4CFT3.HydroElectricRNFiniteKPolarFullAnalytic
/-!
# Full electric RN longitudinal normal-coefficient limiting absorption

The true six-component normal response is continuous on the
closed causal domain for arbitrary fixed physical sources.
Taking the damping parameter to zero at every real Fourier
frequency therefore converges to the actual undamped solution
of the full UV source graph, at zero frequency as well.
-/
noncomputable section
open Complex Real Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.Polar

inductive NormalIndex
  | energy | energyFlux | longitudinalPressure | transversePressure | density | longitudinalCurrent
  deriving DecidableEq

def NormalCoefficients.component (P:NormalCoefficients):NormalIndex→ℂ
  | .energy=>P.tt
  | .energyFlux=>P.tx
  | .longitudinalPressure=>P.xx
  | .transversePressure=>P.yy
  | .density=>P.a_t
  | .longitudinalCurrent=>P.a_x

theorem PhysicalFamily.component_hol (F:PhysicalFamily) (M:MetricSources) (A:ElectricSources)
    (i:NormalIndex):DifferentiableOn ℂ (fun s=>(F.normalCurve M A s).component i) openRight:=by
  obtain ⟨e,f,x,y,j,p⟩:=F.all_normals_hol M A
  cases i
  · exact e
  · exact f
  · exact x
  · exact y
  · exact j
  · exact p

theorem PhysicalFamily.component_closed (F:PhysicalFamily) (M:MetricSources) (A:ElectricSources)
    (i:NormalIndex):ContinuousOn (fun s=>(F.normalCurve M A s).component i) closedRight:=by
  obtain ⟨e,f,x,y,j,p⟩:=F.all_normals_closed M A
  cases i
  · exact e
  · exact f
  · exact x
  · exact y
  · exact j
  · exact p

lemma approach_axis (ω:ℝ):
    Tendsto (fun ε:ℝ=>realAxis ω+(ε:ℂ)) (𝓝[>](0:ℝ)) (𝓝[closedRight](realAxis ω)):=by
  apply tendsto_nhdsWithin_iff.mpr
  constructor
  · have q:=Complex.continuous_ofReal.continuousAt.tendsto.mono_left
      (nhdsWithin_le_nhds (a:=(0:ℝ)) (s:=Ioi 0))
    simpa only [Complex.ofReal_zero,add_zero] using q.const_add (realAxis ω)
  · filter_upwards [self_mem_nhdsWithin] with ε (E:0<ε)
    show 0≤(realAxis ω+(ε:ℂ)).re
    simpa [realAxis,Complex.mul_re,Complex.add_re] using E.le

theorem PhysicalFamily.true_full_limiting_absorption (F:PhysicalFamily)
    (M:MetricSources) (A:ElectricSources) (ω:ℝ) (i:NormalIndex):
    Tendsto (fun ε:ℝ=>(F.normalCurve M A (realAxis ω+(ε:ℂ))).component i) (𝓝[>](0:ℝ))
      (𝓝 ((F.normal (realAxis_mem ω) M A).component i)):=by
  rw [←F.actual_normal_curve (realAxis_mem ω) M A]
  exact ((F.component_closed M A i) _ (realAxis_mem ω)).tendsto.comp (approach_axis ω)

/-- The spatial current at fixed nonzero q has no independent
longitudinal dynamical piece in the true static solution. -/
theorem PhysicalFamily.static_ward_current (F:PhysicalFamily) (M:MetricSources) (A:ElectricSources):
    (F.normal (s:=0) (show (0:ℂ)∈closedRight by simp [closedRight]) M A).a_x=M.tx:=by
  unfold PhysicalFamily.normal wardReadout wardSpatialCurrent PhysicalFamily.w
  simp

/-- Static momentum flux and pressure constraints follow from
the genuine zero-frequency normal solution. -/
theorem PhysicalFamily.static_ward_stress (F:PhysicalFamily) (M:MetricSources) (A:ElectricSources):
    let P:=F.normal (s:=0) (show (0:ℂ)∈closedRight by simp [closedRight]) M A
    P.tx= -(1+(F.a:ℂ))*M.tx ∧
    P.yy=(1+(F.a:ℂ))/2*M.tt-4*(F.a:ℂ)/3*A.atSource-P.tt ∧
    P.xx= -P.tt-P.yy:=by
  dsimp [PhysicalFamily.normal,wardReadout,wardMomentumFlux,wardTransversePressure,PhysicalFamily.w]
  simp only [mul_zero,zero_div,zero_mul,add_zero]
  refine ⟨by ring,?_,trivial⟩
  field_simp [ofReal_ne_zero.mpr F.q0] <;> ring

end AdS4CFT3.Planar.Hydro.FiniteKStability.Polar

