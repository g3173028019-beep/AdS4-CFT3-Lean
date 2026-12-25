import AdS4CFT3.HydroElectricRNFiniteKPolarActualRawGaugeUV
import AdS4CFT3.HydroElectricRNFiniteKPolarFGMetricReadout
/-!
# True Maxwell FG normal coefficient survives the radial chart

The normalized FG coordinate z=x+O(x⁴) leaves the actual
first Maxwell normal derivative invariant. The physical
raw coefficients are those of the actual original gauge
components, not of a separately normalized printed Ward row.
-/
noncomputable section
open Complex Real Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.Polar
open ComponentCompat ComponentCompat.FG

theorem gauge_normal_chart {a:ℝ} {G:ℝ→ℂ} {c:ℂ}
    (H:HasDerivWithinAt G c (Ici 0) 0):
    Tendsto (fun x=>(G x-G 0)/(chart a x:ℂ)) (𝓝[>](0:ℝ)) (𝓝 c):=by
  have D:=hasDerivWithinAt_iff_tendsto_slope.mp H
  rw [Ici_sdiff_left] at D
  have d:Tendsto (fun x:ℝ=>(G x-G 0)/(x:ℂ)) (𝓝[>](0:ℝ)) (𝓝 c):=by
    apply D.congr'
    filter_upwards [] with x
    unfold slope
    simp [vsub_eq_sub,Complex.real_smul,ofReal_inv,div_eq_mul_inv,mul_comm]
  have E:= (chart_ratio_complex a).inv₀ one_ne_zero
  have h:=d.mul E
  simp only [inv_one,mul_one] at h
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with x (X:0<x)
  have x0:(x:ℂ)≠0:=ofReal_ne_zero.mpr X.ne'
  have z0:(chart a x:ℂ)≠0:=ofReal_ne_zero.mpr
    (mul_ne_zero X.ne' (Real.exp_pos _).ne')
  field_simp [x0,z0] <;>ring

/-- Both physical raw Maxwell first normal coefficients are
actual FG normal limits. They are independent of the arbitrary
coordinate extension of the local FG chart outside the UV region. -/
theorem physical_actual_gauge_fg_uv (F:PhysicalFamily) {s:ℂ} (S:s∈closedRight)
    (M:MetricSources) (G:ElectricSources) {ψ ψd v vd:ℝ→ℂ}
    (L:InvariantPair F.a F.K (rootP F.a F.K) (rootM F.a F.K) s ψ ψd v vd)
    (B:CoupledUV F.a F.K F.μ s (F.h M s) (F.z G s) M (F.normal S M G) ψ ψd v vd):
    let A:=physicalQuadInput F s ψ ψd v vd
    let z:=boundaryFree (originalBoundaryMetric M) (scaledBoundaryGauge F G)
    let P:=F.rawNormal S M G
    Tendsto (fun x=>((quadTimeGauge A z x/(F.μ:ℂ))-G.atSource)/(chart F.a x:ℂ))
      (𝓝[>](0:ℝ)) (𝓝 P.a_t) ∧
    Tendsto (fun x=>((quadL A z x/(F.μ:ℂ))-G.axSource)/(chart F.a x:ℂ))
      (𝓝[>](0:ℝ)) (𝓝 P.a_x):=by
  let A:=physicalQuadInput F s ψ ψd v vd
  let z:=boundaryFree (originalBoundaryMetric M) (scaledBoundaryGauge F G)
  have O:=actual_quad_input_ok F L
  have U:=physical_quad_boundary_rows F S M G B
  obtain ⟨_,_,_,_,t0,l0⟩:=full_component_boundary O U
  change quadTimeGauge A z 0=(F.μ:ℂ)*G.atSource at t0
  change quadL A z 0=(F.μ:ℂ)*G.axSource at l0
  have μ0:(F.μ:ℂ)≠0:=ofReal_ne_zero.mpr F.μpos.ne'
  obtain ⟨t,l⟩:=physical_actual_gauge_uv F S M G L B
  have T:=gauge_normal_chart (a:=F.a) t
  have Lx:=gauge_normal_chart (a:=F.a) l
  rw [t0,mul_div_cancel_left₀ _ μ0] at T
  rw [l0,mul_div_cancel_left₀ _ μ0] at Lx
  exact ⟨T,Lx⟩

end AdS4CFT3.Planar.Hydro.FiniteKStability.Polar
