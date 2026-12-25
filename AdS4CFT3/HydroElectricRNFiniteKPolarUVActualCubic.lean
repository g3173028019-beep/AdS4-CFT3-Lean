import AdS4CFT3.HydroElectricRNFiniteKPolarUVActualCubicCore
import AdS4CFT3.HydroElectricRNFiniteKPolarUVMetricNormalDerivatives
/-!
# Actual normal coefficient limits of the four independent metric components

The four regular metric slope quotients describe the true
globally reconstructed component profiles. Applying the
cubic limit theorem to these actual derivatives supplies
the genuine holographic normal coefficients defined by
subtracting the UV source and its x² contact correction.
-/
noncomputable section
open Real Complex Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.Polar.ComponentCompat

def cubicTrace (g:ℝ→ℂ) (c2 c3:ℂ):Prop:=
  Tendsto (fun x:ℝ=>(g x-g 0-c2*(x:ℂ)^2)/(x:ℂ)^3) (𝓝[>](0:ℝ)) (𝓝 c3)

theorem cubicTrace.sub {g h:ℝ→ℂ} {a2 a3 b2 b3:ℂ}
    (G:cubicTrace g a2 a3) (H:cubicTrace h b2 b3):
    cubicTrace (fun x=>g x-h x) (a2-b2) (a3-b3):=by
  unfold cubicTrace at *
  apply (G.sub H).congr'
  filter_upwards [] with x
  ring

/-- All four true metric fields, hence also hxx=S−Y,
have actual cubic normal coefficients determined by the
same two independent physical invariant boundary traces. -/
theorem metric_actual_cubic {A:Input} (O:InputOK A) {M:BoundaryMetric} {G:BoundaryGauge}
    (B:BoundaryRows A M G) (Hd:A.Hd 0=3*(1+A.a)) {μ E J:ℂ}
    (R:UVRelations (inputUVData A M G μ E J)):
    let b:=inputUVData A M G μ E J
    let z:=boundaryFree M G
    cubicTrace (quadS A z) (s2 b) (s3 b) ∧
    cubicTrace (quadY A z) (y2 b) (y3 b) ∧
    cubicTrace (quadX A z) (x2 b) (x3 b) ∧
    cubicTrace (quadMetric A z) (t2 b) (t3 b) ∧
    cubicTrace (fun x=>quadS A z x-quadY A z x) (s2 b-y2 b) (s3 b-y3 b):=by
  let z:=boundaryFree M G
  obtain ⟨s,y,x,t⟩:=metric_rate_values O B Hd μ E J
  have S:=complex_cubic_from_rate (quadSC O z)
      (fun u U=>(quadrature_actual_jet O z U).Sd.congr_deriv (rate_s_actual A z u))
      s (rateS_normal_derivative O B Hd μ E J)
  have Y:=complex_cubic_from_rate (quadYC O z)
      (fun u U=>(quadrature_actual_jet O z U).Yd.congr_deriv (rate_y_actual O z U))
      y (rateY_normal_derivative O B Hd μ E J)
  have X:=complex_cubic_from_rate (quadXC O z)
      (fun u U=>(quadrature_actual_jet O z U).Xd.congr_deriv (rate_x_actual O z U))
      x (rateX_normal_derivative O B Hd μ E J)
  have T:=complex_cubic_from_rate (quadMetricC O z)
      (fun u U=>(quadrature_actual_jet O z U).Td.congr_deriv (rate_t_actual O z U))
      t (rateT_normal_derivative O B Hd R)
  exact ⟨S,Y,X,T,cubicTrace.sub S Y⟩

end AdS4CFT3.Planar.Hydro.FiniteKStability.Polar.ComponentCompat
