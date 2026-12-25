import AdS4CFT3.HydroElectricRNDyonicPositiveJouleForm
/-! # The two physical horizon fluxes imply strictly positive laboratory Joule heating for every nonzero complex source. -/
noncomputable section
open Complex
namespace AdS4CFT3.Planar.Hydro.FluidGravity.DyonicEquilibrium.PolarDuality.FiniteK
open RealAbsorption

set_option maxHeartbeats 380000 in
theorem two_horizon_fluxes {γ K c e bp bm ω:ℝ} (gain:0<γ) (kp:0<K) (cp:0<c) (en:e<0) (wn:ω≠0)
    (p m:Boundary) (np:2*c*bp=K^2) (nm:2*e*bm=K^2)
    (fp:bracket p.value p.normal=ω) (fm:bracket m.value m.normal=ω)
    {cos sin:ℝ} (unit:cos^2+sin^2=1):
    let L:=RealAbsorption.mixture c e (RealAbsorption.longitudinal γ K c bp ω p) (RealAbsorption.longitudinal γ K e bm ω m)
    let U:=RealAbsorption.mixture c e (RealAbsorption.transverse ω p) (RealAbsorption.transverse ω m)
    let d:=den L U cos sin
    d≠0 ∧ ∀Ex Ey:ℂ,Ex≠0∨Ey≠0→
      0<power Ex Ey (L/d*Ex+hall L U cos sin*Ey) (U/d*Ey-hall L U cos sin*Ex):=by
  let L:=RealAbsorption.mixture c e (RealAbsorption.longitudinal γ K c bp ω p) (RealAbsorption.longitudinal γ K e bm ω m)
  let U:=RealAbsorption.mixture c e (RealAbsorption.transverse ω p) (RealAbsorption.transverse ω m)
  have P:0<L.re ∧ 0<U.re:=both_positive gain kp cp en wn np nm p m fp fm
  change den L U cos sin≠0 ∧ _
  refine ⟨passive_no_extra (L:=L) (U:=U) P.1 P.2 unit,?_⟩
  intro Ex Ey src
  exact dissipative_matrix (L:=L) (U:=U) P.1 P.2 unit Ex Ey src


end AdS4CFT3.Planar.Hydro.FluidGravity.DyonicEquilibrium.PolarDuality.FiniteK
