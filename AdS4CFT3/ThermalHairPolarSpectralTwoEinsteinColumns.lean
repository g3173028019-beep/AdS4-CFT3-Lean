import AdS4CFT3.ThermalHairPolarSpectralOnShellBoundary
import AdS4CFT3.ThermalHairPolarSpectralDrivenResponse

/-!
# The retarded tensor from two fixed-frequency Einstein columns

For the optical nonvanishing step it suffices to supply two genuine,
regular, independent center modes, matched at one radius. Their boundary
metric/scalar coefficients, and hence the whole two-source realization
and an open disk of analytic normalized stress, are *outputs*. No
frequency derivative of the physical modes, prescribed UV trace,
assumed transfer determinant, or pre-existing family of Green functions
is used. Global mode stability away from this disk does not follow.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux.Window
open Set Filter FiniteTransfer
open scoped Topology

structure CenterColumn (R a g γ lam : ℝ) (d s Z φ p τ : ℝ→ℝ) (v : ℂ→Cell) (z : ℂ) where
  w : ℝ→Cell
  advanced : ℝ→Advanced
  tip : Advanced
  matching : w a=v z
  field : OnShell R (reField d) (reField s) (reField Z) (reField p) (reField (fun r=>quarticPrime g (φ r)))
    (reField (fun r=>quarticHessian g (φ r))) γ lam z w
  ingoing : Ingoing R (reField d) (reField s) (reField Z) (reField p) γ lam z w
    (fun r=>Complex.exp (z*(τ r:ℂ))) advanced tip

def RealExterior.seedChannels {a g : ℝ} {d s Z φ p : ℝ→ℝ} (H : RealExterior a d s Z φ p g)
    (γ lam : ℝ) (v : ℂ→Cell) :=channels d s (H.propagated γ lam v)

theorem from_two_center_modes {a R g γ lam : ℝ} {d s Z φ p τ : ℝ→ℝ} (H : RealExterior a d s Z φ p g)
    (ra : R<a) (D : ArealDensity a γ d s Z p) (F : GeometricRates d s Z φ p)
    {z : ℂ} {v u : ℂ→Cell} (js : AnalyticAt ℂ v z) (jt : AnalyticAt ℂ u z)
    (S : CenterColumn R a g γ lam d s Z φ p τ v z) (T : CenterColumn R a g γ lam d s Z φ p τ u z)
    (s1 : S.tip.size=1) (s0 : S.tip.matter=0) (t0 : T.tip.size=0) (t1 : T.tip.matter=1)
    {μ : ℝ} (mp : 0<μ) :
    let A:=H.seedChannels γ lam v;let B:=H.seedChannels γ lam u
    A.IsAnalyticAt z ∧ B.IsAnalyticAt z ∧
      Realized R γ lam d s Z p (fun r=>quarticPrime g (φ r)) (fun r=>quarticHessian g (φ r))
        (fun r=>Real.log (r/μ)) (fun r=>r^(3/2:ℝ)) τ z (realizedSources A B μ z) := by
  have col₁:=H.traced_at_center ra D F js S.matching S.field S.ingoing mp
  have col₂:=H.traced_at_center ra D F jt T.matching T.field T.ingoing mp
  let A:=H.seedChannels γ lam v;let B:=H.seedChannels γ lam u
  exact ⟨(H.five_counterterm_channels D F (lam:=lam) js).1,(H.five_counterterm_channels D F (lam:=lam) jt).1,
    realize_columns (S:=realizedSources A B μ z) col₁ col₂ s1 s0 t0 t1⟩

theorem true_normalized_disk {a R g γ lam d₀ k p₀ b₀ μ : ℝ} {d s Z φ p τ : ℝ→ℝ} (H : RealExterior a d s Z φ p g)
    (ra : R<a) (D : ArealDensity a γ d s Z p) (F : GeometricRates d s Z φ p)
    {z : ℂ} (iz : z.re=0) (nz : z≠0) (gp : 0<γ) (lp : 0<lam) (mp : 0<μ)
    (G : RealBackground R d₀ k p₀ b₀ d s Z p (fun r=>quarticPrime g (φ r)) (fun r=>Real.log (r/μ)) (fun r=>r^(3/2:ℝ)))
    {v u : ℂ→Cell} (js : AnalyticAt ℂ v z) (jt : AnalyticAt ℂ u z)
    (S : CenterColumn R a g γ lam d s Z φ p τ v z) (T : CenterColumn R a g γ lam d s Z φ p τ u z)
    (s1 : S.tip.size=1) (s0 : S.tip.matter=0) (t0 : T.tip.size=0) (t1 : T.tip.matter=1)
    (κ : ℝ) (A₀ B₀ : ℂ) :
    let A:=H.seedChannels γ lam v;let B:=H.seedChannels γ lam u
    let P:=mixedMatrix A B κ μ;let Q:=fixedMatrix A B
    ∃ε : ℝ,0<ε ∧ ∀y∈Metric.ball z ε,P.det y≠0 ∧ Q.det y≠0 ∧ ∀a b : ℂ,
      AnalyticAt ℂ (P.tensor (A.mixFields γ lam A₀ B₀ κ μ) (B.mixFields γ lam A₀ B₀ κ μ) a b) y ∧
      AnalyticAt ℂ (Q.tensor (A.dirFields γ lam A₀ B₀ μ) (B.dirFields γ lam A₀ B₀ μ) a b) y := by
  obtain ⟨A,B,W⟩:=from_two_center_modes H ra D F js jt S T s1 s0 t0 t1 mp
  exact real_axis_response_disk G gp lp iz nz A B μ κ A₀ B₀ W

#print axioms from_two_center_modes
#print axioms true_normalized_disk
end AdS4CFT3.Scalar.Thermal.Polar.Flux.Window
