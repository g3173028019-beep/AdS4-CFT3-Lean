import AdS4CFT3.ThermalHairPolarDynamicJointCompactSourcePersistence
import AdS4CFT3.ThermalHairPolarDynamicAnalyticIncomingSource
import AdS4CFT3.ThermalHairPolarDynamicPhysicalAngularFamily
import AdS4CFT3.ThermalHairPolarDynamicHarmonicGrowthCounting

/-! # Actual positive compact-harmonic near-background stability criterion

For actual physical finite-haired backgrounds, all regular
positive-Laplace real-Robin growth modes are on the real
axis. If their true high-angle and real-growth upper cutoffs
are uniform along a family, only a finite set of positive
compact harmonics and a compact closed real-frequency band
can carry growth. A jointly continuous actual normalized
incoming source determinant, nonzero on that entire band at
the bald reference including z=0, then rules out all such
true regular positive harmonic modes on nearby backgrounds.
The needed background-family continuity and uniform upper
bounds are explicit inputs, rather than assumed stability
of the finite-haired family or a priori static source gap.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart.UVScale
open Filter Set Complex
open scoped Topology

theorem actual_compact_positive_harmonic_growth_excluded_near_reference
    {X ι:Type*} [TopologicalSpace X] {b:X}
    (K:CompactHarmonicSpectrum ι)
    (P:X→PhysicalWeylProblem) (κ:X→ℝ)
    (B:∀x i,WeylBackground ((P x).withHarmonic (K.eigenvalue i)))
    (A:∀x i,AnalyticIncomingSource ((P x).withHarmonic (K.eigenvalue i)))
    {L Q:ℝ} (Qp:0≤Q)
    (cap:∀ᶠ x in 𝓝 b,∀i z,0<z.re→RealRobinMode ((P x).withHarmonic (K.eigenvalue i)) (κ x) z→
      K.eigenvalue i≤L∧z.re≤Q)
    {D:ι→X×ℝ→ℂ}
    (read:∀x i r,0<r→D i (x,r)=(A x i).robinDet (κ x) (r:ℂ))
    (cont:∀i,K.eigenvalue i≤L→∀r∈Icc (0:ℝ) Q,ContinuousAt (D i) (b,r))
    (bald:∀i,K.eigenvalue i≤L→∀r∈Icc (0:ℝ) Q,D i (b,r)≠0):
    ∀ᶠ x in 𝓝 b,∀i z,0<z.re→¬RealRobinMode ((P x).withHarmonic (K.eigenvalue i)) (κ x) z:=by
  have h:=finite_compact_source_nonzero_growth_band (K.finiteSublevel L) Qp
    (fun i hi=>cont i hi) (fun i hi=>bald i hi)
  filter_upwards [cap,h] with x bound nz
  intro i z zr mode
  obtain ⟨lam,bnd⟩:=bound i z zr mode
  have zi: z.im=0:=(B x i).robin_growth_is_real zr mode
  have e:(z.re:ℂ)=z:=by apply Complex.ext <;> simp [zi]
  have nn:D i (x,z.re)≠0:=nz i lam z.re zr.le bnd
  apply nn
  rw [read x i z.re zr,e]
  exact ((A x i).robin_mode_iff (B x i) zr (κ x)).mp mode

#print axioms actual_compact_positive_harmonic_growth_excluded_near_reference
end AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart.UVScale
