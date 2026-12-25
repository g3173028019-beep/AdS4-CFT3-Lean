import AdS4CFT3.ThermalHairPolarDynamicActualCompactStaticGap

/-!
# Complete compact real growth window for physical finite-hair Robin modes

For a fixed actual finite-haired background, genuine
analytic static extensions and smooth physical endpoints,
all growing compact positive harmonic modes lie within
one finite angular sublevel and one closed positive-real
growth band bounded away from the static threshold.
No branch uniqueness across poles or sign of the
low-angular spectrum follows from this window alone.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart.UVScale
open Set Filter Complex
open scoped Topology

theorem actual_compact_Robin_growth_window {ι:Type*}
    (K:CompactHarmonicSpectrum ι)
    {P:PhysicalWeylProblem} (B:WeylBackground P)
    (C:∀i,WeylBackground (P.withHarmonic (K.eigenvalue i)))
    (A:∀i,AnalyticIncomingSource (P.withHarmonic (K.eigenvalue i)))
    {κ a h₀:ℝ} (ra:P.R<a) (cut:∀r≥a,0<robinEll P.mu κ r)
    (dp:∀r>P.R,0<P.d r)
    (strong:Tendsto (fun r=>Angular.Tip.forceRatio (Angular.physicalBackground P.d P.s P.Z P.p P.b P.M P.g r))
      (𝓝[>]P.R) (𝓝 h₀))
    (bgQ:Tendsto (fun r=>r^(3/8:ℝ)*(physicalCoordinates P.d P.s P.Z P.p P.b P.M P.g P.lam r 4)) atTop (𝓝 0))
    (staticExtension:∀i,∃e:ℂ→ℂ,AnalyticAt ℂ e 0∧
      ∀ᶠ z:ℂ in 𝓝 0,0<z.re→(A i).robinDet κ z=e z):
    ∃L ε Q:ℝ,0<L∧0<ε∧0≤Q∧∀(i:ι)(z:ℂ),0<z.re→
      RealRobinMode (P.withHarmonic (K.eigenvalue i)) κ z→
      K.eigenvalue i≤L ∧ z.im=0 ∧ ε≤z.re ∧ z.re^2≤Q:=by
  obtain ⟨L,Lp,high⟩:=actual_high_angular_real_Robin_entire_halfplane B ra cut dp strong bgQ
  obtain ⟨ε,ep,gap⟩:=actual_compact_Robin_uniform_static_gap K B C A ra cut dp strong bgQ staticExtension
  obtain ⟨Q,Qp,bound⟩:=actual_compact_real_Robin_growth_uniform_bound K B C ra cut dp strong bgQ
  refine ⟨L,ε,Q,Lp,ep,Qp,?_⟩
  intro i z zr R
  have zi: z.im=0:=(C i).robin_growth_is_real zr R
  have e:(z.re:ℂ)=z:=by apply Complex.ext <;> simp [zi]
  have norm:‖z‖=z.re:=by calc
    ‖z‖=‖(z.re:ℂ)‖:=congrArg norm e.symm
    _=z.re:=by rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos zr]
  refine ⟨le_of_not_gt (fun h=>high _ h (C i) z zr R),zi,?_,le_of_not_gt (fun h=>bound i z zr h R)⟩
  apply le_of_not_gt
  intro small
  exact gap i z zr (by rwa [norm]) R

#print axioms actual_compact_Robin_growth_window
end AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart.UVScale
