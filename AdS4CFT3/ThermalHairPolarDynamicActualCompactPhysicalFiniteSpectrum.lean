import AdS4CFT3.ThermalHairPolarDynamicActualCompactPhysicalStaticGap

/-!
# Complete true compact harmonic growing spectrum from actual static local canonical bases

The already checked high angular positive-potential
estimate restricts Robin growth to finitely many labels;
the actual offaxis flux forces growth to be real.
For each harmonic, the actual normalized physical
horizon-to-UV canonical germ through zero and the
physical finite-growth cutoff imply its complete
positive spectrum finite. No independent static
extension, determinant normalization, or analytically
postulated static response is an input. The actual
global analytic incoming family on the open growing
half-plane remains explicit until its parameterized
physical construction is integrated.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart.StaticFrequency
open Set Filter Complex Window Frequency UVScale
open scoped Topology

theorem actual_compact_complete_physical_growth_finite
    {ι:Type*} (K:CompactHarmonicSpectrum ι)
    {R k d₀ p₀ p₁ l₀ B₀ U₀ g γ l μ:ℝ} {d s Z φ p τ:ℝ→ℝ}
    (T:HorizonLimits R k d₀ p₀ p₁ l₀ B₀ U₀ d s p
      (fun r=>quarticPrime g (φ r)) (fun r=>quarticHessian g (φ r)))
    (B:WeylBackground ⟨R,γ,l,μ,d,s,Z,p,fun r=>quarticPrime g (φ r),fun r=>quarticHessian g (φ r)⟩)
    (C:∀i,WeylBackground
      ⟨R,γ,K.eigenvalue i,μ,d,s,Z,p,fun r=>quarticPrime g (φ r),fun r=>quarticHessian g (φ r)⟩)
    (A:∀i,AnalyticIncomingSource
      ⟨R,γ,K.eigenvalue i,μ,d,s,Z,p,fun r=>quarticPrime g (φ r),fun r=>quarticHessian g (φ r)⟩)
    (clock:∀r>R,HasDerivAt τ (1/s r) r)
    (field:∀r>R,HasDerivAt φ (p r) r) (F:GeometricRates d s Z φ p)
    (κ:ℝ) {h:ℝ}
    (tip:Tendsto (fun r=>Angular.Tip.forceRatio
      (Angular.physicalBackground d s Z p (fun t=>quarticPrime g (φ t)) (fun t=>quarticHessian g (φ t)) γ r))
        (𝓝[>]R) (𝓝 h))
    (bgQ:Tendsto (fun r=>r^(3/8:ℝ)*(physicalCoordinates d s Z p
      (fun t=>quarticPrime g (φ t)) (fun t=>quarticHessian g (φ t)) γ l r 4)) atTop (𝓝 0)):
    {q : ι × ℂ | 0<q.2.re∧RealRobinMode
      ⟨R,γ,K.eigenvalue q.1,μ,d,s,Z,p,fun r=>quarticPrime g (φ r),fun r=>quarticHessian g (φ r)⟩ κ q.2}.Finite:=by
  obtain ⟨a,ra,ap,cut⟩:=robin_choose_cut (R:=R) (κ:=κ) B.mupos
  obtain ⟨L,Lp,H⟩:=actual_high_angular_real_Robin_entire_halfplane B ra cut T.lapse tip bgQ
  refine compact_growth_positive_real_spectrum_finite K
    (G:=fun i z=>RealRobinMode
      ⟨R,γ,K.eigenvalue i,μ,d,s,Z,p,fun r=>quarticPrime g (φ r),fun r=>quarticHessian g (φ r)⟩ κ z) (L:=L) ?_ ?_ ?_
  · intro i hi z zp
    exact H (K.eigenvalue i) hi (C i) z zp
  · intro i z zp W
    exact (C i).robin_growth_is_real zp W
  · intro i
    have qi:Tendsto (fun r=>r^(3/8:ℝ)*(physicalCoordinates d s Z p
      (fun t=>quarticPrime g (φ t)) (fun t=>quarticHessian g (φ t)) γ (K.eigenvalue i) r 4)) atTop (𝓝 0):=by
      apply bgQ.congr'
      filter_upwards with r
      rfl
    exact (actual_physical_complete_positive_growth_spectra_finite T (C i) (A i) clock field F κ qi).2

#print axioms actual_compact_complete_physical_growth_finite
end AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart.StaticFrequency
