import AdS4CFT3.ThermalHairPolarDynamicActualCompactSpectrum
import AdS4CFT3.ThermalHairPolarDynamicActualStaticSpectrumBound

/-!
# Compact all-growing spectrum with genuine local static determinant extension

Once the physical analytic normalized source family for
each harmonic extends its Robin determinant through zero,
there can be no accumulation of growing modes anywhere in
the closed positive-real threshold. The actual all-angular
large-harmonic stability removes every high harmonic. The
remaining finite collection of compact angular labels each
has finite complete positive growth spectrum. This
statement tracks harmonic multiplicity via its label.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart
open Set Filter Complex
open scoped Topology

theorem compact_growth_positive_real_spectrum_finite {ι:Type*}
    (K:CompactHarmonicSpectrum ι) {G:ι→ℂ→Prop} {L:ℝ}
    (high:∀i,L<K.eigenvalue i→∀z:ℂ,0<z.re→¬G i z)
    (real:∀i z,0<z.re→G i z→z.im=0)
    (each:∀i,{r:ℝ|0<r∧G i (r:ℂ)}.Finite):
    {p : ι × ℂ | 0 < p.2.re ∧ G p.1 p.2}.Finite:=by
  classical
  let S:Set ι:={i|K.eigenvalue i≤L}
  have fs:S.Finite:=K.finiteSublevel L
  have fin:(⋃ i∈S, (fun r:ℝ=>(i,(r:ℂ))) '' {r:ℝ|0<r∧G i (r:ℂ)}).Finite:=
    fs.biUnion fun i _=>(each i).image _
  apply fin.subset
  rintro ⟨i,z⟩ h
  have L0:i∈S:=le_of_not_gt (fun H=>high i H z h.1 h.2)
  have zi:=real i z h.1 h.2
  have eq:(z.re:ℂ)=z:=by apply Complex.ext <;> simp [zi]
  refine mem_iUnion₂.mpr ⟨i,L0,z.re,⟨h.1,?_⟩,?_⟩
  · simpa only [eq] using h.2
  · simp only [eq]

namespace UVScale

theorem actual_compact_all_Robin_growth_spectrum_finite {ι:Type*}
    (K:CompactHarmonicSpectrum ι)
    {P:PhysicalWeylProblem} (B:WeylBackground P)
    (C:∀i,WeylBackground (P.withHarmonic (K.eigenvalue i)))
    (A:∀i,AnalyticIncomingSource (P.withHarmonic (K.eigenvalue i)))
    {κ a h₀:ℝ} (ra:P.R<a) (cut:∀r≥a,0<robinEll P.mu κ r)
    (dp:∀r>P.R,0<P.d r)
    (strong:Tendsto (fun r=>Angular.Tip.forceRatio (Angular.physicalBackground P.d P.s P.Z P.p P.b P.M P.g r))
      (𝓝[>]P.R) (𝓝 h₀))
    (bgQ:Tendsto (fun r=>r^(3/8:ℝ)*(physicalCoordinates P.d P.s P.Z P.p P.b P.M P.g P.lam r 4)) atTop (𝓝 0))
    (staticExtension:∀i,∃e:ℂ→ℂ,AnalyticAt ℂ e 0 ∧
      ∀ᶠ z:ℂ in 𝓝 0,0<z.re→(A i).robinDet κ z=e z):
    {p : ι × ℂ | 0 < p.2.re ∧ RealRobinMode (P.withHarmonic (K.eigenvalue p.1)) κ p.2}.Finite:=by
  obtain ⟨L,L0,H⟩:=actual_high_angular_real_Robin_entire_halfplane B ra cut dp strong bgQ
  refine compact_growth_positive_real_spectrum_finite K
    (G:=fun i z=>RealRobinMode (P.withHarmonic (K.eigenvalue i)) κ z) (L:=L) ?_ ?_ ?_
  · intro i hi z hz;exact H _ hi (C i) z hz
  · intro i z hz W;exact (C i).robin_growth_is_real hz W
  · intro i
    obtain ⟨e,E,agree⟩:=staticExtension i
    exact (A i).robin_finite_with_true_static_extension (C i) κ E agree bgQ

#print axioms actual_compact_all_Robin_growth_spectrum_finite
end UVScale
end AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart
