import AdS4CFT3.ThermalHairPolarCompactAxisCollar
import Mathlib.Topology.DiscreteSubset

/-!
# Only the threshold and infinity can accumulate finite-hair growing modes

All source zeros in an annular frequency window which reaches the
oscillatory boundary are finite in number, not just isolated as a
subset of the open half-plane. The proof uses regularity through
the physical frequency axis at each nonzero frequency, not an
assumption about global continuation into the decaying half-plane.
Finite cardinality here is of distinct candidate exponents of the
given harmonic, not a universal bound on their number, pole orders,
or a statement summing over harmonics.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux.Window
open Set Filter Complex
open scoped Topology

namespace StationaryHair
variable {R k d₀ p₀ p₁ l B₀ U₀ g γ lam μ : ℝ} {d s Z φ p τ : ℝ→ℝ}
variable (H : StationaryHair R k d₀ p₀ p₁ l B₀ U₀ g γ d s Z φ p τ)
include H

def growingSingularSet (lam κ μ : ℝ) : Set ℂ:=
  let U:=H.normalizedChannel lam 1 0;let V:=H.normalizedChannel lam 0 1
  {z|0≤z.re ∧ ((fixedMatrix U V).det z=0 ∨ (mixedMatrix U V κ μ).det z=0)}

theorem finite_off_threshold_compact (F : GeometricRates d s Z φ p) (gp : 0<γ) (lp : 0<lam) (mp : 0<μ)
    (κ : ℝ) {K : Set ℂ} (comp : IsCompact K) (away : (0:ℂ)∉K) :
    (K∩H.growingSingularSet lam κ μ).Finite:=by
  let P:=H.growingSingularSet lam κ μ
  have near(z : ℂ)(hz : z∈K):∀ᶠ y in 𝓝[≠]z,y∉P:=by
    have nz:z≠0:=fun e=>away (e ▸ hz)
    rcases lt_trichotomy z.re 0 with h|h|h
    · have t:∀ᶠ y : ℂ in 𝓝 z,y.re<0:=continuous_re.continuousAt.eventually (Iio_mem_nhds h)
      exact (t.filter_mono nhdsWithin_le_nhds).mono (fun y hy q=>(not_le.mpr hy) q.1)
    · have t:=H.no_pinch_at_real_frequency F gp lp mp κ h nz
      apply (t.filter_mono nhdsWithin_le_nhds).mono
      intro y hy q
      exact q.2.elim (hy q.1).1 (hy q.1).2
    · apply (H.global_isolated_source_zeros F gp lp mp κ h).mono
      intro y hy q
      exact q.2.elim hy.1 hy.2
  have j:Pᶜ∈codiscreteWithin K:=by
    apply mem_codiscreteWithin_iff_forall_mem_nhdsNE.mpr
    intro z e;exact (near z e).mono (fun y hy=>Or.inl hy)
  apply (comp.finite_sdiff_of_mem_codiscreteWithin j).subset
  intro z hz;exact ⟨hz.1,fun n=>n hz.2⟩

theorem finite_growth_annulus (F : GeometricRates d s Z φ p) (gp : 0<γ) (lp : 0<lam) (mp : 0<μ)
    (κ : ℝ) {a : ℝ} (pa : 0<a) (b : ℝ) :
    {z∈H.growingSingularSet lam κ μ | a≤‖z‖ ∧ ‖z‖≤b}.Finite:=by
  let K:Set ℂ:=Metric.closedBall (0:ℂ) b ∩ {z : ℂ|a≤‖z‖}
  have c:IsCompact K:=(isCompact_closedBall (0:ℂ) b).inter_right (isClosed_le continuous_const continuous_norm)
  have away:(0:ℂ)∉K:=fun n=>by have h:a≤‖(0:ℂ)‖:=n.2;simpa [pa.not_ge] using h
  apply (H.finite_off_threshold_compact F gp lp mp κ c away).subset
  intro z q;exact ⟨⟨mem_closedBall_zero_iff.mpr q.2.2,q.2.1⟩,q.1⟩

end StationaryHair
#print axioms StationaryHair.finite_off_threshold_compact
#print axioms StationaryHair.finite_growth_annulus
end AdS4CFT3.Scalar.Thermal.Polar.Flux.Window
