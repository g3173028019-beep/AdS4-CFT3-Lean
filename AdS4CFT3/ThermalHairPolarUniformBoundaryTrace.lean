import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Tactic

/-!
# Passing a compact polar response to the conformal boundary in frequency

Pointwise radial convergence is insufficient for a holomorphic boundary
pencil. Instead the true subtracted momenta have integrable *common*
radial derivative envelopes. This theorem proves a uniform tail, its
holomorphy and the local convergence of the frequency derivative. It
applies directly to the metric volume source, the BF logarithmic slope,
and the resonant finite-part subtraction. The envelopes still have to
be established from the polar dynamics on the frequency window.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.UniformBoundary
open Set Filter MeasureTheory Complex
open scoped Topology

variable {Ω : Set ℂ} {c : ℝ} {f j : ℝ→ℂ→ℂ} {cap : ℝ→ℝ}

def terminal (f : ℝ→ℂ→ℂ) (z : ℂ) := limUnder atTop (fun r=>f r z)

structure CommonNormal (Ω : Set ℂ) (c : ℝ) (f j : ℝ→ℂ→ℂ) (cap : ℝ→ℝ) : Prop where
  derivative : ∀ z∈Ω,∀ r,c≤r → HasDerivAt (fun t=>f t z) (j r z) r
  bound : ∀ z∈Ω,∀ r,c≤r → ‖j r z‖≤cap r
  integrable : IntegrableOn cap (Ioi c)

theorem CommonNormal.absolute {z : ℂ} (B : CommonNormal Ω c f j cap) (xz : z∈Ω) {t : ℝ} (e : c≤t) :
    IntegrableOn (fun r=>j r z) (Ioi t) := by
  apply (B.integrable.mono_set (Ioi_subset_Ioi e)).mono'
  · have eq:(fun r=>j r z)=ᵐ[volume.restrict (Ioi t)] deriv (fun r=>f r z):=by
      filter_upwards [ae_restrict_mem (μ:=volume) (s:=Ioi t) measurableSet_Ioi] with r h
      exact (B.derivative z xz r (e.trans h.le)).deriv.symm
    exact (measurable_deriv _).aestronglyMeasurable.congr eq.symm
  · filter_upwards [ae_restrict_mem (μ:=volume) (s:=Ioi t) measurableSet_Ioi] with r h
    exact B.bound z xz r (e.trans h.le)

theorem CommonNormal.has_limit (B : CommonNormal Ω c f j cap) {z : ℂ} (e : z∈Ω) :
    Tendsto (fun r=>f r z) atTop (𝓝 (terminal f z)) :=
  tendsto_limUnder_of_hasDerivAt_of_integrableOn_Ioi (fun t h=>B.derivative z e t h.le) (B.absolute e le_rfl)

theorem CommonNormal.uniform_error (B : CommonNormal Ω c f j cap) {z : ℂ} (e : z∈Ω) {r : ℝ} (h : c≤r) :
    ‖terminal f z-f r z‖≤∫t in Ioi r,cap t := by
  have eq:=integral_Ioi_of_hasDerivAt_of_tendsto' (fun t (u : t∈Ici r)=>B.derivative z e t (h.trans u))
    (B.absolute e h) (B.has_limit e)
  rw [←eq]
  exact norm_integral_le_of_norm_le (B.integrable.mono_set (Ioi_subset_Ioi h))
    (show ∀ᵐ t ∂volume.restrict (Ioi r),‖j t z‖≤cap t from (ae_restrict_mem (μ:=volume) measurableSet_Ioi).mono
      (fun _ ht=>B.bound z e _ (h.trans ht.le)))

theorem CommonNormal.uniform (B : CommonNormal Ω c f j cap) : TendstoUniformlyOn f (terminal f) atTop Ω := by
  have T:Tendsto (fun r : ℝ=>∫x in Ioi r,cap x) atTop (𝓝 0):=tendsto_integral_Ioi_zero tendsto_id
  rw [Metric.tendstoUniformlyOn_iff];intro ε e
  filter_upwards [eventually_ge_atTop c,T.eventually (Iio_mem_nhds e)] with r h q
  intro z xz;rw [dist_eq_norm];exact (B.uniform_error xz h).trans_lt q

theorem CommonNormal.spectral_limit (B : CommonNormal Ω c f j cap) (o : IsOpen Ω)
    (h : ∀ᶠ r in atTop,DifferentiableOn ℂ (f r) Ω) :
    DifferentiableOn ℂ (terminal f) Ω ∧
      TendstoLocallyUniformlyOn (fun r=>deriv (f r)) (deriv (terminal f)) atTop Ω := by
  have t:=B.uniform.tendstoLocallyUniformlyOn
  exact ⟨t.differentiableOn h o,t.deriv h o⟩

theorem physical_source_pencil {m a b : ℝ→ℂ→ℂ} {jm ja jb : ℝ→ℂ→ℂ} {μ ma mb : ℝ→ℝ} (o : IsOpen Ω)
    (M : CommonNormal Ω c m jm μ) (A : CommonNormal Ω c a ja ma) (B : CommonNormal Ω c b jb mb)
    (d : ∀ᶠ r in atTop,DifferentiableOn ℂ (m r) Ω ∧ DifferentiableOn ℂ (a r) Ω ∧ DifferentiableOn ℂ (b r) Ω)
    (κ : ℂ) {z₀ : ℂ} (e : z₀∈Ω) :
    AnalyticAt ℂ (terminal m) z₀ ∧ AnalyticAt ℂ (terminal a) z₀ ∧ AnalyticAt ℂ (terminal b) z₀ ∧
    AnalyticAt ℂ (fun z=>κ*terminal a z-terminal b z) z₀ := by
  have m':=(M.spectral_limit o (d.mono (fun _=>And.left))).1.analyticAt (o.mem_nhds e)
  have a':=(A.spectral_limit o (d.mono (fun _ q=>q.2.1))).1.analyticAt (o.mem_nhds e)
  have b':=(B.spectral_limit o (d.mono (fun _ q=>q.2.2))).1.analyticAt (o.mem_nhds e)
  exact ⟨m',a',b',(analyticAt_const.mul a').sub b'⟩

theorem physical_local_response {m₁ m₂ s₁ s₂ o₁ o₂ : ℂ→ℂ} {z₀ : ℂ} (m : AnalyticAt ℂ m₁ z₀) (n : AnalyticAt ℂ m₂ z₀)
    (s : AnalyticAt ℂ s₁ z₀) (t : AnalyticAt ℂ s₂ z₀) (p : AnalyticAt ℂ o₁ z₀) (q : AnalyticAt ℂ o₂ z₀)
    (drive : m₁ z₀*s₂ z₀-m₂ z₀*s₁ z₀≠0) :
    AnalyticAt ℂ (fun z=>(o₁ z*s₂ z-o₂ z*s₁ z)/(m₁ z*s₂ z-m₂ z*s₁ z)) z₀ ∧
    AnalyticAt ℂ (fun z=>(m₁ z*o₂ z-m₂ z*o₁ z)/(m₁ z*s₂ z-m₂ z*s₁ z)) z₀ := by
  have det:AnalyticAt ℂ (fun z=>m₁ z*s₂ z-m₂ z*s₁ z) z₀:=(m.mul t).sub (n.mul s)
  exact ⟨((p.mul t).sub (q.mul s)).div det drive,((m.mul q).sub (n.mul p)).div det drive⟩

#print axioms CommonNormal.spectral_limit
#print axioms physical_source_pencil
end AdS4CFT3.Scalar.Thermal.Polar.UniformBoundary
