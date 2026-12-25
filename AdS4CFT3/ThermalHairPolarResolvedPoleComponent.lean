import AdS4CFT3.ThermalHairPolarSpectralVisiblePole
import AdS4CFT3.ThermalHairPolarActualDrivenGerm

/-!
# A fixed actual source and a fixed measured component at a simple zero

A nonzero five-vector Laurent coefficient need not give a pole in
every measured component. Exhibit one fixed component and one of the
two frequency-independent physical drives, and prove its complex scalar
amplitude has no finite limit. On a genuinely realized incoming germ
(rather than an arbitrary center-only extension), these vectors are the
stress/scalar readings of actual on-shell waves at each sufficiently
near nonresonant frequency.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux.Window
open Set Filter Complex
open scoped Topology

def HasComponentPole (F : ℂ→Cell) (z : ℂ) :=
  ∃i : Fin 5,∃a : ℂ,a≠0 ∧ Tendsto (fun q=>(q-z)*F q i) (𝓝[≠]z) (𝓝 a) ∧
    ¬∃v : ℂ,Tendsto (fun q=>F q i) (𝓝[≠]z) (𝓝 v)

theorem select_component {F : ℂ→Cell} {z : ℂ} {p : Cell} (n : p≠0)
    (H : Tendsto (fun q=>(q-z) • F q) (𝓝[≠]z) (𝓝 p)) : HasComponentPole F z :=by
  obtain ⟨i,c⟩:∃i : Fin 5,p i≠0:=by by_contra! w;apply n;funext i;exact w i
  have k:Tendsto (fun q=>(q-z)*F q i) (𝓝[≠]z) (𝓝 (p i)):=tendsto_pi_nhds.mp H i
  refine ⟨i,p i,c,k,?_⟩
  rintro ⟨v,h⟩
  have e:Tendsto (fun q : ℂ=>q) (𝓝[≠]z) (𝓝 z):=tendsto_id.mono_left nhdsWithin_le_nhds
  have t:=((e.sub_const z).mul h);simp only [sub_self,zero_mul] at t
  exact c (tendsto_nhds_unique k t)

theorem SpectralMatrix.isolated_scalar_observation {P : SpectralMatrix} {U V : ℂ→Cell} {z d : ℂ}
    (Q : P.IsAnalyticAt z) (A : AnalyticAt ℂ U z) (B : AnalyticAt ℂ V z) (zero : P.det z=0)
    (jet : HasDerivAt P.det d z) (n : d≠0) (O : P.observable U V z) :
    HasComponentPole (P.tensor U V 1 0) z ∨ HasComponentPole (P.tensor U V 0 1) z :=by
  rcases P.visible_residue Q jet n zero O with u|v
  · exact Or.inl (select_component u (P.simple_response_residue Q A B zero jet n 1 0))
  · exact Or.inr (select_component v (P.simple_response_residue Q A B zero jet n 0 1))

theorem actual_simple_punctured_drives {R g γ lam μ : ℝ} {d s Z φ p τ : ℝ→ℝ} {U V : BoundaryChannels}
    {z₀ d₀ : ℂ} (A B κ : ℂ)
    (H : ∀ᶠ z in 𝓝 z₀,AtFrequency R g γ lam μ d s Z φ p τ z U ∧ AtFrequency R g γ lam μ d s Z φ p τ z V)
    (zero : (mixedMatrix U V κ μ).det z₀=0) (jet : HasDerivAt (mixedMatrix U V κ μ).det d₀ z₀) (n : d₀≠0) :
    let P:=mixedMatrix U V κ μ
    ∀ᶠ z in 𝓝[≠]z₀,P.det z≠0 ∧ ∀m j : ℂ,
      ∃K : BoundaryChannels,AtFrequency R g γ lam μ d s Z φ p τ z K ∧ K.m z=m ∧ K.source κ μ z=j ∧
        K.mixFields γ lam A B κ μ z=P.tensor (U.mixFields γ lam A B κ μ) (V.mixFields γ lam A B κ μ) m j z :=by
  let P:=mixedMatrix U V κ μ
  have ok:∀ᶠ z in 𝓝[≠]z₀,P.det z≠0:=(simple_denominator jet zero n).2
  filter_upwards [ok,H.filter_mono nhdsWithin_le_nhds] with z nz h
  exact ⟨nz,fun m j=>(realizes_both_ensembles h.1 h.2 A B κ m j).2 nz⟩

theorem actual_simple_fixed_drives {R g γ lam μ : ℝ} {d s Z φ p τ : ℝ→ℝ} {U V : BoundaryChannels}
    {z₀ d₀ : ℂ} (A B : ℂ)
    (H : ∀ᶠ z in 𝓝 z₀,AtFrequency R g γ lam μ d s Z φ p τ z U ∧ AtFrequency R g γ lam μ d s Z φ p τ z V)
    (zero : (fixedMatrix U V).det z₀=0) (jet : HasDerivAt (fixedMatrix U V).det d₀ z₀) (n : d₀≠0) :
    let P:=fixedMatrix U V
    ∀ᶠ z in 𝓝[≠]z₀,P.det z≠0 ∧ ∀m j : ℂ,
      ∃K : BoundaryChannels,AtFrequency R g γ lam μ d s Z φ p τ z K ∧ K.m z=m ∧ K.alpha z=j ∧
        K.dirFields γ lam A B μ z=P.tensor (U.dirFields γ lam A B μ) (V.dirFields γ lam A B μ) m j z :=by
  let P:=fixedMatrix U V
  have ok:∀ᶠ z in 𝓝[≠]z₀,P.det z≠0:=(simple_denominator jet zero n).2
  filter_upwards [ok,H.filter_mono nhdsWithin_le_nhds] with z nz h
  exact ⟨nz,fun m j=>(realizes_both_ensembles h.1 h.2 A B 0 m j).1 nz⟩

#print axioms SpectralMatrix.isolated_scalar_observation
#print axioms actual_simple_punctured_drives
end AdS4CFT3.Scalar.Thermal.Polar.Flux.Window
