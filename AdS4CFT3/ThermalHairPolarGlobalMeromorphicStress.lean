import AdS4CFT3.ThermalHairPolarGlobalDiscreteSourceZeros
import Mathlib.Analysis.Meromorphic.Basic

/-!
# Global meromorphic finite-hair retarded stress and BF response

A single horizon-normalized response is meromorphic throughout the
interior growth half-plane, not merely analytic at independently
chosen shooting points. Away from its discrete candidate source
zeros, every prescribed drive has the actual regular Einstein–KG
wave and its whole five-component holographic response. Meromorphic
values assigned *at* singular points by total division carry no
physical interpretation. At a source zero individual observations
may have a removable singularity.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux.Window
open Set Filter Complex
open scoped Topology

theorem full_meromorphic_at {M : SpectralMatrix} {U V : ℂ→Cell} {z : ℂ} (A : M.IsAnalyticAt z)
    (j : AnalyticAt ℂ U z) (k : AnalyticAt ℂ V z) (m n : ℂ) : MeromorphicAt (M.tensor U V m n) z :=by
  have d:=(SpectralMatrix.det_analytic A).meromorphicAt
  have s:MeromorphicAt (M.size m n) z:=((analyticAt_const.mul A.drive₁).sub (A.metric₁.mul analyticAt_const)).meromorphicAt.div d
  have t:MeromorphicAt (M.matter m n) z:=((A.metric₀.mul analyticAt_const).sub (analyticAt_const.mul A.drive₀)).meromorphicAt.div d
  exact (s.smul j.meromorphicAt).add (t.smul k.meromorphicAt)

namespace StationaryHair
variable {R k d₀ p₀ p₁ l B₀ U₀ g γ lam μ : ℝ} {d s Z φ p τ : ℝ→ℝ}
variable (H : StationaryHair R k d₀ p₀ p₁ l B₀ U₀ g γ d s Z φ p τ)
include H

theorem physical_global_columns (F : GeometricRates d s Z φ p) (gp : 0≤γ) (lp : 0<lam) (mp : 0<μ) {z : ℂ} (hz : 0<z.re) (C V : ℂ) :
    AtFrequency R g γ lam μ d s Z φ p τ z (H.normalizedChannel lam C V) :=by
  have q:=(H.global_channel_physical F gp lp C V hz).2
  obtain ⟨w,a,t,_,_,e⟩:=H.physical_trace_from_reading mp (fun n=>by simpa [n] using hz) q
  exact ⟨w,a,t,e⟩

theorem global_meromorphic_stress (F : GeometricRates d s Z φ p) (gp : 0<γ) (lp : 0<lam) (mp : 0<μ)
    (κ : ℝ) (A B m j : ℂ) :
    let U:=H.normalizedChannel lam 1 0;let V:=H.normalizedChannel lam 0 1
    let P:=mixedMatrix U V κ μ;let D:=fixedMatrix U V
    let W:=P.tensor (U.mixFields γ lam A B κ μ) (V.mixFields γ lam A B κ μ) m j
    let Y:=D.tensor (U.dirFields γ lam A B μ) (V.dirFields γ lam A B μ) m j
    let Ω:={z : ℂ|0<z.re}
    MeromorphicOn W Ω ∧ MeromorphicOn Y Ω ∧ ∀z∈Ω,
      (∀ᶠ q in 𝓝[≠]z,P.det q≠0 ∧ D.det q≠0) ∧
      (P.det z≠0 → AnalyticAt ℂ W z ∧ ∃K : BoundaryChannels,AtFrequency R g γ lam μ d s Z φ p τ z K ∧
        K.m z=m ∧ K.source κ μ z=j ∧ K.mixFields γ lam A B κ μ z=W z) ∧
      (D.det z≠0 → AnalyticAt ℂ Y z ∧ ∃K : BoundaryChannels,AtFrequency R g γ lam μ d s Z φ p τ z K ∧
        K.m z=m ∧ K.alpha z=j ∧ K.dirFields γ lam A B μ z=Y z) :=by
  let U:=H.normalizedChannel lam 1 0;let V:=H.normalizedChannel lam 0 1
  let P:=mixedMatrix U V κ μ;let D:=fixedMatrix U V
  have local_data (z : ℂ) (hz : 0<z.re) :
      P.IsAnalyticAt z ∧ D.IsAnalyticAt z ∧ AnalyticAt ℂ (U.mixFields γ lam A B κ μ) z ∧
        AnalyticAt ℂ (V.mixFields γ lam A B κ μ) z ∧ AnalyticAt ℂ (U.dirFields γ lam A B μ) z ∧ AnalyticAt ℂ (V.dirFields γ lam A B μ) z:=by
    have u:=(H.global_channel_physical F gp.le lp 1 0 hz).1;have v:=(H.global_channel_physical F gp.le lp 0 1 hz).1
    have a:=BoundaryChannels.all_stress_analytic u γ lam A B κ μ;have b:=BoundaryChannels.all_stress_analytic v γ lam A B κ μ
    exact ⟨⟨u.m,v.m,a.2.2,b.2.2⟩,⟨u.m,v.m,u.alpha,v.alpha⟩,a.2.1,b.2.1,a.1,b.1⟩
  refine ⟨fun z hz=>?_,fun z hz=>?_,?_⟩
  · obtain ⟨a,_,u,v,_,_⟩:=local_data z hz;exact full_meromorphic_at a u v m j
  · obtain ⟨_,a,_,_,u,v⟩:=local_data z hz;exact full_meromorphic_at a u v m j
  · intro z hz
    obtain ⟨a,d,u,v,w,y⟩:=local_data z hz
    have e:=realizes_both_ensembles (H.physical_global_columns F gp.le lp mp hz 1 0) (H.physical_global_columns F gp.le lp mp hz 0 1) A B κ m j
    refine ⟨(H.global_isolated_source_zeros F gp lp mp κ hz).mono (fun _ h=>h.symm),?_,?_⟩
    · intro p;obtain ⟨ε,ep,L⟩:=SpectralMatrix.open_inverse a p u v
      exact ⟨((L z (Metric.mem_ball_self ep)).2 m j).1,e.2 p⟩
    · intro p;obtain ⟨ε,ep,L⟩:=SpectralMatrix.open_inverse d p w y
      exact ⟨((L z (Metric.mem_ball_self ep)).2 m j).1,e.1 p⟩

end StationaryHair
#print axioms StationaryHair.global_meromorphic_stress
end AdS4CFT3.Scalar.Thermal.Polar.Flux.Window
