import AdS4CFT3.ThermalHairPolarGlobalDiscreteSourceZeros
import Mathlib.Topology.DiscreteSubset

/-!
# The finite-hair growing spectrum on compact frequency windows

In the physical open growth half-plane source singularities are not merely
zeros of a formal characteristic determinant. Each zero supplies a real
bulk boundary-value solution with no boundary drive and a nonzero regular
horizon polarization. The exceptional set, even taking both boundary
ensembles together, is finite in every compact interior frequency window.
Neither assertion addresses accumulation on the imaginary axis, at zero
or at infinity.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux.Window
open Set Filter Complex
open scoped Topology

theorem homogeneous_horizon {M N A B : ℂ} (zero : M*B-N*A=0) :
    ∃c v : ℂ,(c≠0 ∨ v≠0) ∧ drive M N c v=0 ∧ drive A B c v=0 :=by
  by_contra! h
  apply (det_of_trivial_kernel M N A B ?_) zero
  intro c v p q
  by_contra! n
  have e:c≠0 ∨ v≠0:=by by_cases x:c=0;exact Or.inr (n x);exact Or.inl x
  exact (h c v e p) q

namespace StationaryHair
variable {R k d₀ p₀ p₁ l B₀ U₀ g γ lam μ : ℝ} {d s Z φ p τ : ℝ→ℝ}
variable (H : StationaryHair R k d₀ p₀ p₁ l B₀ U₀ g γ d s Z φ p τ)
include H

theorem finite_spectrum_in_window (F : GeometricRates d s Z φ p) (gp : 0<γ) (lp : 0<lam) (mp : 0<μ)
    (κ : ℝ) {K : Set ℂ} (comp : IsCompact K) (interior : ∀z∈K,0<z.re) :
    let U:=H.normalizedChannel lam 1 0;let V:=H.normalizedChannel lam 0 1
    {z∈K|(fixedMatrix U V).det z=0 ∨ (mixedMatrix U V κ μ).det z=0}.Finite :=by
  let U:=H.normalizedChannel lam 1 0;let V:=H.normalizedChannel lam 0 1
  let reg:Set ℂ:={z|(fixedMatrix U V).det z≠0 ∧ (mixedMatrix U V κ μ).det z≠0}
  have j:reg∈codiscreteWithin K:=by
    apply mem_codiscreteWithin_iff_forall_mem_nhdsNE.mpr;intro z hz
    exact (H.global_isolated_source_zeros F gp lp mp κ (interior z hz)).mono (fun q h=>Or.inl h)
  apply (comp.finite_sdiff_of_mem_codiscreteWithin j).subset
  intro z hz
  exact ⟨hz.1,fun p=>hz.2.elim p.1 p.2⟩

theorem zero_has_physical_mode (F : GeometricRates d s Z φ p) (gp : 0≤γ) (lp : 0<lam) (mp : 0<μ)
    {z : ℂ} (hz : 0<z.re) (κ : ℝ) :
    let U:=H.normalizedChannel lam 1 0;let V:=H.normalizedChannel lam 0 1
    let Q:=fun (α β : ℂ) (w : ℝ→Cell) (a : ℝ→Advanced) (t : Advanced) =>
      ∃h j : ℂ,TracedMode R γ lam d s Z p (fun r=>quarticPrime g (φ r)) (fun r=>quarticHessian g (φ r))
        (fun r=>Real.log (r/μ)) (fun r=>r^(3/2:ℝ)) (fun r=>exp (z*(τ r:ℂ))) z 0 h j α β w a t
    ((fixedMatrix U V).det z=0 → ∃w a t β,(t.size≠0 ∨ t.matter≠0) ∧ Q 0 β w a t) ∧
    ((mixedMatrix U V κ μ).det z=0 → ∃w a t α,(t.size≠0 ∨ t.matter≠0) ∧ Q α ((κ:ℂ)*α) w a t) :=by
  let U:=H.normalizedChannel lam 1 0;let V:=H.normalizedChannel lam 0 1
  let S:=realizedSources U V μ z
  have E:=H.global_plane F gp lp mp hz
  constructor
  · intro zero
    obtain ⟨c,v,n,x,y⟩:=homogeneous_horizon (M:=S.metricC) (N:=S.metricV) (A:=S.alphaC) (B:=S.alphaV) zero
    obtain ⟨h,j,w,a,t,ct,vt,T⟩:=E.wave c v
    change S.m c v=0 at x;change S.α c v=0 at y
    change TracedMode _ _ _ _ _ _ _ _ _ _ _ _ _ (S.m c v) _ _ (S.α c v) _ _ _ _ at T
    rw [x,y] at T
    exact ⟨w,a,t,S.β c v,by simpa [ct,vt] using n,h,j,T⟩
  · intro zero
    let a:ℂ:=(κ:ℂ)*S.alphaC-S.betaC;let b:ℂ:=(κ:ℂ)*S.alphaV-S.betaV
    obtain ⟨c,v,n,x,y⟩:=homogeneous_horizon (M:=S.metricC) (N:=S.metricV) (A:=a) (B:=b) zero
    obtain ⟨h,j,w,A,t,ct,vt,T⟩:=E.wave c v
    change S.m c v=0 at x
    have bc:S.β c v=(κ:ℂ)*S.α c v:=by
      dsimp [a,b,drive] at y; dsimp [Sources.β,Sources.α,drive];linear_combination -y
    change TracedMode _ _ _ _ _ _ _ _ _ _ _ _ _ (S.m c v) _ _ (S.α c v) (S.β c v) _ _ _ at T
    rw [x,bc] at T
    exact ⟨w,A,t,S.α c v,by simpa [ct,vt] using n,h,j,T⟩
end StationaryHair

#print axioms StationaryHair.finite_spectrum_in_window
#print axioms StationaryHair.zero_has_physical_mode
end AdS4CFT3.Scalar.Thermal.Polar.Flux.Window
