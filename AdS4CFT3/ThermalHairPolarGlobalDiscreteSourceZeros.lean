import AdS4CFT3.ThermalHairPolarGlobalIncomingPlane
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Complex.Convex

/-!
# Singular source frequencies are discrete on the entire open growth half-plane

A local determinant can vanish identically unless a globally consistent
incoming normalization and a nonzero witness are proved. Use the
physical optical flux at a nonzero oscillatory center, then move a
small distance *into* the open half-plane. The real-background
Einstein plane and the physical Robin scale provide a nonzero point
for both globally assembled source determinants. The analytic identity
theorem excludes finite interior accumulations, not isolated
instabilities or an accumulation at zero, the boundary or infinity.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux.Window
open Set Filter Complex
open scoped Topology

theorem discrete_from_one_witness {f : ℂ→ℂ} (A : AnalyticOnNhd ℂ f {z : ℂ|0<z.re})
    {a : ℂ} (ap : 0<a.re) (n : f a≠0) {z : ℂ} (hz : 0<z.re) :
    ∀ᶠ y in 𝓝[≠]z,f y≠0 :=by
  by_contra h
  have fz:∃ᶠ y in 𝓝[≠]z,f y=0:=h
  have e:=A.eqOn_zero_of_preconnected_of_frequently_eq_zero (convex_halfSpace_re_gt 0).isPreconnected hz fz
  exact n (e ap)

namespace StationaryHair
variable {R k d₀ p₀ p₁ l B₀ U₀ g γ lam μ : ℝ} {d s Z φ p τ : ℝ→ℝ}
variable (H : StationaryHair R k d₀ p₀ p₁ l B₀ U₀ g γ d s Z φ p τ)
include H

theorem simultaneous_source_witness (F : GeometricRates d s Z φ p) (gp : 0<γ) (lp : 0<lam) (mp : 0<μ) (κ : ℝ) :
    let U:=H.normalizedChannel lam 1 0;let V:=H.normalizedChannel lam 0 1
    ∃z : ℂ,0<z.re ∧ (fixedMatrix U V).det z≠0 ∧ (mixedMatrix U V κ μ).det z≠0 :=by
  obtain ⟨U,u,cu⟩:=H.local_canonical_readings F gp.le lp (z₀:=I) (by simp) I_ne_zero 1 0
  obtain ⟨V,v,cv⟩:=H.local_canonical_readings F gp.le lp (z₀:=I) (by simp) I_ne_zero 0 1
  have E:=H.readings_plane mp I_ne_zero cu.self_of_nhds cv.self_of_nhds
  have G:=H.optical_background F mp
  have fd:(fixedMatrix U V).IsAnalyticAt I:=⟨u.m,v.m,u.alpha,v.alpha⟩
  have fx:(mixedMatrix U V κ μ).IsAnalyticAt I:=⟨u.m,v.m,(BoundaryChannels.all_stress_analytic u γ lam 0 0 κ μ).2.2,
    (BoundaryChannels.all_stress_analytic v γ lam 0 0 κ μ).2.2⟩
  have D:(fixedMatrix U V).det I≠0:=E.Dirichlet_det G gp lp I_re I_ne_zero
  have X:(mixedMatrix U V κ μ).det I≠0:=E.all_real_Robin_det G gp lp I_re I_ne_zero κ
  have near:∀ᶠ z in 𝓝 I,H.PhysicalReadings lam z 1 0 (U.readings z) ∧ H.PhysicalReadings lam z 0 1 (V.readings z) ∧
      (fixedMatrix U V).det z≠0 ∧ (mixedMatrix U V κ μ).det z≠0:=
    cu.and (cv.and ((SpectralMatrix.det_analytic fd).continuousAt.eventually_ne D |>.and ((SpectralMatrix.det_analytic fx).continuousAt.eventually_ne X)))
  have c:Tendsto (fun t : ℝ=>I+(t:ℂ)) (𝓝[>]0) (𝓝 I):=by
    simpa using ((continuous_ofReal.tendsto 0).const_add I).mono_left nhdsWithin_le_nhds
  obtain ⟨r,A,hr⟩:=((c.eventually near).and (self_mem_nhdsWithin : ∀ᶠ r : ℝ in 𝓝[>]0,0<r)).exists
  let z:=I+(r:ℂ);have zp:0<z.re:=by simpa [z] using hr
  obtain ⟨p,q,d₁,d₂⟩:=A
  have a:H.globalReadings lam 1 0 z=U.readings z:=H.unique_boundary_readings lp zp.le (H.own_readings ⟨_,p⟩) p
  have b:H.globalReadings lam 0 1 z=V.readings z:=H.unique_boundary_readings lp zp.le (H.own_readings ⟨_,q⟩) q
  refine ⟨z,zp,?_,?_⟩ <;> dsimp only [normalizedChannel,fromReadings,fixedMatrix,mixedMatrix,SpectralMatrix.det,BoundaryChannels.source,BoundaryChannels.betaAt] <;>
    rw [a,b] <;> assumption

theorem global_isolated_source_zeros (F : GeometricRates d s Z φ p) (gp : 0<γ) (lp : 0<lam) (mp : 0<μ) (κ : ℝ)
    {z : ℂ} (hz : 0<z.re) :
    let U:=H.normalizedChannel lam 1 0;let V:=H.normalizedChannel lam 0 1
    ∀ᶠ y in 𝓝[≠]z,(fixedMatrix U V).det y≠0 ∧ (mixedMatrix U V κ μ).det y≠0 :=by
  let U:=H.normalizedChannel lam 1 0;let V:=H.normalizedChannel lam 0 1
  obtain ⟨a,ap,ds,ms⟩:=H.simultaneous_source_witness F gp lp mp κ
  have A:AnalyticOnNhd ℂ (fixedMatrix U V).det {y : ℂ|0<y.re}:=by
    intro y p
    have u:=(H.global_channel_physical F gp.le lp 1 0 p).1;have v:=(H.global_channel_physical F gp.le lp 0 1 p).1
    exact SpectralMatrix.det_analytic ⟨u.m,v.m,u.alpha,v.alpha⟩
  have B:AnalyticOnNhd ℂ (mixedMatrix U V κ μ).det {y : ℂ|0<y.re}:=by
    intro y p
    have u:=(H.global_channel_physical F gp.le lp 1 0 p).1;have v:=(H.global_channel_physical F gp.le lp 0 1 p).1
    exact SpectralMatrix.det_analytic ⟨u.m,v.m,(BoundaryChannels.all_stress_analytic u γ lam 0 0 κ μ).2.2,
      (BoundaryChannels.all_stress_analytic v γ lam 0 0 κ μ).2.2⟩
  exact (discrete_from_one_witness A ap ds hz).and (discrete_from_one_witness B ap ms hz)

end StationaryHair
#print axioms StationaryHair.global_isolated_source_zeros
end AdS4CFT3.Scalar.Thermal.Polar.Flux.Window
