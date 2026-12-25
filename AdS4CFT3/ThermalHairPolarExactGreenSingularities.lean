import AdS4CFT3.ThermalHairPolarMultipleZerosAreVisible
import AdS4CFT3.ThermalHairPolarAbelIncomingObservable
import AdS4CFT3.ThermalHairPolarGlobalMeromorphicStress

/-!
# The poles of the full retarded matrix are exactly the regular polar modes

The boundary Abel map has no invisible ordinary solution. Apply this
to the *canonical* horizon-normalized modes at every point of the
growth half-plane. Even a multiple source zero cannot be removable
in every physical observable for both source drives: at least one
whole driven stress-plus-scalar column has no finite punctured
limit. This does not specify which individual correlator sees any
given mode or make its pole simple.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux.Window
open Set Filter Complex
open scoped Topology

namespace StationaryHair
variable {R k d₀ p₀ p₁ l B₀ U₀ g γ lam μ : ℝ} {d s Z φ p τ : ℝ→ℝ}
variable (H : StationaryHair R k d₀ p₀ p₁ l B₀ U₀ g γ d s Z φ p τ)
include H

theorem no_silent_canonical_tip (F : GeometricRates d s Z φ p) (gp : 0≤γ) (lp : 0<lam)
    {z : ℂ} (hz : 0<z.re) :
    Abel.separates (H.normalizedChannel lam 1 0) (H.normalizedChannel lam 0 1) z :=by
  let U:=H.normalizedChannel lam 1 0;let V:=H.normalizedChannel lam 0 1
  intro c v zero
  have M:c*U.m z+v*V.m z=0:=congrFun zero 2
  have J:c*U.j z+v*V.j z=0:=congrFun zero 1
  have D:c*U.h z+v*V.h z=0:=congrFun zero 0
  have B:c*U.beta z+v*V.beta z=0:=congrFun zero 3
  have A:c*U.alpha z+v*V.alpha z=0:=congrFun zero 4
  have P:=(H.global_incoming_holomorphic F gp lp c v).2 z hz
  have e:=H.canonical_two_column_formula F gp lp hz c v
  have w0:H.globalReadings lam c v z=0:=by
    rw [e];funext i;fin_cases i
    · exact M
    · exact D
    · exact J
    · exact A
    · exact B
  rw [w0] at P
  let N:BoundaryChannels:=fromReadings (fun _=>0)
  have q:H.PhysicalReadings lam z c v (N.readings z):=by
    change H.PhysicalReadings lam z c v ((fromReadings (fun _=>0)).readings z)
    rw [readings_fromReadings];exact P
  obtain ⟨w,a,t,tc,tv,W⟩:=H.physical_trace_from_reading (μ:=1) zero_lt_one (fun e=>by simpa [e] using hz) q
  have beta:BFPacket (reField (fun r=>Real.log (r/1))) (reField (fun r=>r^(3/2:ℝ))) (reField s) w 0 0:=by simpa [N,fromReadings,BoundaryChannels.betaAt] using W.scalar
  have van:=Abel.physical_no_silent_wave H.chart H.exterior_density F W.physical W.geometry beta
  have t₀:=Schwarz.tip_of_zero_physical_state W.horizon van
  rwa [tc,tv] at t₀

def notRemovable (M : SpectralMatrix) (U V : ℂ→Cell) (z : ℂ) :=
  (¬∃L : Cell,Tendsto (M.tensor U V 1 0) (𝓝[≠]z) (𝓝 L)) ∨ (¬∃L : Cell,Tendsto (M.tensor U V 0 1) (𝓝[≠]z) (𝓝 L))

theorem actual_all_mode_poles (F : GeometricRates d s Z φ p) (gp : 0<γ) (lp : 0<lam) (mp : 0<μ)
    (κ : ℝ) (A B : ℂ) {z : ℂ} (hz : 0<z.re) :
    let U:=H.normalizedChannel lam 1 0;let V:=H.normalizedChannel lam 0 1
    (H.admittedMode lam μ none z → notRemovable (fixedMatrix U V) (U.dirFields γ lam A B μ) (V.dirFields γ lam A B μ) z) ∧
    (H.admittedMode lam μ (some κ) z → notRemovable (mixedMatrix U V κ μ) (U.mixFields γ lam A B κ μ) (V.mixFields γ lam A B κ μ) z) :=by
  let U:=H.normalizedChannel lam 1 0;let V:=H.normalizedChannel lam 0 1
  have u:=(H.global_channel_physical F gp.le lp 1 0 hz).1;have v:=(H.global_channel_physical F gp.le lp 0 1 hz).1
  have a:=BoundaryChannels.all_stress_analytic u γ lam A B κ μ;have b:=BoundaryChannels.all_stress_analytic v γ lam A B κ μ
  have d:(fixedMatrix U V).IsAnalyticAt z:=⟨u.m,v.m,u.alpha,v.alpha⟩
  have m:(mixedMatrix U V κ μ).IsAnalyticAt z:=⟨u.m,v.m,a.2.2,b.2.2⟩
  have obs:=Abel.true_output_visibility U V (H.no_silent_canonical_tip F gp.le lp hz) γ lam A B κ μ
  have modes:=H.all_admitted_source_zeros F gp.le lp μ κ hz
  have e:=H.global_isolated_source_zeros F gp lp mp κ hz
  exact ⟨fun p=>SpectralMatrix.visible_at_any_order d a.1.continuousAt b.1.continuousAt (modes.1.mpr p) (e.mono fun _ q=>q.1) obs.1,
    fun p=>SpectralMatrix.visible_at_any_order m a.2.1.continuousAt b.2.1.continuousAt (modes.2.mpr p) (e.mono fun _ q=>q.2) obs.2⟩

end StationaryHair
#print axioms StationaryHair.actual_all_mode_poles
end AdS4CFT3.Scalar.Thermal.Polar.Flux.Window
