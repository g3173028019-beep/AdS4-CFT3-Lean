import AdS4CFT3.ThermalHairPolarRegularHairIncomingFamily
import AdS4CFT3.ThermalHairPolarOpticalEndFromRates
import AdS4CFT3.ThermalHairPolarAbelIncomingObservable

/-!
# The analytic normalized polar tensor is the response of actual black-hole waves

At every nonzero real oscillatory frequency, for regular finite
scalar hair and a nonconstant harmonic on the compact hyperbolic
section, there is an open complex disk with a genuine ingoing
Einstein–KG solution for *every* metric/scalar drive. Its renormalized
four stress and scalar components are the holomorphic matrix response,
with either fixed BF source or a real mixed coupling in the physical
finite-part scale. The two unit horizon seeds are constructed inside
this theorem. The uniqueness below is of their two coefficients,
not a completeness assertion about arbitrarily rough horizon data.
Off the real axis simple source zeros have a visible residue; no claim
is made that all modes are stable for every background and Robin sign.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux.Window
open Set Filter Complex
open scoped Topology

structure GenuineResponse (R g γ lam μ : ℝ) (d s Z φ p τ : ℝ→ℝ) (κ A B m j z : ℂ)
    (U V : BoundaryChannels) : Prop where
  fixed_regular : (fixedMatrix U V).det z≠0
  mixed_regular : (mixedMatrix U V κ μ).det z≠0
  fixed_analytic : AnalyticAt ℂ ((fixedMatrix U V).tensor (U.dirFields γ lam A B μ) (V.dirFields γ lam A B μ) m j) z
  mixed_analytic : AnalyticAt ℂ ((mixedMatrix U V κ μ).tensor (U.mixFields γ lam A B κ μ) (V.mixFields γ lam A B κ μ) m j) z
  fixed_mode : ∃K : BoundaryChannels,AtFrequency R g γ lam μ d s Z φ p τ z K ∧ K.m z=m ∧ K.alpha z=j ∧
    K.dirFields γ lam A B μ z=(fixedMatrix U V).tensor (U.dirFields γ lam A B μ) (V.dirFields γ lam A B μ) m j z
  mixed_mode : ∃K : BoundaryChannels,AtFrequency R g γ lam μ d s Z φ p τ z K ∧ K.m z=m ∧ K.source κ μ z=j ∧
    K.mixFields γ lam A B κ μ z=(mixedMatrix U V κ μ).tensor (U.mixFields γ lam A B κ μ) (V.mixFields γ lam A B κ μ) m j z
  fixed_unique : ∃! q : ℂ × ℂ, U.m z*q.1+V.m z*q.2=m ∧ U.alpha z*q.1+V.alpha z*q.2=j
  mixed_unique : ∃! q : ℂ × ℂ, U.m z*q.1+V.m z*q.2=m ∧ U.source κ μ z*q.1+V.source κ μ z*q.2=j

namespace StationaryHair
variable {R k d₀ p₀ p₁ l B₀ U₀ g γ lam μ : ℝ} {d s Z φ p τ : ℝ→ℝ}
variable (H : StationaryHair R k d₀ p₀ p₁ l B₀ U₀ g γ d s Z φ p τ)
include H

theorem optical_background (F : GeometricRates d s Z φ p) (mp : 0<μ) :
    RealBackground R d₀ k p₀ B₀ d s Z p (fun r=>quarticPrime g (φ r)) (fun r=>Real.log (r/μ)) (fun r=>r^(3/2:ℝ)) :=
  ⟨H.background,true_optical_horizon H.tip H.density H.background,
    true_optical_infinity F H.background,actual_log_scale mp,H.tip.lapseTipPos⟩

theorem normalized_stress_is_physical {b : ℝ} (rb : R<b) (F : GeometricRates d s Z φ p) (gp : 0<γ) (lp : 0<lam)
    (mp : 0<μ) {z₀ : ℂ} (iz : z₀.re=0) (nz : z₀≠0) (κ : ℝ) (A B : ℂ) :
    ∃U V : BoundaryChannels,∃ε : ℝ,0<ε ∧ ∀z∈Metric.ball z₀ ε,∀m j : ℂ,
      GenuineResponse R g γ lam μ d s Z φ p τ κ A B m j z U V :=by
  obtain ⟨a,e,v,u,j,h,W⟩:=H.genuine_frequency_pair rb gp.le lp iz.ge nz
  let G:=H.chart a e.1
  let U:=G.seedChannels γ lam v;let V:=G.seedChannels γ lam u
  obtain ⟨S,T,sc,sv,tc,tv⟩:=W.self_of_nhds
  obtain ⟨ε,ep,all⟩:=true_normalized_disk G e.1 (H.exterior_density a e.1) F iz nz gp lp mp
    (H.optical_background F mp) j h S T sc sv tc tv κ A B
  have pair:=physical_columns_in_germ G e.1 (H.exterior_density a e.1) F mp j h W
  obtain ⟨δ,dp,local'⟩:=Metric.mem_nhds_iff.mp pair
  refine ⟨U,V,min ε δ,lt_min ep dp,?_⟩
  intro z hz m n
  have b:=Metric.mem_ball.mp hz
  obtain ⟨pm,pd,J⟩:=all z (Metric.mem_ball.mpr (b.trans_le (min_le_left ..)))
  obtain ⟨s,t⟩:=local' (Metric.mem_ball.mpr (b.trans_le (min_le_right ..)))
  obtain ⟨X,Y⟩:=realizes_both_ensembles s t A B κ m n
  exact ⟨pd,pm,(J m n).2,(J m n).1,X pd,Y pm,(fixedMatrix U V).solve_sources pd m n,(mixedMatrix U V κ μ).solve_sources pm m n⟩

theorem physical_simple_zero_alternative {b : ℝ} (rb : R<b) (F : GeometricRates d s Z φ p) (gp : 0≤γ) (lp : 0<lam)
    (mp : 0<μ) {z₀ : ℂ} (hz : 0≤z₀.re) (nz : z₀≠0) (κ A B : ℂ) :
    ∃U V : BoundaryChannels, U.IsAnalyticAt z₀ ∧ V.IsAnalyticAt z₀ ∧
      (∀ᶠ z in 𝓝 z₀,AtFrequency R g γ lam μ d s Z φ p τ z U ∧ AtFrequency R g γ lam μ d s Z φ p τ z V) ∧
      Abel.VisiblePole (fixedMatrix U V) (U.dirFields γ lam A B μ) (V.dirFields γ lam A B μ) z₀ ∧
      Abel.VisiblePole (mixedMatrix U V κ μ) (U.mixFields γ lam A B κ μ) (V.mixFields γ lam A B κ μ) z₀ :=by
  obtain ⟨a,e,v,u,j,h,W⟩:=H.genuine_frequency_pair rb gp lp hz nz
  let G:=H.chart a e.1
  obtain ⟨S,T,sc,sv,tc,tv⟩:=W.self_of_nhds
  have D:=H.exterior_density a e.1
  have P:=Abel.incoming_poles_visible H.chart H.exterior_density F e.1 j h S T sc sv tc tv A B κ μ
  exact ⟨G.seedChannels γ lam v,G.seedChannels γ lam u,(G.five_counterterm_channels D F (lam:=lam) j).1,
    (G.five_counterterm_channels D F (lam:=lam) h).1,physical_columns_in_germ G e.1 D F mp j h W,P⟩

end StationaryHair
#print axioms StationaryHair.normalized_stress_is_physical
#print axioms StationaryHair.physical_simple_zero_alternative
end AdS4CFT3.Scalar.Thermal.Polar.Flux.Window
