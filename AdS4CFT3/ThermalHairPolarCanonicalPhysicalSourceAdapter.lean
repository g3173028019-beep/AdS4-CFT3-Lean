import AdS4CFT3.ThermalHairPolarGlobalIncomingPlane
import AdS4CFT3.ThermalHairPolarDynamicNormalizedAnalyticFamily
import AdS4CFT3.ThermalHairPolarDynamicReducedTipAdapter
import AdS4CFT3.ThermalHairPolarNonextremalClockDivergence
import AdS4CFT3.ThermalHairPolarDynamicOpticalPhase

/-!
# Actual globally normalized advanced incoming family in the reduced physical chart

The historic global regular-advanced size/matter seed
construction gives two holomorphic columns of all five
metric/BF readings. This adapter specializes those
columns to the same concrete finite-haired background,
converts the geometric BF r^(3/2) weight to r sqrt r,
and derives canonical-phase decay and linear independence
from their true regular advanced tip normalization.
No abstract spectral family remains once the physical
background hypotheses of the two formulations agree.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux.Window
open Set Filter Complex Frequency FiniteTransfer
open DynamicChart DynamicChart.UVScale
open scoped Topology

def canonicalWeylProblem (R γ lam μ g:ℝ) (d s Z φ p:ℝ→ℝ):PhysicalWeylProblem:=
  ⟨R,γ,lam,μ,d,s,Z,p,fun r=>quarticPrime g (φ r),fun r=>quarticHessian g (φ r)⟩

theorem actual_BF_weight_convert {μ:ℝ} {s:ℝ→ℝ} {w:ℝ→Cell} {α β:ℂ}
    (X:BFPacket (reField (fun r=>Real.log (r/μ))) (reField (fun r=>r^(3/2:ℝ))) (reField s) w α β):
    BFPacket (dynBFLog μ) dynBFWeight (realLift s) w α β:=by
  constructor
  · apply X.response.congr'
    filter_upwards [eventually_ge_atTop (0:ℝ)] with r rp
    rw [dynBFWeight_rpow r rp] <;> rfl
  · apply X.normal.congr'
    filter_upwards [eventually_ge_atTop (0:ℝ)] with r rp
    rw [dynBFWeight_rpow r rp] <;> rfl

theorem TracedMode.toAdvancedPhysicalColumn {R γ lam μ g:ℝ} {d s Z φ p:ℝ→ℝ}
    {phase:ℝ→ℂ} {z m h j α β:ℂ} {w:ℝ→Cell} {a:ℝ→Advanced} {A:Advanced}
    (W:TracedMode R γ lam d s Z p (fun r=>quarticPrime g (φ r)) (fun r=>quarticHessian g (φ r))
      (fun r=>Real.log (r/μ)) (fun r=>r^(3/2:ℝ)) phase z m h j α β w a A):
    AdvancedPhysicalColumn (canonicalWeylProblem R γ lam μ g d s Z φ p) z m α β w phase a A:=by
  have tip:=tendsto_pi_nhds.mp W.horizon.regular
  exact ⟨W.physical,W.horizon.state,⟨tip 0,tip 1,tip 2,tip 3,tip 4⟩,
    ⟨h,j,W.geometry⟩,actual_BF_weight_convert W.scalar⟩

namespace StationaryHair
variable {R k d₀ p₀ p₁ l B₀ U₀ g γ lam μ : ℝ} {d s Z φ p τ : ℝ→ℝ}
variable (H : StationaryHair R k d₀ p₀ p₁ l B₀ U₀ g γ d s Z φ p τ)
include H

def canonicalReducedTip (B:WeylBackground (canonicalWeylProblem R γ lam μ g d s Z φ p)):
    ReducedPhysicalTip (canonicalWeylProblem R γ lam μ g d s Z φ p):=by
  have rlim:Tendsto (fun r:ℝ=>r-R) (𝓝[>]R) (𝓝 0):=by
    have C:Continuous (fun r:ℝ=>r-R):=continuous_id.sub continuous_const
    simpa only [sub_self] using (C.tendsto R).mono_left nhdsWithin_le_nhds
  have speed:Tendsto s (𝓝[>]R) (𝓝 0):=by
    apply (show Tendsto (fun r=>s r/(r-R)*(r-R)) (𝓝[>]R) (𝓝 0) by
      simpa only [mul_zero] using H.tip.speedRatio.mul rlim).congr'
    filter_upwards [self_mem_nhdsWithin] with r hr
    exact div_mul_cancel₀ _ (sub_ne_zero.mpr (show R<r from hr).ne')
  have ztip:Tendsto Z (𝓝[>]R) (𝓝 k):=by
    apply (show Tendsto (fun r=>deriv s r+s r*(deriv d r/d r)) (𝓝[>]R) (𝓝 k) by
      simpa only [zero_mul,add_zero] using H.tip.normalSpeed.add (speed.mul H.tip.density)).congr'
    filter_upwards [self_mem_nhdsWithin] with r hr
    exact (H.density.redshift r hr).symm
  exact ReducedPhysicalTip.fromNonextremalRealLimits B H.tip.lapseTipPos H.tip.gravity
    H.tip.lapseTip speed ztip H.tip.scalarTip H.tip.potentialTip

theorem normalized_physical_pair_at_frequency (F:GeometricRates d s Z φ p)
    (B:WeylBackground (canonicalWeylProblem R γ lam μ g d s Z φ p)) {z:ℂ} (hz:0<z.re):
    let U:=H.normalizedChannel lam 1 0
    let V:=H.normalizedChannel lam 0 1
    ∃S:NormalizedAdvancedPair (canonicalWeylProblem R γ lam μ g d s Z φ p) z,
      (∀i,S.m i=(![U.m z,V.m z]:Fin 2→ℂ) i)∧
      (∀i,S.α i=(![U.alpha z,V.alpha z]:Fin 2→ℂ) i)∧
      (∀i,S.β i=(![U.betaAt μ z,V.betaAt μ z]:Fin 2→ℂ) i):=by
  let U:=H.normalizedChannel lam 1 0
  let V:=H.normalizedChannel lam 0 1
  have nz:z≠0:=by intro e;rw [e,Complex.zero_re] at hz;exact lt_irrefl _ hz
  obtain ⟨w₀,a₀,A₀,c₀,v₀,W₀⟩:=H.physical_trace_from_reading B.mupos nz
    (H.global_channel_physical F B.gpos.le B.lampos 1 0 hz).2
  obtain ⟨w₁,a₁,A₁,c₁,v₁,W₁⟩:=H.physical_trace_from_reading B.mupos nz
    (H.global_channel_physical F B.gpos.le B.lampos 0 1 hz).2
  let T:=H.canonicalReducedTip B
  let phase:=fun r:ℝ=>Complex.exp (z*(τ r:ℂ))
  have clock:=true_nonextremal_optical_clock_atBot H.tip.gravity H.tip.speed H.tip.speedRatio H.clock
  have decay:Tendsto phase (𝓝[>]R) (𝓝 0):=actual_optical_factor_zero clock hz
  have nonzero:∀ᶠ r in 𝓝[>]R,phase r≠0:=Eventually.of_forall (fun r=>Complex.exp_ne_zero _)
  let w:Fin 2→ℝ→Cell:=![w₀,w₁]
  let a:Fin 2→ℝ→Advanced:=![a₀,a₁]
  let A:Fin 2→Advanced:=![A₀,A₁]
  let m:Fin 2→ℂ:=![U.m z,V.m z]
  let α:Fin 2→ℂ:=![U.alpha z,V.alpha z]
  let β:Fin 2→ℂ:=![U.betaAt μ z,V.betaAt μ z]
  have packet(i:Fin 2):AdvancedPhysicalColumn (canonicalWeylProblem R γ lam μ g d s Z φ p)
      z (m i) (α i) (β i) (w i) phase (a i) (A i):=by
    fin_cases i
    · exact TracedMode.toAdvancedPhysicalColumn W₀
    · exact TracedMode.toAdvancedPhysicalColumn W₁
  let S:=normalized_advanced_pair_of_columns T nz w m α β phase nonzero decay a A packet c₀ c₁ v₀ v₁
  exact ⟨S,fun _=>rfl,fun _=>rfl,fun _=>rfl⟩

theorem canonical_actual_analytic_family (F:GeometricRates d s Z φ p)
    (B:WeylBackground (canonicalWeylProblem R γ lam μ g d s Z φ p)):
    let U:=H.normalizedChannel lam 1 0
    let V:=H.normalizedChannel lam 0 1
    ∃S:NormalizedAnalyticAdvancedSource (canonicalWeylProblem R γ lam μ g d s Z φ p),
      S.m 0=U.m ∧ S.m 1=V.m ∧ S.α 0=U.alpha ∧ S.α 1=V.alpha ∧
        S.β 0=U.betaAt μ ∧ S.β 1=V.betaAt μ:=by
  let U:=H.normalizedChannel lam 1 0
  let V:=H.normalizedChannel lam 0 1
  let m:Fin 2→ℂ→ℂ:=![U.m,V.m]
  let α:Fin 2→ℂ→ℂ:=![U.alpha,V.alpha]
  let β:Fin 2→ℂ→ℂ:=![U.betaAt μ,V.betaAt μ]
  choose seed read using fun z (hz:0<z.re)=>H.normalized_physical_pair_at_frequency F B (z:=z) hz
  have UA(z:ℂ)(hz:0<z.re):U.IsAnalyticAt z:=(H.global_channel_physical F B.gpos.le B.lampos 1 0 hz).1
  have VA(z:ℂ)(hz:0<z.re):V.IsAnalyticAt z:=(H.global_channel_physical F B.gpos.le B.lampos 0 1 hz).1
  refine ⟨⟨seed,m,α,β,?_,?_,?_,?_,?_,?_⟩,rfl,rfl,rfl,rfl,rfl,rfl⟩
  · intro i z hz;fin_cases i <;> first | exact (UA z hz).m | exact (VA z hz).m
  · intro i z hz;fin_cases i <;> first | exact (UA z hz).alpha | exact (VA z hz).alpha
  · intro i z hz;fin_cases i
    · exact (UA z hz).beta.add (analyticAt_const.mul (UA z hz).alpha)
    · exact (VA z hz).beta.add (analyticAt_const.mul (VA z hz).alpha)
  · intro z hz i;exact (read z hz).1 i
  · intro z hz i;exact (read z hz).2.1 i
  · intro z hz i;exact (read z hz).2.2 i

end StationaryHair
#print axioms StationaryHair.canonical_actual_analytic_family
end AdS4CFT3.Scalar.Thermal.Polar.Flux.Window
