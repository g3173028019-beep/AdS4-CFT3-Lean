import AdS4CFT3.ThermalHairPolarGlobalCanonicalSpectralData

/-!
# Local static holomorphic extension of the actual canonical advanced readings

The archived horizon analytic germ and true finite-radius
/ UV counterterm transfer both apply at z₀=0. The only
frequency restriction in their physical identification
is the divided nonstatic OnShell equation; use a punctured
neighborhood for that identification, not for the
analyticity of the readout. This constructs the germ of
the actual canonical incoming source matrix through zero,
without identifying the full physical static response
with a dynamical zero-frequency limit.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux.Window
open Set Filter Complex Frequency FiniteTransfer
open scoped Topology

namespace StationaryHair
variable {R k d₀ p₀ p₁ l B₀ U₀ g γ lam : ℝ} {d s Z φ p τ : ℝ→ℝ}
variable (H : StationaryHair R k d₀ p₀ p₁ l B₀ U₀ g γ d s Z φ p τ)
include H

theorem local_static_canonical_readings (F : GeometricRates d s Z φ p) (gp : 0≤γ) (lp : 0<lam)
    (C V : ℂ) :
    ∃U : BoundaryChannels,U.IsAnalyticAt 0 ∧
      ∀ᶠ z : ℂ in 𝓝[≠] (0:ℂ),H.PhysicalReadings lam z C V (U.readings z) :=by
  let b:=R+1
  have rb:R<b:=lt_add_one R
  obtain ⟨G,t,rt,tb,all⟩:=from_true_horizon_limits H.tip rb (γ:=γ) lp (z₀:=0) (by norm_num)
  let a:=(R+t)/2
  have ea:a∈Ioo R t:=by dsimp [a];constructor <;> linarith
  let x:Domain R t:=⟨a,Ioo_subset_Icc_self ea⟩
  let X:=H.chart a ea.1
  have D:=H.exterior_density a ea.1
  have K:=true_slab H.tip G tb H.density H.background H.field H.clock
  have rank:=local_rank_disk H.tip G rt tb H.density gp lp
    (exterior_thermal_geometry H.tip H.density H.background).1 (z₀:=0) (by norm_num)
  obtain ⟨S,j,E⟩:=all C V
  let v:=spectralJet S x s τ
  have vj:AnalyticAt ℂ v 0:=real_ingoing_jet_analytic j x (s x) (τ x)
  let U:=X.seedChannels γ lam v
  refine ⟨U,(X.five_counterterm_channels D F (lam:=lam) vj).1,?_⟩
  filter_upwards [rank.filter_mono nhdsWithin_le_nhds,E.filter_mono nhdsWithin_le_nhds,
    vj.eventually_analyticAt.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin]
    with z rankz Az jz nonzero
  have n:z≠0:=nonzero
  obtain ⟨w,W⟩:=admitted_existence rt ea X K n rankz Az.1
  have exterior:ExteriorRegular k (canonicalSlab H.tip G) g γ lam d s Z φ p τ C V z w:=⟨t,rt,tb,W⟩
  obtain ⟨field,P,pc,near⟩:=W
  have unique:=Az.2 P pc
  have m:w a=v z:=by rw [near ea,unique];exact sample_inside rt.le s τ S z x
  obtain ⟨mt,bf,_⟩:=X.boundaries_at_center ea.1 D F jz m field (μ:=1) zero_lt_one
  refine ⟨b,G,w,exterior,mt,?_⟩
  change BFPacket _ _ _ _ (U.alpha z) (U.beta z)
  have β:U.betaAt 1 z=U.beta z:=by simp [BoundaryChannels.betaAt]
  rw [←β]
  exact bf

theorem global_incoming_static_germ (F : GeometricRates d s Z φ p) (gp : 0≤γ) (lp : 0<lam)
    (C V : ℂ):
    ∃U:BoundaryChannels,U.IsAnalyticAt 0 ∧
      ∀ᶠ z:ℂ in 𝓝 (0:ℂ),0<z.re→H.globalReadings lam C V z=U.readings z:=by
  obtain ⟨U,A,E⟩:=H.local_static_canonical_readings F gp lp C V
  refine ⟨U,A,?_⟩
  have eq:∀ᶠ z:ℂ in 𝓝 (0:ℂ),z≠0→H.PhysicalReadings lam z C V (U.readings z):=
    eventually_nhdsWithin_iff.mp E
  filter_upwards [eq] with z h zp
  have zn:z≠0:=by intro e;rw [e,Complex.zero_re] at zp;exact lt_irrefl _ zp
  have P:=h zn
  exact H.unique_boundary_readings lp zp.le (H.own_readings ⟨_,P⟩) P

theorem canonical_source_determinants_static_extension (F : GeometricRates d s Z φ p)
    (gp : 0≤γ) (lp : 0<lam) (μ κ:ℝ):
    ∃D N:ℂ→ℂ,AnalyticAt ℂ D 0 ∧ AnalyticAt ℂ N 0 ∧
      (∀ᶠ z:ℂ in 𝓝 (0:ℂ),0<z.re→
        let u:=H.globalReadings lam 1 0 z
        let v:=H.globalReadings lam 0 1 z
        D z=u 0*v 3-v 0*u 3 ∧
        N z=u 0*(v 4+(Real.log μ:ℂ)*v 3)-v 0*(u 4+(Real.log μ:ℂ)*u 3)) ∧
      AnalyticAt ℂ (fun z=>(κ:ℂ)*D z-N z) 0:=by
  obtain ⟨U,UA,UE⟩:=H.global_incoming_static_germ F gp lp 1 0
  obtain ⟨V,VA,VE⟩:=H.global_incoming_static_germ F gp lp 0 1
  let D:=fun z=>U.m z*V.alpha z-V.m z*U.alpha z
  let N:=fun z=>U.m z*(V.beta z+(Real.log μ:ℂ)*V.alpha z)-
      V.m z*(U.beta z+(Real.log μ:ℂ)*U.alpha z)
  have DA:AnalyticAt ℂ D 0:=(UA.m.mul VA.alpha).sub (VA.m.mul UA.alpha)
  have NA:AnalyticAt ℂ N 0:=(UA.m.mul (VA.beta.add (analyticAt_const.mul VA.alpha))).sub
    (VA.m.mul (UA.beta.add (analyticAt_const.mul UA.alpha)))
  refine ⟨D,N,DA,NA,?_,(analyticAt_const.mul DA).sub NA⟩
  filter_upwards [UE,VE] with z u v hz
  rw [u hz,v hz]
  constructor <;> rfl

end StationaryHair
#print axioms StationaryHair.canonical_source_determinants_static_extension
end AdS4CFT3.Scalar.Thermal.Polar.Flux.Window
