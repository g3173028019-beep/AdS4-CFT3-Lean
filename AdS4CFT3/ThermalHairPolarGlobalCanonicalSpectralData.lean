import AdS4CFT3.ThermalHairPolarUniqueBoundaryCoordinates

/-!
# One globally defined holomorphic polar boundary map on Re z>0

The finite-radius and horizon constructions supplied local Banach
holomorphic families. Independently choosing such families at every
frequency does not make a global response function. Here five
boundary readings are *defined by physical realization*. Distinct
charts/coefficient fillings give the same tuple. Local analytic
coordinates therefore agree with that value on an open neighborhood
and assemble into a genuine global holomorphic map. At this stage it
is the normalized incoming-to-boundary matrix, prior to source
inversion; a pole-free finite-hair upper half-plane is not implied.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux.Window
open Set Filter Complex Frequency FiniteTransfer
open scoped Topology

namespace StationaryHair
variable {R k d₀ p₀ p₁ l B₀ U₀ g γ lam : ℝ} {d s Z φ p τ : ℝ→ℝ}
variable (H : StationaryHair R k d₀ p₀ p₁ l B₀ U₀ g γ d s Z φ p τ)
include H

theorem local_canonical_readings (F : GeometricRates d s Z φ p) (gp : 0≤γ) (lp : 0<lam)
    {z₀ : ℂ} (hz : 0≤z₀.re) (nz : z₀≠0) (C V : ℂ) :
    ∃U : BoundaryChannels,U.IsAnalyticAt z₀ ∧ ∀ᶠ z in 𝓝 z₀,H.PhysicalReadings lam z C V (U.readings z) :=by
  let b:=R+1;have rb:R<b:=lt_add_one R
  obtain ⟨G,t,rt,tb,all⟩:=from_true_horizon_limits H.tip rb (γ:=γ) lp hz
  let a:=(R+t)/2;have ea:a∈Ioo R t:=by dsimp [a];constructor <;> linarith
  let x:Domain R t:=⟨a,Ioo_subset_Icc_self ea⟩
  let X:=H.chart a ea.1
  have D:=H.exterior_density a ea.1
  have K:=true_slab H.tip G tb H.density H.background H.field H.clock
  have rank:=local_rank_disk H.tip G rt tb H.density gp lp (exterior_thermal_geometry H.tip H.density H.background).1 hz
  obtain ⟨S,j,E⟩:=all C V
  let v:=spectralJet S x s τ
  have vj:AnalyticAt ℂ v z₀:=real_ingoing_jet_analytic j x (s x) (τ x)
  let U:=X.seedChannels γ lam v
  refine ⟨U,(X.five_counterterm_channels D F (lam:=lam) vj).1,?_⟩
  filter_upwards [rank,E,vj.eventually_analyticAt,continuousAt_id.eventually_ne nz] with z l A j₀ n
  obtain ⟨w,W⟩:=admitted_existence rt ea X K n l A.1
  have ext:ExteriorRegular k (canonicalSlab H.tip G) g γ lam d s Z φ p τ C V z w:=⟨t,rt,tb,W⟩
  obtain ⟨field,P,pc,near⟩:=W
  have pS:=A.2 P pc
  have m:w a=v z:=by rw [near ea,pS];exact sample_inside rt.le s τ S z x
  obtain ⟨mt,bf,_⟩:=X.boundaries_at_center ea.1 D F j₀ m field (μ:=1) zero_lt_one
  refine ⟨b,G,w,ext,mt,?_⟩
  change BFPacket _ _ _ _ (U.alpha z) (U.beta z)
  have v0:U.betaAt 1 z=U.beta z:=by simp [BoundaryChannels.betaAt]
  rw [←v0];exact bf

def globalReadings (lam : ℝ) (C V : ℂ) (z : ℂ) : Cell:=by
  classical
  exact if h:∃q,H.PhysicalReadings lam z C V q then Classical.choose h else 0

theorem own_readings {C V z : ℂ} (e : ∃q,H.PhysicalReadings lam z C V q) :
    H.PhysicalReadings lam z C V (H.globalReadings lam C V z) :=by
  unfold globalReadings;rw [dif_pos e];exact Classical.choose_spec e

theorem global_incoming_holomorphic (F : GeometricRates d s Z φ p) (gp : 0≤γ) (lp : 0<lam) (C V : ℂ) :
    AnalyticOnNhd ℂ (H.globalReadings lam C V) {z : ℂ|0<z.re} ∧
      ∀z : ℂ,0<z.re → H.PhysicalReadings lam z C V (H.globalReadings lam C V z) :=by
  have go(z : ℂ)(hz : 0<z.re):AnalyticAt ℂ (H.globalReadings lam C V) z ∧ H.PhysicalReadings lam z C V (H.globalReadings lam C V z):=by
    have nz:z≠0:=fun e=>by simpa [e] using hz
    obtain ⟨U,A,local'⟩:=H.local_canonical_readings F gp lp hz.le nz C V
    have pos:∀ᶠ y : ℂ in 𝓝 z,0<y.re:=continuous_re.continuousAt.eventually (Ioi_mem_nhds hz)
    have eq:(H.globalReadings lam C V)=ᶠ[𝓝 z]U.readings:=by
      filter_upwards [pos,local'] with y hy p
      exact H.unique_boundary_readings lp hy.le (H.own_readings ⟨_,p⟩) p
    exact ⟨(BoundaryChannels.readings_analytic A).congr eq.symm,H.own_readings ⟨_,local'.self_of_nhds⟩⟩
  exact ⟨fun z h=>(go z h).1,fun z h=>(go z h).2⟩

end StationaryHair
#print axioms StationaryHair.local_canonical_readings
#print axioms StationaryHair.global_incoming_holomorphic
end AdS4CFT3.Scalar.Thermal.Polar.Flux.Window
