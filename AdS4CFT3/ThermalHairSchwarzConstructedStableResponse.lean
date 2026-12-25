import AdS4CFT3.ThermalHairSchwarzActualHorizonSeedData
import AdS4CFT3.ThermalHairPolarRegularHairIncomingFamily
import AdS4CFT3.ThermalHairSchwarzBFSpectralRegion

/-!
# Constructed, not prescribed, two-source response throughout known stable regions

Use the actual temperature, tortoise integral, lapse, BF mass and
global regular horizon data of the hyperbolic vacuum. At every growth
frequency the same holomorphic columns now give its physical source
determinant, not an arbitrary two-plane to which the energy argument
would apply. The mixed real-Robin singularities can only lie on the
imaginary physical frequency axis; standard BF singularities further
require the strict slow, cold, subthreshold window.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux.Schwarz
open Set Filter Complex Window Frequency
open scoped Topology

def exactStationary {R : ℝ} (rp : 0<R) (hot : 1<3*R^2) (g γ : ℝ) :
    StationaryHair R (drift R R) 1 0 0 0 0 (-(9/4)) g γ (fun _=>1) (f R) (drift R)
      (fun _=>0) (fun _=>0) (optical R) :=by
  refine ⟨?_,bald_density_from_horizon rp hot γ,?_,fun r _=>hasDerivAt_const _ _,optical_jet rp hot⟩
  · simpa [quarticPrime,quarticHessian]
      using bald_horizon_limits rp hot
  · simpa [quarticPrime]
      using bald_radial_background rp hot

def ActualPair (R g γ lam μ : ℝ) (z : ℂ) (U V : BoundaryChannels) :=
  VacuumPlane R γ lam μ z (realizedSources U V μ z) ∧
    AtFrequency R g γ lam μ (fun _=>1) (f R) (drift R) (fun _=>0) (fun _=>0) (optical R) z U ∧
    AtFrequency R g γ lam μ (fun _=>1) (f R) (drift R) (fun _=>0) (fun _=>0) (optical R) z V

theorem actual_vacuum_pencil {R γ lam μ : ℝ} (rp : 0<R) (hot : 1<3*R^2) (gp : 0≤γ) (lp : 0<lam) (mp : 0<μ)
    (g : ℝ) {z₀ : ℂ} (hz : 0≤z₀.re) (nz : z₀≠0) :
    ∃U V : BoundaryChannels,U.IsAnalyticAt z₀ ∧ V.IsAnalyticAt z₀ ∧ ∀ᶠ z in 𝓝 z₀,ActualPair R g γ lam μ z U V :=by
  let H:=exactStationary rp hot g γ
  obtain ⟨a,e,v,u,j,h,W⟩:=H.genuine_frequency_pair (b:=R+1) (lt_add_one R) gp lp hz nz
  let G:=H.chart a e.1
  let D:=H.exterior_density a e.1;have F:=physical_rates R
  let U:=G.seedChannels γ lam v;let V:=G.seedChannels γ lam u
  refine ⟨U,V,(G.five_counterterm_channels D F (lam:=lam) j).1,(G.five_counterterm_channels D F (lam:=lam) h).1,?_⟩
  have fields:=physical_columns_in_germ G e.1 D F mp j h W
  filter_upwards [W,fields,j.eventually_analyticAt,h.eventually_analyticAt] with z i B j₀ h₀
  obtain ⟨S,T,sc,sv,tc,tv⟩:=i
  have q:=(from_two_center_modes G e.1 D F j₀ h₀ S T sc sv tc tv mp).2.2
  refine ⟨?_,B⟩
  simpa [VacuumPlane,quarticPrime,quarticHessian,U,V] using q

theorem actual_growth_region {R γ lam μ : ℝ} (rp : 0<R) (hot : 1<3*R^2) (gp : 0≤γ) (lp : 0<lam) (mp : 0<μ)
    (g : ℝ) {z₀ : ℂ} (hz : 0<z₀.re) :
    ∃U V : BoundaryChannels,U.IsAnalyticAt z₀ ∧ V.IsAnalyticAt z₀ ∧
      (∀ᶠ z in 𝓝 z₀,ActualPair R g γ lam μ z U V) ∧
      (∀κ : ℝ,(mixedMatrix U V κ μ).det z₀=0 → z₀.im=0) ∧
      ((fixedMatrix U V).det z₀=0 → z₀.im=0 ∧ z₀.re^2<1/2-lam ∧ 4*lam+9*R^2<6) :=by
  have nz:z₀≠0:=fun h=>by simpa [h] using hz
  obtain ⟨U,V,j,k,W⟩:=actual_vacuum_pencil rp hot gp lp mp g hz.le nz
  have s:=source_pencil_region rp hot lp mp hz W.self_of_nhds.1
  exact ⟨U,V,j,k,W,s⟩

theorem stable_full_dirichlet {R γ lam μ : ℝ} (rp : 0<R) (hot : 1<3*R^2) (gp : 0≤γ) (lp : 0<lam) (mp : 0<μ)
    (g : ℝ) {z₀ : ℂ} (hz : 0<z₀.re)
    (stable : z₀.im≠0 ∨ 1/2≤lam+z₀.re^2 ∨ 6≤4*lam+9*R^2) (A B : ℂ) :
    ∃U V : BoundaryChannels,∃ε : ℝ,0<ε ∧ ∀z∈Metric.ball z₀ ε,(fixedMatrix U V).det z≠0 ∧ ∀m j : ℂ,
      AnalyticAt ℂ ((fixedMatrix U V).tensor (U.dirFields γ lam A B μ) (V.dirFields γ lam A B μ) m j) z ∧
      ∃K : BoundaryChannels,AtFrequency R g γ lam μ (fun _=>1) (f R) (drift R) (fun _=>0) (fun _=>0) (optical R) z K ∧
        K.m z=m ∧ K.alpha z=j ∧ K.dirFields γ lam A B μ z=(fixedMatrix U V).tensor (U.dirFields γ lam A B μ) (V.dirFields γ lam A B μ) m j z :=by
  obtain ⟨U,V,u,v,phy,_,region⟩:=actual_growth_region rp hot gp lp mp g hz
  have reg:(fixedMatrix U V).det z₀≠0:=by
    intro zero;obtain ⟨im,slow,cold⟩:=region zero
    rcases stable with a|b|c
    · exact a im
    · linarith
    · linarith
  have q:(fixedMatrix U V).IsAnalyticAt z₀:=⟨u.m,v.m,u.alpha,v.alpha⟩
  obtain ⟨ε,ep,J⟩:=SpectralMatrix.open_inverse q reg (BoundaryChannels.all_stress_analytic u γ lam A B 0 μ).1
    (BoundaryChannels.all_stress_analytic v γ lam A B 0 μ).1
  obtain ⟨δ,dp,Y⟩:=Metric.mem_nhds_iff.mp phy
  refine ⟨U,V,min δ ε,lt_min dp ep,?_⟩;intro z h
  have d:=Metric.mem_ball.mp h
  obtain ⟨n,comp⟩:=J z (Metric.mem_ball.mpr (d.trans_le (min_le_right ..)))
  obtain ⟨_,s,t⟩:=Y (Metric.mem_ball.mpr (d.trans_le (min_le_left ..)))
  exact ⟨n,fun m j=>⟨(comp m j).1,(realizes_both_ensembles s t A B 0 m j).1 n⟩⟩

#print axioms actual_growth_region
#print axioms stable_full_dirichlet
end AdS4CFT3.Scalar.Thermal.Polar.Flux.Schwarz
