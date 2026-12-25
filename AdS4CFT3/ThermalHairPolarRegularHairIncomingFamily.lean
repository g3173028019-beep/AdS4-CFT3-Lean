import AdS4CFT3.ThermalHairPolarGenuineSeedColumn
import AdS4CFT3.ThermalHairPolarCanonicalSlabGeometry
import AdS4CFT3.ThermalHairPolarSchurGenuineGerm
import AdS4CFT3.ThermalHairPolarActualDrivenGerm

/-!
# Actual normalized finite-hair ingoing families in a common frequency neighborhood

Input is one real Einstein–KG background with a smooth nonextremal
future horizon and a tortoise primitive. The exterior chart, local
rank disk, both holomorphic Cauchy data, both true stationary waves
and both normalizations at every nearby complex frequency are
constructed. No center column, off-center ingoing realization, or
source regularity is a premise. The frequency origin is separate
because changing between the constrained variables there divides by z.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux.Window
open Set Filter Complex Frequency FiniteTransfer ConstraintLift
open scoped Topology

structure StationaryHair (R k d₀ p₀ p₁ l B₀ U₀ g γ : ℝ) (d s Z φ p τ : ℝ→ℝ) : Prop where
  tip : HorizonLimits R k d₀ p₀ p₁ l B₀ U₀ d s p (fun v=>quarticPrime g (φ v)) (fun v=>quarticHessian g (φ v))
  density : ArealDensity R γ d s Z p
  background : Background R (reField d) (reField s) (reField Z) (reField p) (reField (fun v=>quarticPrime g (φ v)))
  field : ∀r,R<r → HasDerivAt φ (p r) r
  clock : ∀r,R<r → HasDerivAt τ (1/s r) r

namespace StationaryHair
variable {R k d₀ p₀ p₁ l B₀ U₀ g γ lam : ℝ} {d s Z φ p τ : ℝ→ℝ}
variable (H : StationaryHair R k d₀ p₀ p₁ l B₀ U₀ g γ d s Z φ p τ)
include H

def chart (a : ℝ) (ra : R<a) : RealExterior a d s Z φ p g :=by
  have E:=exterior_thermal_geometry H.tip H.density H.background
  apply RealExterior.from_profiles (H.tip.radius.trans ra)
    (fun r h=>(H.tip.lapseCont r (ra.trans_le h)).continuousWithinAt)
    (fun r h=>(H.tip.speedCont r (ra.trans_le h)).continuousWithinAt) ?_
    (fun r h=>(H.field r (ra.trans_le h)).continuousAt.continuousWithinAt)
    (fun r h=>(H.tip.profileCont r (ra.trans_le h)).continuousWithinAt)
    (fun r h=>H.tip.speed r (ra.trans_le h)) (fun r h=>E.2 r (ra.trans_le h))
  intro r h
  have j:=(genuine_geometry H.density H.background (ra.trans_le h) (H.field r (ra.trans_le h))).redshift.continuousAt
  exact (Complex.continuous_re.continuousAt.comp j).continuousWithinAt

theorem exterior_density (a : ℝ) (ra : R<a) : ArealDensity a γ d s Z p :=
  ⟨fun r h=>H.density.lapse r (ra.trans h),fun r h=>H.density.speed r (ra.trans h),
    fun r h=>H.density.lapseJet r (ra.trans h),fun r h=>H.density.speedJet r (ra.trans h),
    fun r h=>H.density.redshift r (ra.trans h),fun r h=>H.density.einstein r (ra.trans h)⟩

theorem genuine_frequency_pair {b : ℝ} (rb : R<b) (gp : 0≤γ) (lp : 0<lam) {z₀ : ℂ} (hz : 0≤z₀.re) (nz : z₀≠0) :
    ∃a∈Ioo R b,∃v u : ℂ→Cell,AnalyticAt ℂ v z₀ ∧ AnalyticAt ℂ u z₀ ∧
      ∀ᶠ z in 𝓝 z₀,IncomingPairAt R a g γ lam d s Z φ p τ v u z :=by
  obtain ⟨G,t,rt,tb,seed⟩:=from_true_horizon_limits H.tip rb (γ:=γ) lp hz
  let a:=(R+t)/2;have ra:R<a:=by dsimp [a];linarith
  have at':a<t:=by dsimp [a];linarith
  let x:Domain R t:=⟨a,ra.le,at'.le⟩
  have F:=true_slab H.tip G tb H.density H.background H.field H.clock
  have en:=(exterior_thermal_geometry H.tip H.density H.background).1
  have rank:=local_rank_disk H.tip G rt tb H.density gp lp en hz
  obtain ⟨S,j,w⟩:=seed 1 0;obtain ⟨T,h,q⟩:=seed 0 1
  refine ⟨a,⟨ra,at'.trans_le tb⟩,spectralJet S x s τ,spectralJet T x s τ,real_ingoing_jet_analytic j x (s x) (τ x),
    real_ingoing_jet_analytic h x (s x) (τ x),?_⟩
  filter_upwards [rank,w,q,(continuousAt_id.eventually_ne nz)] with z non s₁ s₂ zn
  obtain ⟨i,ic,iv⟩:=physical_seed_column s₁.1 F x ⟨ra,at'⟩ (H.chart a ra) zn non
  obtain ⟨j,jc,jv⟩:=physical_seed_column s₂.1 F x ⟨ra,at'⟩ (H.chart a ra) zn non
  exact ⟨i,j,ic,iv,jc,jv⟩

end StationaryHair
#print axioms StationaryHair.genuine_frequency_pair
end AdS4CFT3.Scalar.Thermal.Polar.Flux.Window
