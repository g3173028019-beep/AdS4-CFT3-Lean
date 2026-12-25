import AdS4CFT3.ThermalHairPolarRegularHairIncomingFamily
import AdS4CFT3.ThermalHairPolarCanonicalWaveUniqueness
import AdS4CFT3.ThermalHairPolarSeedLinearNormalization

/-!
# A common disk with exactly one regular ordinary exterior wave per horizon drive

The homogeneous contraction is used once, together with the two unit
solutions, before choosing any physical amplitudes. At every frequency
of the resulting common open neighborhood and for *all* amplitudes,
there is an actual globally on-shell exterior wave, unique on the
whole open exterior among the solutions of the original regular
advanced horizon boundary problem. This avoids reversing the order
of an uncountable intersection of neighborhoods, or claiming that
merely bounded weak perturbations automatically satisfy that problem.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux.Window
open Set Filter Complex Frequency FiniteTransfer ConstraintLift
open scoped Topology

namespace StationaryHair
variable {R k d₀ p₀ p₁ l B₀ U₀ g γ lam : ℝ} {d s Z φ p τ : ℝ→ℝ}
variable (H : StationaryHair R k d₀ p₀ p₁ l B₀ U₀ g γ d s Z φ p τ)
include H

theorem common_admitted_wave {b : ℝ} (rb : R<b) (gp : 0≤γ) (lp : 0<lam) {z₀ : ℂ} (hz : 0≤z₀.re) (nz : z₀≠0) :
    ∃G : HorizonMetric R b k d s,∃t,∃rt : R<t,∃tb : t≤b,
      let K:=restrictChart tb (canonicalSlab H.tip G)
      ∀ᶠ z in 𝓝 z₀,∀c v : ℂ,∃w : ℝ→Cell,AdmittedWave (k:=k) rt K g γ lam d s Z φ p τ c v z w ∧
        ∀u : ℝ→Cell,AdmittedWave (k:=k) rt K g γ lam d s Z φ p τ c v z u → EqOn u w (Ioi R) :=by
  obtain ⟨G,t,rt,tb,seed⟩:=from_true_horizon_limits H.tip rb (γ:=γ) lp hz
  let a:=(R+t)/2;have x:a∈Ioo R t:=by dsimp [a];constructor <;> linarith
  let chart:=H.chart a x.1
  have F:=true_slab H.tip G tb H.density H.background H.field H.clock
  have en:=(exterior_thermal_geometry H.tip H.density H.background).1
  have rank:=local_rank_disk H.tip G rt tb H.density gp lp en hz
  obtain ⟨S,_,A⟩:=seed 1 0;obtain ⟨T,_,B⟩:=seed 0 1;obtain ⟨O,_,N⟩:=seed 0 0
  refine ⟨G,t,rt,tb,?_⟩
  filter_upwards [A,B,N,rank,continuousAt_id.eventually_ne nz] with z E F' O' n zn
  intro c v
  have J:=joint_seed_solver E.1 F'.1 O'.2 c v
  obtain ⟨w,h⟩:=admitted_existence rt x chart F zn n J.1
  refine ⟨w,h,?_⟩;intro u U
  exact admitted_uniqueness rt x chart (fun P Q p q=>(J.2 P p).trans (J.2 Q q).symm) U h

end StationaryHair
#print axioms StationaryHair.common_admitted_wave
end AdS4CFT3.Scalar.Thermal.Polar.Flux.Window
