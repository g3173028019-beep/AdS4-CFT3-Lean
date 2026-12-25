import AdS4CFT3.HydroElectricRNFiniteKHotFrobeniusSoundFourthQNM
import AdS4CFT3.HydroElectricRNFiniteKHotFrobeniusPolarFullNormalizable
/-!
# A physically source-free full longitudinal sound quasinormal mode
For every positive subextremal charge and sufficiently small
physical |k|=ε, both acoustic signs give the true damped pole.
The same actual root provides original source-free longitudinal
Einstein–Maxwell fields with a genuine regular EF future horizon,
including all original component equations and their original
zero Dirichlet values.
-/
noncomputable section
set_option maxHeartbeats 170000
open Real Complex Set Filter Metric
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.HotFrobenius
open HotShearHydro Polar

theorem actual_hot_sound_full_QNM {a r:ℝ} (ha:0<a) (hot:a<3) (r0:0<r)
    (rh:r<soundAttenuation a) {ell:ℂ} (L:ell^2= -1/2) (LR:ell.re=0):
    ∀ᶠ ε:ℝ in 𝓝[>] 0,∃d∈ball (soundQNMCenter a) r,
      let K:=ε^2
      let s:=soundContinuedFrequency ε ell d
      s.re<0∧meromorphicOrderAt (soundContinuedPolar a K ha.le hot) s=(-1)∧
        ∀F:PhysicalFamily,F.a=a→F.K=K→∃ψ ψd v vd:ℝ→ℂ,
          ContinuedNormalizableEF F s ψ ψd v vd:=by
  filter_upwards [actual_hot_sound_fourth_QNM ha hot r0 rh L LR] with ε E
  obtain ⟨d,D,H,O,ψ,ψd,v,vd,R,H0,Z,N⟩:=E
  let K:=ε^2
  let s:=soundContinuedFrequency ε ell d
  refine ⟨d,D,H,O,?_⟩
  intro F Fa FK
  have RF:PhysicalFourth F s ψ ψd v vd:=by unfold PhysicalFourth;rw [Fa,FK];exact R
  have HF:ψd 0-s*ψ 0+(3*(1+(F.a:ℂ))/(F.K:ℂ))*ψ 0+4/(F.K:ℂ)*v 0=0:=by
    rw [Fa,FK]
    exact H0
  exact ⟨ψ,ψd,v,vd,continued_full_normalizable_EF F RF N HF Z⟩

end AdS4CFT3.Planar.Hydro.FiniteKStability.HotFrobenius
