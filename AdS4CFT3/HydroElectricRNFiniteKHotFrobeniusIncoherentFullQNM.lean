import AdS4CFT3.HydroElectricRNFiniteKHotFrobeniusIncoherentFourthQNM
import AdS4CFT3.HydroElectricRNFiniteKHotFrobeniusPolarFullNormalizable
/-!
# True original incoherent diffusion quasinormal perturbation
The actual simple negative-root polar pole yields the
physical original six source-free longitudinal RN fields,
not only a normalizable gauge-invariant determinant. Its
regular EF representation obeys the direct original
Einstein–Maxwell equations through the true future horizon.
-/
noncomputable section
set_option maxHeartbeats 160000
open Real Complex Set Filter Metric
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.HotFrobenius
open HotPhotonHydro Polar

theorem actual_hot_incoherent_full_QNM {a r:ℝ} (ha:0<a) (hot:a<3) (r0:0<r) (rh:r < incoherentD a):
    ∀ᶠ K:ℝ in 𝓝[>] 0,∃ell∈ball (incoherentQNMCenter a) r,
      let s:=ell*(K:ℂ)
      s.re<0∧meromorphicOrderAt (incoherentContinuedPolar a K ha.le hot) s=(-1)∧
        ∀F:PhysicalFamily,F.a=a→F.K=K→∃ψ ψd v vd:ℝ→ℂ,ContinuedNormalizableEF F s ψ ψd v vd:=by
  filter_upwards [actual_hot_incoherent_fourth_QNM ha hot r0 rh] with K E
  obtain ⟨ell,L,H,O,ψ,ψd,v,vd,R,H0,Z,N⟩:=E
  let s:=ell*(K:ℂ)
  refine ⟨ell,L,H,O,?_⟩
  intro F Fa FK
  have RF:PhysicalFourth F s ψ ψd v vd:=by unfold PhysicalFourth;rw [Fa,FK];exact R
  have HF:ψd 0-s*ψ 0+(3*(1+(F.a:ℂ))/(F.K:ℂ))*ψ 0+4/(F.K:ℂ)*v 0=0:=by
    rw [Fa,FK]
    exact H0
  exact ⟨ψ,ψd,v,vd,continued_full_normalizable_EF F RF N HF Z⟩

end AdS4CFT3.Planar.Hydro.FiniteKStability.HotFrobenius
