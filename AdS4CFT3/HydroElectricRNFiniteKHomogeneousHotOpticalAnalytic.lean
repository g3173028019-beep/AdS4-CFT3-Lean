import AdS4CFT3.HydroElectricRNFiniteKHomogeneousOpticalPassivity
import AdS4CFT3.HydroElectricRNFiniteKHomogeneousHotOpticalGreen
/-!
# Actual zero-momentum hot optical analytic function and Drude residue

The charged homogeneous optical Dirichlet problem is
nonsingular throughout the whole closed causal frequency
plane including zero. Its canonical response is continuous
relative to this domain, holomorphic in the open half-plane,
and equals the exact static solution at zero. Thus the actual
homogeneous conductivity has the exactly determined
positive Drude residue, with no limiting-momentum argument.
-/
noncomputable section
set_option maxHeartbeats 350000
open Set Complex Real Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.HomogeneousOptical

theorem actual_optical_sigma_positive {a:ℝ} (ha:0<a) (hot:a<3) {s:ℂ} (S:s∈closedRight) (s0:s≠0):
    0<(opticalSigma a ha.le hot s).re:=by
  obtain ⟨L,D,R,L0,H⟩:=actual_optical_green_source ha.le hot S
  have P:=actual_homogeneous_optical_positive_real ha hot.le S s0 R L0
  rw [H] at P
  exact P

theorem actual_optical_sigma_holomorphic {a:ℝ} (ha:0≤a) (hot:a<3):
    DifferentiableOn ℂ (opticalSigma a ha hot) openRight:=by
  apply (actual_optical_green_regular ha hot).2.div differentiableOn_id.neg
  intro s S
  apply neg_ne_zero.mpr
  intro Z
  change s=0 at Z
  subst s
  have C:0<(0:ℂ).re:=S
  norm_num at C

theorem actual_optical_drude_residue {a:ℝ} (ha:0<a) (hot:a<3):
    0<HomogeneousStatic.gamma a∧
    Tendsto (fun s=>s*opticalSigma a ha.le hot s)
      (𝓝[closedRight∩({0}ᶜ: Set ℂ)] 0) (𝓝 (HomogeneousStatic.gamma a:ℂ)):=by
  refine ⟨by unfold HomogeneousStatic.gamma;positivity,?_⟩
  have C:ContinuousWithinAt (opticalGreen a ha.le hot) closedRight 0:=
    (actual_optical_green_regular ha.le hot).1 0 (by simp [closedRight])
  have L:=C.neg.tendsto
  change Tendsto (fun s=>-opticalGreen a ha.le hot s) (𝓝[closedRight] 0) (𝓝 (-opticalGreen a ha.le hot 0)) at L
  rw [actual_optical_green_static ha.le hot,neg_neg] at L
  apply (L.mono_left (nhdsWithin_mono _ inter_subset_left)).congr'
  filter_upwards [self_mem_nhdsWithin] with s S
  have s0:s≠0:=by simpa using S.2
  unfold opticalSigma
  field_simp [s0] <;>ring

end AdS4CFT3.Planar.Hydro.FiniteKStability.HomogeneousOptical
