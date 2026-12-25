import AdS4CFT3.HydroElectricRNFiniteKHotFrobeniusDensityPoleOrders
import AdS4CFT3.HydroElectricRNFiniteKHotFrobeniusPolarActualRootMode
import AdS4CFT3.HydroElectricRNFiniteKHotFrobeniusPhotonAcousticOffPole
import AdS4CFT3.HydroElectricRNFiniteKHotFrobeniusPhotonSoundDomain
import AdS4CFT3.HydroElectricRNFiniteKHotFrobeniusSoundDiffusiveOffPole
/-!
# Actual sound and incoherent poles of the full physical density matrix
The true opposite polar determinant is bounded away from zero
on each small-momentum acoustic or diffusive root disk. The
same actual normalizable source zero therefore produces all
four simple physical invariant density matrix poles and their
rank-one residues. Its original six-component source-free
Einstein–Maxwell field is simultaneously constructed.
-/
noncomputable section
set_option maxHeartbeats 185000
open Real Complex Set Filter Metric
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.HotFrobenius
open HotShearHydro HotPhotonHydro Polar
open AdS4CFT3.Planar.Hydro.FluidGravity.DyonicEquilibrium.Longitudinal

theorem actual_sound_matrix_pole {a r:ℝ} (ha:0<a) (hot:a<3) (r0:0<r)
    (rh:r<soundAttenuation a) {ell:ℂ} (L:ell^2= -1/2) (LR:ell.re=0):
    ∀ᶠ ε:ℝ in 𝓝[>] 0,∃d∈ball (soundQNMCenter a) r,
      let K:=ε^2
      let s:=soundContinuedFrequency ε ell d
      s.re<0∧
      (∀ν:ℝ,ν≠0→
        DensitySimplePoleAt (continuedDensityCurve a K ν ha.le hot) s∧
        DensityResidueAt (continuedDensityCurve a K ν ha.le hot) s
          (plusDensityResidue (K:ℂ) (ν:ℂ) (rootP a K:ℂ) (rootM a K:ℂ)
            (-soundPoleResidue a K ha.le hot s)))∧
      (∀F:PhysicalFamily,F.a=a→F.K=K→∃ψ ψd v vd:ℝ→ℂ,ContinuedNormalizableEF F s ψ ψd v vd):=by
  let c:=soundQNMCenter a
  have UD:=actual_sound_scaled_derivative_uniform ha.le hot L c r
  rw [Metric.tendstoUniformlyOn_iff] at UD
  filter_upwards [actual_hot_sound_QNM ha hot r0 rh L LR,
    sound_physical_disk_eventual ha.le (shearJointDomain_mem_nhds ha.le hot) ell c r,
    photon_sound_disk_eventual ha.le (photon_joint_domain_mem_nhds ha.le hot) ell c r,
    actual_sound_value_nonzero_disk ha.le hot L c r,
    actual_incoherent_off_sound_disk ha hot L c r,
    UD (1/2) (by norm_num),self_mem_nhdsWithin] with ε Root P Q V M UD EP
  obtain ⟨d,D,H,Z,_,_,_,_⟩:=Root
  let K:=ε^2
  let s:=soundContinuedFrequency ε ell d
  have D0:d∈closedBall c r:=ball_subset_closedBall D
  have K0:0<K:=sq_pos_of_pos (show 0<ε from EP)
  have P0:=P d D0
  have Q0:=Q d D0
  have V0:=V d D0
  have M0:=M d D0
  have N:deriv (soundRobinSource a K ha.le hot) s≠0:=by
    intro E
    have U:=UD d D0
    rw [sound_scaled_derivative_from_source ha.le hot P0,E,zero_mul,zero_div,dist_zero_right] at U
    norm_num at U
  refine ⟨d,D,H,fun ν Nν=>⟨actual_sound_density_simple_order ha hot K0 Nν P0 Q0 Z N V0 M0,
    actual_sound_density_residue ha hot P0 Q0 Z N M0⟩,?_⟩
  intro F Fa FK
  have PF:shearPhysicalP F.a F.K s∈shearJointDomain F.a F.apos.le F.hot:=by
    simpa only [Fa,FK] using P0
  have ZF:soundRobinSource F.a F.K F.apos.le F.hot s=0:=by simpa only [Fa,FK] using Z
  have VF:soundRobinValue F.a F.K F.apos.le F.hot s≠0:=by simpa only [Fa,FK] using V0
  exact actual_sound_root_full_mode F PF ZF VF

end AdS4CFT3.Planar.Hydro.FiniteKStability.HotFrobenius
