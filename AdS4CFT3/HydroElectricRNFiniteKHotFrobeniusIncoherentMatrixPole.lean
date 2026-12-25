import AdS4CFT3.HydroElectricRNFiniteKHotFrobeniusDensityPoleOrders
import AdS4CFT3.HydroElectricRNFiniteKHotFrobeniusPolarActualRootMode
import AdS4CFT3.HydroElectricRNFiniteKHotFrobeniusSoundDiffusiveOffPole
/-! Actual isolated incoherent CFT matrix simple pole and its
complete specified original source-free normalizable radial mode. -/
noncomputable section
set_option maxHeartbeats 170000
open Real Complex Set Filter Metric
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.HotFrobenius
open HotShearHydro HotPhotonHydro Polar
open AdS4CFT3.Planar.Hydro.FluidGravity.DyonicEquilibrium.Longitudinal

theorem actual_incoherent_matrix_pole {a r:ℝ} (ha:0<a) (hot:a<3) (r0:0<r) (rh:r < incoherentD a):
    ∀ᶠ K:ℝ in 𝓝[>] 0,∃ell∈ball (incoherentQNMCenter a) r,
      let s:=ell*(K:ℂ)
      s.re<0∧
      (∀ν:ℝ,ν≠0→
        DensitySimplePoleAt (continuedDensityCurve a K ν ha.le hot) s∧
        DensityResidueAt (continuedDensityCurve a K ν ha.le hot) s
          (minusDensityResidue (K:ℂ) (ν:ℂ) (rootP a K:ℂ) (rootM a K:ℂ)
            (-incoherentPoleResidue a K ha.le hot s)))∧
      (∀F:PhysicalFamily,F.a=a→F.K=K→∃ψ ψd v vd:ℝ→ℂ,ContinuedNormalizableEF F s ψ ψd v vd):=by
  let c:=incoherentQNMCenter a
  have U:=actual_incoherent_derivative_uniform ha hot rh
  rw [Metric.tendstoUniformlyOn_iff] at U
  filter_upwards [actual_hot_incoherent_QNM ha hot r0 rh,
    shear_physical_disk_eventual ha.le hot (shearJointDomain_mem_nhds ha.le hot) c r,
    photon_physical_disk_eventual ha.le (photon_joint_domain_mem_nhds ha.le hot) c r,
    actual_incoherent_value_nonzero_disk ha hot rh,
    actual_sound_off_diffusive_disk ha.le hot (incoherentD_pos ha hot) rh,
    U (1/2) (by norm_num),self_mem_nhdsWithin] with K E P Q V M UD KP
  obtain ⟨ell,L,H,Z,_,_,_,_⟩:=E
  let s:=ell*(K:ℂ)
  have L0:ell∈closedBall c r:=ball_subset_closedBall L
  have P0:=P ell L0
  have Q0:=Q ell L0
  have V0:=V ell L0
  have M0:=M ell L0
  have NE:ell.re<0:=incoherent_disk_negative rh L0
  have A:deriv (incoherentAffineSource a ha.le hot K) ell≠0:=by
    intro Z0
    have T:=UD ell L0
    rw [Z0,dist_zero_right] at T
    norm_num at T
  have N:=incoherent_affine_simple_original ha hot NE Q0 Z A
  have K0:0<K:=KP
  refine ⟨ell,L,H,fun ν Nν=>⟨actual_incoherent_density_simple_order ha hot K0 Nν P0 Q0 Z N V0 M0,
    actual_incoherent_density_residue ha hot P0 Q0 Z N M0⟩,?_⟩
  intro F Fa FK
  have QF:photonContinuedP F.a F.K s∈photonJointDomain F.a F.apos.le F.hot:=by
    simpa only [Fa,FK] using Q0
  have ZF:incoherentRobinSource F.a F.K F.apos.le F.hot s=0:=by simpa only [Fa,FK] using Z
  have VF:incoherentRobinValue F.a F.K F.apos.le F.hot s≠0:=by simpa only [Fa,FK] using V0
  exact actual_incoherent_root_full_mode F QF ZF VF

end AdS4CFT3.Planar.Hydro.FiniteKStability.HotFrobenius
