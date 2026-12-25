import AdS4CFT3.HydroElectricRNFiniteKHotFrobeniusDensityContinuation
import AdS4CFT3.HydroElectricRNFiniteKHotFrobeniusSoundResidue
import AdS4CFT3.HydroElectricRNFiniteKHotFrobeniusIncoherentResidue
import AdS4CFT3.HydroElectricRNContinuedDensityResidueLimits
/-!
# Actual isolated sound and incoherent CFT density matrix residues
The meromorphic continuation is the same real physical
two-master density response, not an ad hoc function passing
through scalar mode frequencies. At each isolated master zero,
all four density matrix residues and their exact rank-one
source factorization follow. The contact term is regular.
-/
noncomputable section
set_option maxHeartbeats 160000
open Real Complex Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.HotFrobenius
open HotPhotonHydro Polar
open AdS4CFT3.Planar.Hydro.FluidGravity.DyonicEquilibrium.Longitudinal

theorem actual_sound_density_residue {a K ν:ℝ} (ha:0<a) (hot:a<3) {s:ℂ}
    (P:shearPhysicalP a K s∈shearJointDomain a ha.le hot)
    (Q:photonContinuedP a K s∈photonJointDomain a ha.le hot)
    (Z:soundRobinSource a K ha.le hot s=0)
    (N:deriv (soundRobinSource a K ha.le hot) s≠0)
    (M:incoherentRobinSource a K ha.le hot s≠0):
    DensityResidueAt (continuedDensityCurve a K ν ha.le hot) s
      (plusDensityResidue (K:ℂ) (ν:ℂ) (rootP a K:ℂ) (rootM a K:ℂ)
        (-soundPoleResidue a K ha.le hot s)):=by
  have X:Tendsto (fun z=>(z-s)*(-soundContinuedPolar a K ha.le hot z)) (𝓝[≠] s)
      (𝓝 (-soundPoleResidue a K ha.le hot s)):=by
    simpa only [mul_neg] using (actual_sound_punctured_residue ha.le hot P Z N).neg
  obtain ⟨A,B⟩:=incoherent_robin_analytic ha.le hot Q
  have Y:ContinuousAt (fun z=> -incoherentContinuedPolar a K ha.le hot z) s:=
    (B.neg.div A M).continuousAt.neg
  exact density_residue_plus X Y (a:ℂ) (K:ℂ) (ν:ℂ) _ _

theorem actual_incoherent_density_residue {a K ν:ℝ} (ha:0<a) (hot:a<3) {s:ℂ}
    (P:shearPhysicalP a K s∈shearJointDomain a ha.le hot)
    (Q:photonContinuedP a K s∈photonJointDomain a ha.le hot)
    (Z:incoherentRobinSource a K ha.le hot s=0)
    (N:deriv (incoherentRobinSource a K ha.le hot) s≠0)
    (M:soundRobinSource a K ha.le hot s≠0):
    DensityResidueAt (continuedDensityCurve a K ν ha.le hot) s
      (minusDensityResidue (K:ℂ) (ν:ℂ) (rootP a K:ℂ) (rootM a K:ℂ)
        (-incoherentPoleResidue a K ha.le hot s)):=by
  have Y:Tendsto (fun z=>(z-s)*(-incoherentContinuedPolar a K ha.le hot z)) (𝓝[≠] s)
      (𝓝 (-incoherentPoleResidue a K ha.le hot s)):=by
    simpa only [mul_neg] using (actual_incoherent_punctured_residue ha.le hot Q Z N).neg
  obtain ⟨A,B⟩:=sound_robin_analytic ha.le hot P
  have X:ContinuousAt (fun z=> -soundContinuedPolar a K ha.le hot z) s:=
    (B.neg.div A M).continuousAt.neg
  exact density_residue_minus X Y (a:ℂ) (K:ℂ) (ν:ℂ) _ _

theorem actual_sound_density_residue_dark {a K ν:ℝ} (ha:0<a) (hot:a<3) (K0:0<K) (ν0:ν≠0)
    {s:ℂ} (N:deriv (soundRobinSource a K ha.le hot) s≠0) (V:soundRobinValue a K ha.le hot s≠0)
    (h z:ℂ):
    let Q:=plusDensityResidue (K:ℂ) (ν:ℂ) (rootP a K:ℂ) (rootM a K:ℂ)
      (-soundPoleResidue a K ha.le hot s)
    (Q.energy h z=0∧Q.charge h z=0)↔(rootP a K:ℂ)*h+8*(ν:ℂ)*z=0:=by
  have ce:(rootP a K:ℂ)≠(rootM a K:ℂ):=by exact_mod_cast (roots_order ha.le K0.le).2.2.ne'
  have R:-soundPoleResidue a K ha.le hot s≠0:=neg_ne_zero.mpr (div_ne_zero (neg_ne_zero.mpr V) N)
  exact plus_density_residue_dark (ofReal_ne_zero.mpr K0.ne') ce (ofReal_ne_zero.mpr ν0) R h z

theorem actual_incoherent_density_residue_dark {a K ν:ℝ} (ha:0<a) (hot:a<3) (K0:0<K) (ν0:ν≠0)
    {s:ℂ} (N:deriv (incoherentRobinSource a K ha.le hot) s≠0)
    (V:incoherentRobinValue a K ha.le hot s≠0) (h z:ℂ):
    let Q:=minusDensityResidue (K:ℂ) (ν:ℂ) (rootP a K:ℂ) (rootM a K:ℂ)
      (-incoherentPoleResidue a K ha.le hot s)
    (Q.energy h z=0∧Q.charge h z=0)↔(rootM a K:ℂ)*h+8*(ν:ℂ)*z=0:=by
  have ce:(rootP a K:ℂ)≠(rootM a K:ℂ):=by exact_mod_cast (roots_order ha.le K0.le).2.2.ne'
  have R:-incoherentPoleResidue a K ha.le hot s≠0:=neg_ne_zero.mpr (div_ne_zero (neg_ne_zero.mpr V) N)
  exact minus_density_residue_dark (ofReal_ne_zero.mpr K0.ne') ce (ofReal_ne_zero.mpr ν0) R h z

end AdS4CFT3.Planar.Hydro.FiniteKStability.HotFrobenius
