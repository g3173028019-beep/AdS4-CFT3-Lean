import AdS4CFT3.HydroElectricRNFiniteKHotFrobeniusShearPhysicalQNM
import AdS4CFT3.HydroElectricRNFiniteKHotAxialScaledUV
/-!
# Genuine nonzero covariant electric current at the charged shear QNM
For a charged shear eigenmode A=(m/c₊)Y and vanishing
physical UV shear and gauge sources, the actual original
densitized Maxwell current tends to (m/2c₊) times the
nonzero canonical shear amplitude. The electric boundary
drive vanishes. Thus the normalizable charged mode is not
only an abstract master pole, but has an actual nonzero
normalized covariant electric response.
-/
noncomputable section
set_option maxHeartbeats 140000
open Real Complex Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.HotFrobenius
open HotAxial Polar Polar.ComponentCompat ExtremalAxial DyonicBulk

theorem actual_continued_eigenmode_current {a μ k:ℝ} (ha:0<a) (μ0:μ≠0) (μ2:μ^2=a) (hk:k≠0)
    {s:ℂ} {Y D:ℝ→ℂ} {d dd:ℝ→AxialEFComponents}
    (B:ActualContinuedEigenmodeCovariant a k (2*μ) s Y D d dd)
    (Y0:Y 0=0) (C:canonical s Y D≠0):
    let A:=shearEigenPhoton a (k^2) (k*(2*μ)) Y
    let J:=shearEigenRatio a (k^2) (k*(2*μ))*canonical s Y D/2
    J≠0∧Tendsto (hotScaledAxialElectric a μ k s Y D A) (𝓝[>](0:ℝ)) (𝓝 0)∧
      Tendsto (hotScaledAxialCurrent a μ k s Y D A d) (𝓝[>](0:ℝ)) (𝓝 J):=by
  dsimp only
  have P:0<rootP a (k^2):=lt_of_lt_of_le (by unfold c0;linarith)
    (roots_order ha.le (sq_nonneg k)).2.1
  have N:shearEigenRatio a (k^2) (k*(2*μ))≠0:=by
    unfold shearEigenRatio
    exact div_ne_zero (ofReal_ne_zero.mpr (mul_ne_zero hk (mul_ne_zero (by norm_num) μ0)))
      (ofReal_ne_zero.mpr P.ne')
  have ⟨E,J⟩:=actual_hot_scaled_axial_UV μ0 μ2 B.mixed B.jets
  have E0:shearEigenPhoton a (k^2) (k*(2*μ)) Y 0=0:=by simp [shearEigenPhoton,Y0]
  rw [E0,mul_zero,zero_div] at E
  rw [shear_eigen_photon_canonical,Y0,mul_zero,sub_zero] at J
  exact ⟨div_ne_zero (mul_ne_zero N C) (by norm_num),E,J⟩

end AdS4CFT3.Planar.Hydro.FiniteKStability.HotFrobenius
