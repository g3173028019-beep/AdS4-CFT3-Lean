import AdS4CFT3.HydroElectricRNFiniteKExtremalAxialSingle
import AdS4CFT3.HydroElectricRNFiniteKDeformedEnergy
/-!
# Extremal axial energy coercivity at real nonzero frequency

The hot lower bound (3−a)K/c₀ vanishes at a=3, but the actual
physical root identity still yields V_def≥K(1−u) on the closed
exterior. Thus nonzero frequency adds strict pointwise
coercivity even when K=0 and the shear root is selected.
-/
noncomputable section
open Real Complex Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.ExtremalAxial
open Polar.Extremal

lemma ext_deformed_bound {K c u:ℝ} (K0:0≤K) (rt:rootEq 3 K c) (U:u∈Icc 0 1):
    K*(1-u)≤Vdef 3 K c u:=by
  have D:=root_displacement (by norm_num:0≤(3:ℝ)) K0 rt
  norm_num [c0] at D
  unfold Vdef c0
  nlinarith [mul_le_mul_of_nonneg_right D U.1]

lemma ext_deformed_nonneg {K c u:ℝ} (K0:0≤K) (rt:rootEq 3 K c) (U:u∈Icc 0 1):
    0≤Vdef 3 K c u:=(mul_nonneg K0 (sub_nonneg.mpr U.2)).trans (ext_deformed_bound K0 rt U)

lemma ext_deformed_positive {K c u:ℝ} (K0:0<K) (rt:rootEq 3 K c) (U:u∈Ioo 0 1):
    0<Vdef 3 K c u:=(mul_pos K0 (sub_pos.mpr U.2)).trans_le
      (ext_deformed_bound K0.le rt ⟨U.1.le,U.2.le⟩)

lemma axial_ext_density_nonneg {K c u:ℝ} {s Y D:ℂ}
    (K0:0≤K) (rt:rootEq 3 K c) (U:u∈Ioo 0 1):
    0≤density 3 K c u s Y D:=by
  have F:=ext_f_pos ⟨U.1.le,U.2⟩
  have V:=ext_deformed_nonneg K0 rt ⟨U.1.le,U.2.le⟩
  unfold density
  exact add_nonneg (mul_nonneg F.le (normSq_nonneg _))
    (mul_nonneg (add_nonneg V (div_nonneg (normSq_nonneg _) F.le)) (normSq_nonneg _))

lemma axial_ext_density_positive {K c u:ℝ} {s Y D:ℂ}
    (K0:0≤K) (rt:rootEq 3 K c) (U:u∈Ioo 0 1) (s0:s≠0) (Y0:Y≠0):
    0<density 3 K c u s Y D:=by
  have F:=ext_f_pos ⟨U.1.le,U.2⟩
  have V:=ext_deformed_nonneg K0 rt ⟨U.1.le,U.2.le⟩
  have S:0<normSq s:=lt_of_le_of_ne (normSq_nonneg _) (fun h=>s0 (normSq_eq_zero.mp h.symm))
  have YN:0<normSq Y:=lt_of_le_of_ne (normSq_nonneg _) (fun h=>Y0 (normSq_eq_zero.mp h.symm))
  unfold density
  exact add_pos_of_nonneg_of_pos (mul_nonneg F.le (normSq_nonneg _))
    (mul_pos (add_pos_of_nonneg_of_pos V (div_pos S F)) YN)

end AdS4CFT3.Planar.Hydro.FiniteKStability.ExtremalAxial
