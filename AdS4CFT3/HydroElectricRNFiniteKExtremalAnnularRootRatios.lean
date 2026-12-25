import AdS4CFT3.HydroElectricRNFiniteKMasterBasis
import AdS4CFT3.HydroElectricRNFiniteKPolarDeformation
/-!
# Exact extremal negative-root small-momentum scalings

For K>0, c_+ c_- = -12 K. Both the polar Robin shift c_minus divided by K
and algebraically-special frequency K²/(2c_-) therefore
have formulas without a vanishing denominator at K=0.
-/
noncomputable section
open Real Complex
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.ExtremalAxial
open Polar
lemma ext_root_minus_ratio {K:ℝ} (K0:0<K):
    rootM 3 K/K= -12/rootP 3 K:=by
  have p:0<rootP 3 K:=by
    have H: c0 3≤rootP 3 K:=(roots_order (by norm_num:0≤(3:ℝ)) K0.le).2.1
    norm_num [c0] at H
    linarith
  field_simp [K0.ne',p.ne']
  linear_combination (norm:=ring) root_product (by norm_num:0≤(3:ℝ)) K0.le

lemma ext_root_minus_special_shift {K:ℝ} (K0:0<K):
    b K (rootM 3 K)=-K*rootP 3 K/24:=by
  have m:rootM 3 K≠0:=by
    intro z
    have H:=root_product (by norm_num:0≤(3:ℝ)) K0.le
    rw [z,mul_zero] at H
    nlinarith
  unfold b
  field_simp [m]
  linear_combination (norm:=ring) 2*root_product (by norm_num:0≤(3:ℝ)) K0.le


end AdS4CFT3.Planar.Hydro.FiniteKStability.ExtremalAxial
