import AdS4CFT3.DiskQESAngularMixedLowerWeightLimits
import AdS4CFT3.DiskQESDipoleActualAxisSources

/-!
# Actual lower mixed channels at zero and exceptional dipole frequency

The lower signed mode of a regular mixed triple can be zero or
one and hence cannot use the ordinary ±q normalized kernel.
When incoming modes are ≥2, its total frequency T is ≥6.
The zero output source is genuinely continuous up to the axis
with zero limit. For exceptional dipole q=1 the true singular
rim·axis product tends 1/2 and the source weighted by it is
controlled by B_(T−5)/(1+t)^5, while the regular weight uses
B_(T−3)/(1+t)^3. This gives finite limits from the actual lower
source factor, not an imposed selection of nonexceptional modes.
-/
noncomputable section
open Real Set Filter
open scoped Topology
namespace AdS4CFT3.DiskQES.Angular
open Renyi.Disk

theorem B_axis_continuous_nonneg {n : ℝ} (N : 0≤n):ContinuousAt (B n) 1 := by
  unfold B
  exact (ratioD (x:=1) (by norm_num)).continuousAt.rpow_const (Or.inr (by positivity))

theorem B_regular_axis_ratio {N : ℝ} {t : ℝ} (T : t∈Ioo (0:ℝ) 1):
    B N t/(axisGap t)^2=axialSquareRatio (N/2) t := by
  have E:B N t=(B (N/2) t)^2:=by
    unfold B
    rw [←rpow_two,←rpow_mul (pos T.1.le T.2).le]
    congr 1;ring
  rw [E,axial_square_ratio_identity (N/2) T]

theorem mixed_lower_zero_source_axis {N : ℝ} (N4 : 4<N) {F : ℝ→ℝ} (C : ContinuousAt F 1):
    Tendsto (fun t=>F t*B N t/(axisGap t)^2) (𝓝[<] (1:ℝ)) (𝓝 0) := by
  have N2:2≤N/2:=by linarith only [N4]
  have D:=axial_square_ratio_continuous N2
  have H:=D.continuousWithinAt.tendsto (s:=Iio (1:ℝ))
  have Z:axialSquareRatio (N/2) 1=0:=by
    unfold axialSquareRatio
    rw [sub_self,zero_rpow (by linarith only [N4]),zero_div]
  rw [Z] at H
  have L:=(C.continuousWithinAt.tendsto (s:=Iio (1:ℝ))).mul H
  rw [mul_zero] at L
  apply L.congr'
  filter_upwards [Ioo_mem_nhdsLT (show (0:ℝ)<1 by norm_num)] with t T
  rw [←B_regular_axis_ratio T];ring

theorem regular_B_nat_power (q : ℝ) (k : ℕ) {t : ℝ} (T : t∈Ioo (0:ℝ) 1):
    B ((k:ℝ)*q) t=(B q t)^k := by
  unfold B
  rw [←rpow_natCast,←rpow_mul (pos T.1.le T.2).le]
  congr 1;ring

theorem mixed_lower_dipole_power (N : ℝ) (k : ℕ) {t : ℝ} (T : t∈Ioo (0:ℝ) 1):
    B N t/(Dipole.axisMode t)^k=B (N-k) t/(1+t)^k := by
  rw [Dipole.axisMode_B_one T,mul_pow,←regular_B_nat_power 1 k T,mul_one]
  have A:B N t=B (N-k) t*B k t:=by
    rw [←regular_B_add (N-k) k T,sub_add_cancel]
  rw [A]
  have V:0<B (k:ℝ) t:=rpow_pos_of_pos (pos T.1.le T.2) _
  field_simp [V.ne']

theorem mixed_lower_dipole_weight_formula (N : ℝ) (F : ℝ→ℝ) {t : ℝ} (T : t∈Ioo (0:ℝ) 1):
    Dipole.rimMode t*(F t*B N t/(axisGap t)^2)=
      F t*(Dipole.rimMode t*Dipole.axisMode t)*(B (N-5) t/(1+t)^5) ∧
    Dipole.axisMode t*(F t*B N t/(axisGap t)^2)=
      F t*B (N-3) t/(1+t)^3 := by
  have A:=Dipole.axis_square ⟨T.1.le,T.2⟩
  have V:=Dipole.axis_positive ⟨T.1.le,T.2⟩
  unfold axisGap
  rw [←A]
  have R5:=mixed_lower_dipole_power N 5 T
  have R3:=mixed_lower_dipole_power N 3 T
  norm_num only [Nat.cast_ofNat] at R5 R3
  constructor
  · rw [←R5];field_simp [V.ne'] <;>ring
  · rw [show F t*B (N-3) t/(1+t)^3=F t*(B (N-3) t/(1+t)^3) by ring,←R3]
    field_simp [V.ne'] <;>ring

theorem mixed_lower_dipole_axis_limits {N : ℝ} (N5 : 5≤N) {F : ℝ→ℝ} (C : ContinuousAt F 1):
    (∃L:ℝ,Tendsto (fun t=>Dipole.rimMode t*(F t*B N t/(axisGap t)^2)) (𝓝[<] (1:ℝ)) (𝓝 L)) ∧
    (∃L:ℝ,Tendsto (fun t=>Dipole.axisMode t*(F t*B N t/(axisGap t)^2)) (𝓝[<] (1:ℝ)) (𝓝 L)) := by
  have B5:=B_axis_continuous_nonneg (sub_nonneg.mpr N5)
  have B3:=B_axis_continuous_nonneg (show 0≤N-3 by linarith only [N5])
  have A:Continuous (fun t:ℝ=>1+t):=by fun_prop
  have C0:=C.continuousWithinAt.tendsto (s:=Iio (1:ℝ))
  have C1:=A.continuousAt.continuousWithinAt.tendsto (x:=(1:ℝ)) (s:=Iio (1:ℝ))
  have D5:=(B5.continuousWithinAt.tendsto (s:=Iio (1:ℝ))).div (C1.pow 5) (by norm_num)
  have D3:=(B3.continuousWithinAt.tendsto (s:=Iio (1:ℝ))).div (C1.pow 3) (by norm_num)
  constructor
  · refine ⟨_, ((C0.mul Dipole.dipole_rim_axis_product_limit).mul D5).congr' ?_⟩
    filter_upwards [Ioo_mem_nhdsLT (show (0:ℝ)<1 by norm_num)] with t T
    exact (mixed_lower_dipole_weight_formula N F T).1.symm
  · refine ⟨_, (C0.mul D3).congr' ?_⟩
    filter_upwards [Ioo_mem_nhdsLT (show (0:ℝ)<1 by norm_num)] with t T
    change F t*(B (N-3) t/(1+t)^3)=Dipole.axisMode t*(F t*B N t/(axisGap t)^2)
    rw [(mixed_lower_dipole_weight_formula N F T).2];ring

#print axioms mixed_lower_zero_source_axis
#print axioms mixed_lower_dipole_axis_limits
end AdS4CFT3.DiskQES.Angular
