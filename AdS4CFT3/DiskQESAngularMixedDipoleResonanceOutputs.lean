import AdS4CFT3.DiskQESAngularMixedDipoleResonance

/-!
# Complete lower-axis kernel cases with incoming positive integer modes

If an opposing incoming dipole makes T-q=2, the exact source
numerator vanishes and its ratio to the axis gap has a finite
limit. The exceptional output q=1 then has T=3: both proper
dipole branch weights are finite by the true rim·axis product
and the square-root regular powers. The zero output with T=4
has a generally nonzero but finite physical source at the axis;
the actual radial inverse accepts that value, rather than
requiring a spurious vanishing source.
-/
noncomputable section
open Real Set Filter
open scoped Topology
namespace AdS4CFT3.DiskQES.Angular
open Renyi.Disk

theorem resonant_dipole_weight_formula (F : ℝ→ℝ) {t : ℝ} (T : t∈Ioo (0:ℝ) 1):
    Dipole.rimMode t*(F t*B 3 t/(axisGap t)^2)=
      (F t/axisGap t)*(Dipole.rimMode t*Dipole.axisMode t)/(1+t)^3 ∧
    Dipole.axisMode t*(F t*B 3 t/(axisGap t)^2)=
      (F t/axisGap t)*B 2 t/(1+t) := by
  have A:=Dipole.axis_square ⟨T.1.le,T.2⟩
  have V:=Dipole.axis_positive ⟨T.1.le,T.2⟩
  have R3:=mixed_lower_dipole_power 3 3 T
  have R1:=mixed_lower_dipole_power 3 1 T
  norm_num only [Nat.cast_ofNat, Nat.cast_one, sub_self, show (3:ℝ)-1=2 by norm_num] at R3 R1
  have B0:B 0 t=1:=by unfold B;rw [zero_div,rpow_zero]
  rw [B0] at R3
  simp only [pow_one] at R1
  constructor
  · rw [show (F t/axisGap t)*(Dipole.rimMode t*Dipole.axisMode t)/(1+t)^3=
      (F t/axisGap t)*(Dipole.rimMode t*Dipole.axisMode t)*(1/(1+t)^3) by ring]
    rw [←R3]
    unfold axisGap;rw [←A]
    field_simp [V.ne'] <;>ring
  · rw [show (F t/axisGap t)*B 2 t/(1+t)=(F t/axisGap t)*(B 2 t/(1+t)) by ring,←R1]
    unfold axisGap;rw [←A]
    field_simp [V.ne'] <;>ring

theorem resonant_dipole_axis_limits {F : ℝ→ℝ} (D : DifferentiableAt ℝ F 1) (Z : F 1=0):
    (∃L:ℝ,Tendsto (fun t=>Dipole.rimMode t*(F t*B 3 t/(axisGap t)^2)) (𝓝[<] (1:ℝ)) (𝓝 L)) ∧
    (∃L:ℝ,Tendsto (fun t=>Dipole.axisMode t*(F t*B 3 t/(axisGap t)^2)) (𝓝[<] (1:ℝ)) (𝓝 L)) := by
  have A:=smooth_vanishing_axis_gap_limit D Z
  have X:Tendsto (fun t:ℝ=>t) (𝓝[<] (1:ℝ)) (𝓝 1):=tendsto_id.mono_left nhdsWithin_le_nhds
  have B:Tendsto (fun t:ℝ=>1+t) (𝓝[<] (1:ℝ)) (𝓝 2):=by
    have H:Tendsto (fun _ :ℝ=>(1:ℝ)) (𝓝[<] (1:ℝ)) (𝓝 1):=tendsto_const_nhds
    have L:=H.add X;norm_num at L;exact L
  have C:= (B_axis_continuous (show (0:ℝ)<2 by norm_num)).continuousWithinAt.tendsto (s:=Iio (1:ℝ))
  constructor
  · refine ⟨_,((A.mul Dipole.dipole_rim_axis_product_limit).div (B.pow 3) (by norm_num)).congr' ?_⟩
    filter_upwards [Ioo_mem_nhdsLT (show (0:ℝ)<1 by norm_num)] with t T
    exact (resonant_dipole_weight_formula F T).1.symm
  · refine ⟨_,((A.mul C).div B (by norm_num)).congr' ?_⟩
    filter_upwards [Ioo_mem_nhdsLT (show (0:ℝ)<1 by norm_num)] with t T
    exact (resonant_dipole_weight_formula F T).2.symm

theorem mixed_lower_radial_axis_finite {N : ℝ} (N4 : 4≤N) {F : ℝ→ℝ} (C : ContinuousAt F 1):
    Tendsto (fun t=>F t*B N t/(axisGap t)^2) (𝓝[<] (1:ℝ)) (𝓝 (F 1*axialSquareRatio (N/2) 1)) := by
  have N2:2≤N/2:=by linarith only [N4]
  have A:=C.continuousWithinAt.tendsto (s:=Iio (1:ℝ))
  have D:=(axial_square_ratio_continuous N2).continuousWithinAt.tendsto (s:=Iio (1:ℝ))
  apply (A.mul D).congr'
  filter_upwards [Ioo_mem_nhdsLT (show (0:ℝ)<1 by norm_num)] with t T
  rw [←B_regular_axis_ratio T];ring

theorem mixed_sum_minus_gap_positive (n m k : ℕ) (N : 1≤n) (M : 1≤m) (K : 1≤k):
    |(n:ℤ)+m-k|+2≤(n:ℤ)+m+k ∧
      (2≤k→|(n:ℤ)+m-k|+4≤(n:ℤ)+m+k) := by
  by_cases H:0≤(n:ℤ)+m-k
  · rw [abs_of_nonneg H];omega
  · rw [abs_of_neg (lt_of_not_ge H)];omega

theorem mixed_alt_plus_gap_positive (n m k : ℕ) (N : 1≤n) (M : 1≤m) (K : 1≤k):
    |(n:ℤ)-m+k|+2≤(n:ℤ)+m+k ∧
      (2≤m→|(n:ℤ)-m+k|+4≤(n:ℤ)+m+k) := by
  by_cases H:0≤(n:ℤ)-m+k
  · rw [abs_of_nonneg H];omega
  · rw [abs_of_neg (lt_of_not_ge H)];omega

theorem mixed_alt_minus_gap_positive (n m k : ℕ) (N : 1≤n) (M : 1≤m) (K : 1≤k):
    |(n:ℤ)-m-k|+2≤(n:ℤ)+m+k ∧
      (2≤n→|(n:ℤ)-m-k|+4≤(n:ℤ)+m+k) := by
  by_cases H:0≤(n:ℤ)-m-k
  · rw [abs_of_nonneg H];omega
  · rw [abs_of_neg (lt_of_not_ge H)];omega

#print axioms resonant_dipole_axis_limits
#print axioms mixed_lower_radial_axis_finite
end AdS4CFT3.DiskQES.Angular
