import AdS4CFT3.DiskQESDipoleSourceJet

/-!
# True generated dipole and third harmonic forcing at the UV rim

The exceptional leading response has actual cubic height and
quadratic slope, and the source-driven equation makes its second
radial derivative linear in depth. This controls the *total*
nonlinear source at the rim: every energy and its derivative
vanishes, normalized radial current has finite limit, and its
angular companion goes to zero despite the singular Jacobi
weight. Both generated source profiles therefore tend to zero.
-/
noncomputable section
open Real Set Filter
open scoped Topology
namespace AdS4CFT3.DiskQES.Dipole
open AnnularRT Harmonic

theorem dipole_leading_rim_vanish {j : ℝ→ℝ} (J : Angular.InteriorSource j):
    Tendsto (response j) (𝓝[>] (0:ℝ)) (𝓝 0) ∧
    Tendsto (responseSlope j) (𝓝[>] (0:ℝ)) (𝓝 0) ∧
    Tendsto (deriv (responseSlope j)) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  obtain ⟨U,V⟩:=actual_dipole_leading_rim_jet J
  have D:=actual_dipole_second_rim J
  have X:Tendsto (fun t:ℝ=>t) (𝓝[>] (0:ℝ)) (𝓝 0):=tendsto_id.mono_left nhdsWithin_le_nhds
  have A:=U.mul (X.pow 3);norm_num at A
  have B:=V.mul (X.pow 2);norm_num at B
  have C:=D.mul X;norm_num at C
  refine ⟨A.congr' ?_,B.congr' ?_,C.congr' ?_⟩
  all_goals
    filter_upwards [self_mem_nhdsWithin] with t (T:0<t)
    field_simp [T.ne']

theorem dipole_leading_current_rim {j : ℝ→ℝ} (J : Angular.InteriorSource j):
    Tendsto (fun t=>radialWeight t*responseSlope j t) (𝓝[>] (0:ℝ)) (𝓝 (rimAmplitude j)) ∧
      Tendsto (fun t=>angularWeight t*response j t) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  obtain ⟨U,V⟩:=actual_dipole_leading_rim_jet J
  have X:Tendsto (fun t:ℝ=>t) (𝓝[>] (0:ℝ)) (𝓝 0):=tendsto_id.mono_left nhdsWithin_le_nhds
  have C:Continuous ang:=by unfold ang;fun_prop
  have G:=C.continuousAt.continuousWithinAt.tendsto (x:=(0:ℝ)) (s:=Ioi (0:ℝ))
  norm_num [ang] at G
  have A:=G.mul V;rw [one_mul] at A
  have B:=(U.mul X).div G one_ne_zero;rw [mul_zero,zero_div] at B
  refine ⟨A.congr' ?_,B.congr' ?_⟩
  · filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ)<1 by norm_num)] with t T
    unfold radialWeight ang;field_simp [T.1.ne'] <;>ring
  · filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ)<1 by norm_num)] with t T
    change (response j t/t^3*t)/ang t=angularWeight t*response j t
    unfold angularWeight ang;field_simp [T.1.ne',(gap_positive ⟨T.1.le,T.2⟩).ne'] <;>ring

theorem dipole_leading_energy_rim {j : ℝ→ℝ} (J : Angular.InteriorSource j):
    Tendsto (modeRadialEnergy (responseSlope j)) (𝓝[>] (0:ℝ)) (𝓝 0) ∧
    Tendsto (modeAngularEnergy 1 (response j)) (𝓝[>] (0:ℝ)) (𝓝 0) ∧
    Tendsto (radialEnergySlope j) (𝓝[>] (0:ℝ)) (𝓝 0) ∧
    Tendsto (angularEnergySlope j) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  obtain ⟨U,V,W⟩:=dipole_leading_rim_vanish J
  have X:Tendsto (fun t:ℝ=>t) (𝓝[>] (0:ℝ)) (𝓝 0):=tendsto_id.mono_left nhdsWithin_le_nhds
  have C:Continuous ang:=by unfold ang;fun_prop
  have G:=C.continuousAt.continuousWithinAt.tendsto (x:=(0:ℝ)) (s:=Ioi (0:ℝ))
  norm_num [ang] at G
  have A:=G.mul (V.pow 2);norm_num at A
  have B:=((U.pow 2).const_mul ((1:ℝ)^2)).div G one_ne_zero;norm_num at B
  have D:=((X.const_mul (-2)).mul (V.pow 2)).add (((G.const_mul 2).mul V).mul W)
  norm_num at D
  have E:=(((((U.const_mul 2).mul V).mul G).add ((X.const_mul 2).mul (U.pow 2))).div
    (G.pow 2) (by norm_num));norm_num at E
  refine ⟨A,B.congr ?_,D.congr ?_,E.congr ?_⟩
  · intro t;change response j t^2/ang t=modeAngularEnergy 1 (response j) t
    unfold modeAngularEnergy;norm_num
  · intro t;unfold radialEnergySlope;ring
  · intro t;unfold angularEnergySlope;rfl

theorem dipole_generated_rim_zero {j : ℝ→ℝ} (J : Angular.InteriorSource j):
    Tendsto (generatedOne j) (𝓝[>] (0:ℝ)) (𝓝 0) ∧
      Tendsto (generatedThree j) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  obtain ⟨A,B,C,D⟩:=dipole_leading_energy_rim J
  obtain ⟨P,Q⟩:=dipole_leading_current_rim J
  have J0:j 0=0:=by
    by_contra H
    exact (lt_irrefl (0:ℝ)) (J.support (subset_tsupport j H)).1
  have L:=J.continuous.continuousAt.continuousWithinAt.tendsto (x:=(0:ℝ)) (s:=Ioi (0:ℝ))
  rw [J0] at L
  have Q1:=((Q.const_mul 1).mul (A.add (B.const_mul 3))).div_const 8
  have Q3:=((Q.const_mul 1).mul (A.sub B)).div_const 8
  norm_num at Q1 Q3
  have R1:=((((Q.add L).mul ((A.const_mul 3).add B)).add (P.mul ((C.const_mul 3).add D))).neg.div_const 8).add Q1
  have R3:=((((Q.add L).mul (A.sub B)).add (P.mul (C.sub D))).neg.div_const 8).add (Q3.const_mul 3)
  norm_num at R1 R3
  constructor
  · apply R1.congr'
    filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ)<1 by norm_num)] with t T
    rw [(dipole_generated_source_jet (compact_dipole_is_split J) T).1]
    unfold angOne;ring
  · apply R3.congr'
    filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ)<1 by norm_num)] with t T
    rw [(dipole_generated_source_jet (compact_dipole_is_split J) T).2]
    unfold angThree;ring

#print axioms dipole_generated_rim_zero
end AdS4CFT3.DiskQES.Dipole
