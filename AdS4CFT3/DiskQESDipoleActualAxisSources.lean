import AdS4CFT3.DiskQESDipoleGeneratedRim
import AdS4CFT3.DiskQESDipoleRegularCubicAxisWeights
import AdS4CFT3.DiskQESAngularGeneratedAxisWeights

/-!
# Actual generated dipole and third harmonic axis weights

The leading distributed response is exactly c times the exceptional
regular dipole on an axis neighborhood. Its true cubic sources
therefore equal the precisely cancelled regular profiles, including
the total derivatives. The first source is weighted by the exceptional
reduction-of-order branches; the third uses the ordinary n=3 branches.
The square-root axis mode equals (1+t) B_1, so its cubic power has
the exact B_3 instead of an ill-defined n=1 Wronskian.
-/
noncomputable section
open Real Set Filter
open scoped Topology
namespace AdS4CFT3.DiskQES.Dipole
open Harmonic Renyi.Disk

theorem actual_dipole_axis_generated {j : ℝ→ℝ} (J : Angular.InteriorSource j):
    ∀ᶠ t in 𝓝[<] (1:ℝ),
      generatedOne j t=(axisAmplitude j)^3/4*axisMode t*(3*t^2+1)/t^2 ∧
      generatedThree j t= -((axisAmplitude j)^3/4)*(axisMode t)^3/t^2 := by
  obtain ⟨a,A,H⟩:=mem_nhdsLT_iff_exists_Ioo_subset.mp (dipole_axis_exterior J)
  filter_upwards [Ioo_mem_nhdsLT (show max 0 a<1 from max_lt zero_lt_one A)] with t T
  have V:t∈Ioo (0:ℝ) 1:=⟨(le_max_left _ _).trans_lt T.1,T.2⟩
  have W:t∈Ioo a 1:=⟨(le_max_right _ _).trans_lt T.1,T.2⟩
  have E1:deriv (radOne 1 (response j) (responseSlope j)) t=
      deriv (radOne 1 (fun x=>axisAmplitude j*axisMode x) (fun x=>axisAmplitude j*axisSlope x)) t:=by
    apply Filter.EventuallyEq.deriv_eq
    filter_upwards [Ioo_mem_nhds W.1 W.2] with x X
    obtain ⟨P,Q⟩:=H X;unfold radOne modeRadialEnergy modeAngularEnergy;rw [P,Q]
  have E3:deriv (radThree 1 (response j) (responseSlope j)) t=
      deriv (radThree 1 (fun x=>axisAmplitude j*axisMode x) (fun x=>axisAmplitude j*axisSlope x)) t:=by
    apply Filter.EventuallyEq.deriv_eq
    filter_upwards [Ioo_mem_nhds W.1 W.2] with x X
    obtain ⟨P,Q⟩:=H X;unfold radThree modeRadialEnergy modeAngularEnergy;rw [P,Q]
  have F1:angOne 1 (response j) (responseSlope j) t=
      angOne 1 (fun x=>axisAmplitude j*axisMode x) (fun x=>axisAmplitude j*axisSlope x) t:=by
    obtain ⟨P,Q⟩:=H W;unfold angOne modeRadialEnergy modeAngularEnergy;rw [P,Q]
  have F3:angThree 1 (response j) (responseSlope j) t=
      angThree 1 (fun x=>axisAmplitude j*axisMode x) (fun x=>axisAmplitude j*axisSlope x) t:=by
    obtain ⟨P,Q⟩:=H W;unfold angThree modeRadialEnergy modeAngularEnergy;rw [P,Q]
  constructor
  · unfold generatedOne sourceOne;rw [E1,F1];exact dipole_first_source_exact V (axisAmplitude j)
  · unfold generatedThree sourceThree;rw [E3,F3];exact dipole_third_source_exact V (axisAmplitude j)

theorem actual_dipole_first_axis_weights {j : ℝ→ℝ} (J : Angular.InteriorSource j):
    Tendsto (fun t=>rimMode t*generatedOne j t) (𝓝[<] (1:ℝ)) (𝓝 ((axisAmplitude j)^3/2)) ∧
      Tendsto (fun t=>axisMode t*generatedOne j t) (𝓝[<] (1:ℝ)) (𝓝 0) := by
  constructor
  · apply (dipole_first_rim_weight_axis_limit (axisAmplitude j)).congr'
    filter_upwards [actual_dipole_axis_generated J,Ioo_mem_nhdsLT (show (0:ℝ)<1 by norm_num)] with t E T
    rw [dipole_first_source_exact T (axisAmplitude j),E.1]
  · apply (dipole_first_regular_weight_axis_limit (axisAmplitude j)).congr'
    filter_upwards [actual_dipole_axis_generated J,Ioo_mem_nhdsLT (show (0:ℝ)<1 by norm_num)] with t E T
    rw [dipole_first_source_exact T (axisAmplitude j),E.1]

theorem axisMode_B_one {t : ℝ} (T : t∈Ioo (0:ℝ) 1):
    axisMode t=(1+t)*B 1 t := by
  have BV:0<B 1 t:=rpow_pos_of_pos (pos T.1.le T.2) _
  have E:(B 1 t)^2=ratio t:=by
    unfold B
    rw [←rpow_two,←rpow_mul (pos T.1.le T.2).le]
    norm_num
  have H:((1+t)*B 1 t)^2=(axisMode t)^2:=by
    rw [mul_pow,E,axis_square ⟨T.1.le,T.2⟩];unfold ratio
    field_simp [show 1+t≠0 by linarith only [T.1]] <;>ring
  have Y:0<(1+t)*B 1 t:=mul_pos (by linarith only [T.1]) BV
  exact (sq_eq_sq₀ (axis_positive ⟨T.1.le,T.2⟩).le Y.le).mp H.symm

theorem dipole_axis_cube_B_three {t : ℝ} (T : t∈Ioo (0:ℝ) 1):
    (axisMode t)^3=(1+t)^3*B 3 t := by
  rw [axisMode_B_one T,mul_pow,←Angular.regular_B_cube 1 T]
  norm_num

theorem dipole_third_axis_weight_formula (c : ℝ) {t : ℝ} (T : t∈Ioo (0:ℝ) 1):
    Angular.anchorMode 3 t*(-(c^3/4)*(axisMode t)^3/t^2)=
      -(c^3/4)*(1+t)^3/t^2*((1+3*t)*(B 3 t)^2-(1-3*t))/Angular.wr 3 ∧
    U 3 t*(-(c^3/4)*(axisMode t)^3/t^2)=
      -(c^3/4)*(1+t)^3/t^2*(1+3*t)*(B 3 t)^2 := by
  rw [dipole_axis_cube_B_three T]
  have V:0<B 3 t:=rpow_pos_of_pos (pos T.1.le T.2) _
  unfold Angular.anchorMode U
  rw [Angular.reciprocal_power 3 T]
  constructor <;>field_simp [V.ne',(Angular.wr_pos (by norm_num:1<(3:ℝ))).ne'] <;>ring

theorem actual_dipole_third_axis_weights {j : ℝ→ℝ} (J : Angular.InteriorSource j):
    (∃L:ℝ,Tendsto (fun t=>Angular.anchorMode 3 t*generatedThree j t) (𝓝[<] (1:ℝ)) (𝓝 L)) ∧
      (∃L:ℝ,Tendsto (fun t=>U 3 t*generatedThree j t) (𝓝[<] (1:ℝ)) (𝓝 L)) := by
  let c:=axisAmplitude j
  let f:=fun t:ℝ=> -(c^3/4)*(1+t)^3/t^2*((1+3*t)*(B 3 t)^2-(1-3*t))/Angular.wr 3
  let g:=fun t:ℝ=> -(c^3/4)*(1+t)^3/t^2*(1+3*t)*(B 3 t)^2
  have C:=Angular.B_axis_continuous (show (0:ℝ)<3 by norm_num)
  have F:ContinuousAt f 1:=by unfold f;fun_prop (disch:=norm_num)
  have G:ContinuousAt g 1:=by unfold g;fun_prop (disch:=norm_num)
  constructor
  · refine ⟨f 1,?_⟩
    apply (F.continuousWithinAt.tendsto (s:=Iio (1:ℝ))).congr'
    filter_upwards [actual_dipole_axis_generated J,Ioo_mem_nhdsLT (show (0:ℝ)<1 by norm_num)] with t E T
    rw [E.2];exact (dipole_third_axis_weight_formula c T).1.symm
  · refine ⟨g 1,?_⟩
    apply (G.continuousWithinAt.tendsto (s:=Iio (1:ℝ))).congr'
    filter_upwards [actual_dipole_axis_generated J,Ioo_mem_nhdsLT (show (0:ℝ)<1 by norm_num)] with t E T
    rw [E.2];exact (dipole_third_axis_weight_formula c T).2.symm

#print axioms actual_dipole_first_axis_weights
#print axioms actual_dipole_third_axis_weights
end AdS4CFT3.DiskQES.Dipole
