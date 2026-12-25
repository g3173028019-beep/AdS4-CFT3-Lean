import AdS4CFT3.DiskQESCovariantRadialJacobiFixedDepthTangent

/-! # Physical Poincaré-depth UV readout of both normal responses

The true fixed-depth differential radius and time
variations are those of the original nonlinear radial
background, with its exact compensating radial chart
tangent. The constructed background reaches h=0 and
vanishing slopes at the physical rim. Consequently
the fixed-depth radius/time normalizable coefficients
coincide with the proven cubic normal height/time
coefficients when expressed in genuine physical z,
not merely the coordinate parameter t. No finite
global perturbed cutoff inversion is asserted.
-/
noncomputable section
open Real Set Filter
open scoped Topology
namespace AdS4CFT3.DiskQES.Covariant
open Angular Harmonic AnnularRT AnnularHRT

theorem SmallActualCovariantRadialSolution.actual_background_rim_limits {Fs Ft : RadialClosedHeight}
    (S : SmallActualCovariantRadialSolution Fs Ft):
    Tendsto S.height (𝓝[>] (0:ℝ)) (𝓝 0) ∧
    Tendsto (radialClosedHeightExtension S.spaceSlope) (𝓝[>] (0:ℝ)) (𝓝 0) ∧
    Tendsto (radialClosedHeightExtension S.timeSlope) (𝓝[>] (0:ℝ)) (𝓝 0):=by
  obtain ⟨H,P,A⟩:=S.closed_background_rim_values
  have T:(0:ℝ)∈Icc 0 1:=by norm_num
  have H0:S.height 0=0:=by
    unfold SmallActualCovariantRadialSolution.height
    rw [radial_closed_height_extension_eq _ T]
    exact H
  have P0:radialClosedHeightExtension S.spaceSlope 0=0:=by
    rw [radial_closed_height_extension_eq _ T];exact P
  have A0:radialClosedHeightExtension S.timeSlope 0=0:=by
    rw [radial_closed_height_extension_eq _ T];exact A
  have HC:Continuous S.height:=radial_closed_height_extension_continuous _
  have PC:=radial_closed_height_extension_continuous S.spaceSlope
  have AC:=radial_closed_height_extension_continuous S.timeSlope
  refine ⟨?_,?_,?_⟩
  · have E:=HC.continuousAt (x:=(0:ℝ)) |>.tendsto.mono_left (show 𝓝[>] (0:ℝ)≤𝓝 0 from nhdsWithin_le_nhds)
    rwa [H0] at E
  · have E:=PC.continuousAt (x:=(0:ℝ)) |>.tendsto.mono_left (show 𝓝[>] (0:ℝ)≤𝓝 0 from nhdsWithin_le_nhds)
    rwa [P0] at E
  · have E:=AC.continuousAt (x:=(0:ℝ)) |>.tendsto.mono_left (show 𝓝[>] (0:ℝ)≤𝓝 0 from nhdsWithin_le_nhds)
    rwa [A0] at E

theorem SmallActualCovariantRadialSolution.actual_fixed_depth_uv_readout {Fs Ft : RadialClosedHeight}
    (S : SmallActualCovariantRadialSolution Fs Ft) (v w:ℝ→ℝ) {p j:ℝ}
    (V:Tendsto (fun t=>v t/t^3) (𝓝[>] (0:ℝ)) (𝓝 p))
    (W:Tendsto (fun t=>w t/t^3) (𝓝[>] (0:ℝ)) (𝓝 j)):
    Tendsto (fun t=>S.fixedDepthRadiusVariation v t/(S.dimensionlessDepth t)^3) (𝓝[>] (0:ℝ)) (𝓝 p) ∧
    Tendsto (fun t=>S.fixedDepthTimeVariation v w t/(S.dimensionlessDepth t)^3) (𝓝[>] (0:ℝ)) (𝓝 j):=by
  obtain ⟨H,P,A⟩:=S.actual_background_rim_limits
  have U:Tendsto (fun t:ℝ=>t) (𝓝[>] (0:ℝ)) (𝓝 0):=nhdsWithin_le_nhds
  have X:Tendsto (fun t=>exp (S.height t)) (𝓝[>] (0:ℝ)) (𝓝 1):=by
    simpa only [exp_zero,Function.comp_def] using continuous_exp.continuousAt.tendsto.comp H
  have Z:Continuous ang:=by unfold ang;fun_prop
  have G:Tendsto (fun t=>sqrt (ang t)) (𝓝[>] (0:ℝ)) (𝓝 1):=by
    have K:=Z.continuousAt (x:=(0:ℝ)) |>.sqrt |>.tendsto.mono_left (show 𝓝[>] (0:ℝ)≤𝓝 0 from nhdsWithin_le_nhds)
    simpa [ang] using K
  have D:Tendsto (fun t=>1+t*radialClosedHeightExtension S.spaceSlope t) (𝓝[>] (0:ℝ)) (𝓝 1):=by
    simpa only [mul_zero,add_zero] using (U.mul P).const_add 1
  have R0:=V.div (((X.pow 2).mul G).mul D) (by norm_num : (1:ℝ)^2*1*1≠0)
  have C0:Tendsto (fun t=>t*radialClosedHeightExtension S.timeSlope t/(1+t*radialClosedHeightExtension S.spaceSlope t))
      (𝓝[>] (0:ℝ)) (𝓝 0):=by
    have E:=(U.mul A).div D (by norm_num : (1:ℝ)≠0)
    rw [mul_zero,zero_div] at E
    apply E.congr
    intro t
    rfl
  have T0:=(W.sub (C0.mul V)).div (X.pow 3) (by norm_num : (1:ℝ)^3≠0)
  simp only [one_pow,one_mul,mul_one,div_one] at R0
  simp only [zero_mul,sub_zero,one_pow,div_one] at T0
  constructor
  · apply R0.congr'
    filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ)<1 by norm_num)] with t T
    change (v t/t^3)/(exp (S.height t)^2*sqrt (ang t)*(1+t*radialClosedHeightExtension S.spaceSlope t))=
      S.fixedDepthRadiusVariation v t/(S.dimensionlessDepth t)^3
    unfold SmallActualCovariantRadialSolution.fixedDepthRadiusVariation SmallActualCovariantRadialSolution.dimensionlessDepth depth
    rw [mul_pow]
    field_simp [T.1.ne',(exp_pos _).ne',(sqrt_pos.mpr (ang_pos T)).ne',(S.fixed_depth_denominator_positive T).ne']
    <;> ring
  · apply T0.congr'
    filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ)<1 by norm_num)] with t T
    change (w t/t^3-(t*radialClosedHeightExtension S.timeSlope t/(1+t*radialClosedHeightExtension S.spaceSlope t))*(v t/t^3))/
      exp (S.height t)^3=S.fixedDepthTimeVariation v w t/(S.dimensionlessDepth t)^3
    unfold SmallActualCovariantRadialSolution.fixedDepthTimeVariation SmallActualCovariantRadialSolution.dimensionlessDepth depth
    rw [mul_pow]
    ring

theorem SmallActualCovariantRadialSolution.actual_state_jacobi_mode_physical_depth_uv {Fs Ft : RadialClosedHeight}
    (S : SmallActualCovariantRadialSolution Fs Ft) (F J:DiskGradientL2) (q:ℕ) (β:ℝ):
    let u:=S.stateJacobiResponse F J
    ∃v w:ℝ→ℝ,∃p j:ℝ,
      GlobalMeasuredC1Mode (S.jacobiHeightMoment u 0 q β) (S.jacobiHeightRadialMoment u 0 q β) v ∧
      GlobalMeasuredC1Mode (S.jacobiHeightMoment u 1 q β) (S.jacobiHeightRadialMoment u 1 q β) w ∧
      Tendsto (S.classicalModeSpatialFlux v w) (𝓝[>] (0:ℝ)) (𝓝 p) ∧
      Tendsto (S.classicalModeTemporalFlux v w) (𝓝[>] (0:ℝ)) (𝓝 j) ∧
      Tendsto (fun t=>S.fixedDepthRadiusVariation v t/(S.dimensionlessDepth t)^3) (𝓝[>] (0:ℝ)) (𝓝 (p/3)) ∧
      Tendsto (fun t=>S.fixedDepthTimeVariation v w t/(S.dimensionlessDepth t)^3) (𝓝[>] (0:ℝ)) (𝓝 (-j/3)):=by
  obtain ⟨v,w,p,j,V,W,P,Q,_,_,R,T⟩:=S.actual_state_jacobi_all_mode_uv F J q β
  obtain ⟨A,B⟩:=S.actual_fixed_depth_uv_readout v w R T
  exact ⟨v,w,p,j,V,W,P,Q,A,B⟩

#print axioms SmallActualCovariantRadialSolution.actual_state_jacobi_mode_physical_depth_uv
end AdS4CFT3.DiskQES.Covariant
