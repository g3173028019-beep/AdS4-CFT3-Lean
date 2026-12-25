import AdS4CFT3.HydroElectricRNFiniteKExtremalAnnularAxialMomentum
import AdS4CFT3.HydroElectricRNFiniteKExtremalAnnularResponseMatrix
import AdS4CFT3.HydroElectricRNFiniteKExtremalOpticalThresholdLabCalibration
import AdS4CFT3.HydroElectricRNFiniteKExtremalShearThresholdKubo
/-!
# Actual zero-momentum reduction of the extremal transverse response

For fixed nonzero closed-causal frequency, the true finite-K
axial master responses converge to their true homogeneous
tensor and optical channels. The charge-momentum mixing
vanishes with k, as required by rotational invariance.
No limit of the singular polar chart is needed, nor is
a simultaneous zero-frequency limit asserted.
-/
noncomputable section
set_option maxHeartbeats 350000
open Real Complex Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.ExtremalAxial
open Polar.Extremal HomogeneousOptical

lemma rootP_zero_ext:rootP 3 0=12:=by unfold rootP c0;norm_num [Real.sqrt_eq_iff_mul_self_eq]
lemma rootM_zero_ext:rootM 3 0=0:=by unfold rootM c0;norm_num [Real.sqrt_eq_iff_mul_self_eq]
lemma delta_zero_ext:delta 3 0=12:=by rw [delta,rootP_zero_ext,rootM_zero_ext];norm_num
lemma rootP_continuous_ext:Continuous (rootP 3):=by
  unfold rootP
  exact (continuous_const.add (Real.continuous_sqrt.comp (continuous_const.add (continuous_const.mul continuous_id)))).div_const 2
lemma rootM_continuous_ext:Continuous (rootM 3):=by
  unfold rootM
  exact (continuous_const.sub (Real.continuous_sqrt.comp (continuous_const.add (continuous_const.mul continuous_id)))).div_const 2

lemma actual_annular_homogeneous_optical {s:ℂ} (S:s∈closedPuncturedRight):
    extAxialAnnularGreen 0 0 s=thresholdOpticalGreen s:=by
  obtain ⟨Y,D,A,Y0,G⟩:=actual_axial_annular_unit (show 0≤(0:ℝ) by norm_num) homogeneous_optical_root S
  rw [←G,actual_extremal_threshold_canonical_calibration S.1 (by simpa using S.2) A,Y0,one_mul]

lemma actual_annular_homogeneous_shear {s:ℂ} (S:s∈closedPuncturedRight):
    extAxialAnnularGreen 0 12 s=shearThresholdNormalizedSlope s/s-s:=by
  have s0:s≠0:=by simpa using S.2
  obtain ⟨Y,D,A,Y0,E⟩:=actual_shear_threshold_unit_tensor S.1 s0
  have A':RegularEF 3 0 12 s Y D:=by norm_num [c0] at A;exact A
  have rt:rootEq 3 0 12:=by norm_num [rootEq,c0]
  let Z:=fun u=>s⁻¹*Y u
  let Q:=fun u=>s⁻¹*D u
  have J:RegularEF 3 0 12 s Z Q:=A'.scale _
  have src:Z 0=1:=by unfold Z;rw [Y0,inv_mul_cancel₀ s0]
  rw [←actual_axial_annular_value (by norm_num) rt S J src]
  unfold canonical
  rw [src,mul_one]
  unfold Q
  rw [E]
  ring

theorem actual_extremal_axial_root_limits {ι:Type*} {l:Filter ι} {K:ι→ℝ}
    (L:Tendsto K l (𝓝 0)) {s:ℂ} (S:s∈closedPuncturedRight):
    Tendsto (fun k=>extAxialAnnularGreen (K k) (rootP 3 (K k)) s) l
      (𝓝 (shearThresholdNormalizedSlope s/s-s))∧
    Tendsto (fun k=>extAxialAnnularGreen (K k) (rootM 3 (K k)) s) l
      (𝓝 (thresholdOpticalGreen s)):=by
  have p:=rootP_continuous_ext.continuousAt.tendsto.comp L
  have m:=rootM_continuous_ext.continuousAt.tendsto.comp L
  have P:=actual_axial_green_momentum_limit L p (by norm_num) (roots (by norm_num:0≤(3:ℝ)) (show 0≤(0:ℝ) by norm_num)).1 S
  have M:=actual_axial_green_momentum_limit L m (by norm_num) (roots (by norm_num:0≤(3:ℝ)) (show 0≤(0:ℝ) by norm_num)).2 S
  rw [rootP_zero_ext,actual_annular_homogeneous_shear S] at P
  rw [rootM_zero_ext,actual_annular_homogeneous_optical S] at M
  exact ⟨P,M⟩

theorem actual_extremal_transverse_matrix_homogeneous_limit {ι:Type*} {l:Filter ι}
    {K m:ι→ℝ} (KL:Tendsto K l (𝓝 0)) (ML:Tendsto m l (𝓝 0))
    {s:ℂ} (S:s∈closedPuncturedRight):
    Tendsto (fun i=>extAnnularYY (K i) s) l (𝓝 (shearThresholdNormalizedSlope s/s-s))∧
    Tendsto (fun i=>extAnnularYA (K i) (m i) s) l (𝓝 0)∧
    Tendsto (fun i=>extAnnularAA (K i) s) l (𝓝 (thresholdOpticalGreen s)):=by
  obtain ⟨P,M⟩:=actual_extremal_axial_root_limits KL S
  have p0:=rootP_continuous_ext.continuousAt.tendsto.comp KL
  have m0:=rootM_continuous_ext.continuousAt.tendsto.comp KL
  rw [rootP_zero_ext] at p0
  rw [rootM_zero_ext] at m0
  have P0:Tendsto (fun i=>(rootP 3 (K i):ℂ)) l (𝓝 12):=by
    simpa [Function.comp_def] using Complex.continuous_ofReal.continuousAt.tendsto.comp p0
  have M0:Tendsto (fun i=>(rootM 3 (K i):ℂ)) l (𝓝 0):=by
    simpa [Function.comp_def] using Complex.continuous_ofReal.continuousAt.tendsto.comp m0
  have d:Tendsto (fun i=>(delta 3 (K i):ℂ)) l (𝓝 12):=by
    simpa [delta] using P0.sub M0
  have zm:Tendsto (fun i=>(m i:ℂ)) l (𝓝 0):=by
    simpa [Function.comp_def] using Complex.continuous_ofReal.continuousAt.tendsto.comp ML
  refine ⟨?_,?_,?_⟩
  · have T:=((P0.mul P).sub (M0.mul M)).div d (show (12:ℂ)≠0 by norm_num)
    simpa [extAnnularYY,extResponseYY,Pi.div_def] using T
  · have T:=(zm.mul (P.sub M)).div d (show (12:ℂ)≠0 by norm_num)
    simpa [extAnnularYA,extResponseYA,Pi.div_def] using T
  · have T:=((P0.mul M).sub (M0.mul P)).div d (show (12:ℂ)≠0 by norm_num)
    simpa [extAnnularAA,extResponseAA,Pi.div_def] using T

end AdS4CFT3.Planar.Hydro.FiniteKStability.ExtremalAxial
