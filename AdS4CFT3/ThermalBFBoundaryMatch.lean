import AdS4CFT3.ThermalBFCurrent
import AdS4CFT3.ThermalKMS

/-! An independent CFT/gravity match at *exact* BF saturation. The boundary
retarded loss is the discontinuity between two Wightman edges of the
R×H² half-period position kernel, with the absolute coefficient independently
fixed by the coalescing Euclidean bulk delta-source normalization. -/
namespace AdS4CFT3.Scalar.Thermal
open Complex Real Filter Set
open scoped Topology
noncomputable section

def bfPositionNorm:ℝ:=(4*Real.pi)⁻¹
lemma bf_gamma_three_halves:Real.Gamma (3/2)=Real.sqrt Real.pi/2:=by
  rw[show (3/2:ℝ)=1/2+1 by norm_num,Real.Gamma_add_one (by norm_num),Real.Gamma_one_half_eq];ring
lemma bf_norm_mass_formula {s:ℝ}(S:0<s):
    bulkPositionNorm s/(4*s^2)=Real.Gamma (3/2+s)/(2*Real.pi^(3/2:ℝ)*Real.Gamma (1+s)):=by
  rw[bulkPositionNorm,kernelMass_gamma (by linarith:3/2<3/2+s),show (3/2+s)-3/2=s by ring,add_comm (1:ℝ) s,Real.Gamma_add_one S.ne']
  field_simp [S.ne',Real.Gamma_pos_of_pos S,Real.Gamma_pos_of_pos (show 0<3/2+s by linarith),Real.rpow_pos_of_pos Real.pi_pos (3/2)] <;> ring
theorem bf_position_normalization:Tendsto (fun s:ℝ=>bulkPositionNorm s/(4*s^2)) (𝓝[>]0) (𝓝 bfPositionNorm):=by
  let f:=fun s:ℝ=>Real.Gamma (3/2+s)/(2*Real.pi^(3/2:ℝ)*Real.Gamma (1+s))
  have GC (c:ℝ) (hc:0<c) :ContinuousAt (fun s:ℝ=>Real.Gamma (c+s)) 0:=by
    have J:= (Real.hasDerivAt_Gamma_of_pos hc).continuousAt
    exact (show ContinuousAt Real.Gamma (c+0) from by simpa only[add_zero] using J).comp (f:=fun s:ℝ=>c+s) (by fun_prop)
  have H:ContinuousAt f 0:=(GC _ (by norm_num)).div (continuousAt_const.mul (GC _ one_pos)) (by simp [Real.pi_ne_zero];positivity)
  have E:f 0=bfPositionNorm:=by
    unfold f bfPositionNorm;rw[add_zero,add_zero,Real.Gamma_one,mul_one,bf_gamma_three_halves,show (3/2:ℝ)=1+1/2 by norm_num,Real.rpow_add Real.pi_pos,Real.rpow_one,←Real.sqrt_eq_rpow]
    field_simp[Real.pi_ne_zero,(Real.sqrt_pos.mpr Real.pi_pos).ne'] <;> ring
  rw[←E];apply H.continuousWithinAt.tendsto.congr';filter_upwards[self_mem_nhdsWithin] with s S using (bf_norm_mass_formula (show 0<s from S)).symm
lemma bf_cft_half_exact (k w:ℝ):cftHalfTransform (3/2) k w=
    ((2*Real.pi^2/(Real.cosh (Real.pi*k)+Real.cosh (Real.pi*w)):ℝ):ℂ):=by
  have T:=boundary_thermal_profile_range (s:=0) (by norm_num) k w
  simp only[add_zero,Real.Gamma_one,mul_one,bf_gamma_three_halves,gammaProfile,Complex.ofReal_zero,(bfHalf_coords k w).1,(bfHalf_coords k w).2,bfHalf_gamma] at T
  let x:=Real.pi*((k+w)/2);let y:=Real.pi*((k-w)/2)
  have X:x+y=Real.pi*k:=by unfold x y;ring
  have Y:x-y=Real.pi*w:=by unfold x y;ring
  rw[T,show Real.pi*(-(k+w)/2)= -x by unfold x;ring,Real.cosh_neg,←X,←Y,bf_cosh_pair]
  congr 1;change Real.sqrt Real.pi/(2*(Real.sqrt Real.pi/2))*(Real.pi/Real.cosh y*(Real.pi/Real.cosh x))=_
  field_simp[(Real.sqrt_pos.mpr Real.pi_pos).ne',(Real.cosh_pos x).ne',(Real.cosh_pos y).ne'] <;> ring
theorem saturated_wightman_horizon (k w μ:ℝ){u:ℝ}(U:u∈Ioo (0:ℝ) 1):
    bfPositionNorm*(wightmanPlus (3/2) k w-wightmanMinus (3/2) k w).re=2*(bfScheme k (w:ℂ) μ).im ∧
    2*bfPositionNorm*(wightmanPlus (3/2) k w-wightmanMinus (3/2) k w).re=inwardFlux (thermalField 0 k (w:ℂ)) u:=by
  have H:bfPositionNorm*(wightmanPlus (3/2) k w-wightmanMinus (3/2) k w).re=2*(bfScheme k (w:ℂ) μ).im:=by
    rw[spectral_jump (by norm_num:(1/2:ℝ)<3/2),bf_cft_half_exact,←Complex.ofReal_mul,Complex.ofReal_re,bf_real_spectral_shape,bfOptical,bfPositionNorm]
    field_simp[Real.pi_ne_zero,show 0<Real.cosh (Real.pi*k)+Real.cosh (Real.pi*w) by positivity] <;> ring
  refine ⟨H,?_⟩;rw[(saturated_optical_theorem k w μ U).1];linear_combination 2*H
#print axioms bf_position_normalization
#print axioms saturated_wightman_horizon
end
end AdS4CFT3.Scalar.Thermal
