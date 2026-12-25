import AdS4CFT3.HydroElectricRNFiniteKExtremalTensorEuclideanMatch
import AdS4CFT3.HydroElectricRNFiniteKExtremalHomogeneousTensorUV
import AdS4CFT3.HydroElectricRNFiniteKExtremalEuclideanAllRootUV
/-!
# True extremal homogeneous shear small-Euclidean-frequency coefficient

The actual stress tensor source Y₀=r, not the unit axial
master source, is held fixed. At every r>0 the genuine
regular extremal c=12 mode gives an exact Schwarzschild
third normal derivative; as r→0+, its master ordinary
boundary slope converges to 1. The actual normalizable
cubic metric coefficient divided by r therefore tends to
−1/3 in these dimensionless conventions. This is the
Euclidean shear Kubo coefficient at exact extremality,
without invoking a nonextremal-temperature limit.
-/
noncomputable section
set_option maxHeartbeats 400000
open Real Complex Set Filter
open scoped Topology ComplexConjugate
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.ExtremalAxial
open Polar.ComponentCompat

lemma true_tensor_Euclidean_horizon {r:ℝ} (r0:0<r) {Y D:ℝ→ℂ}
    (A:RegularEF 3 0 (c0 3) (r:ℂ) Y D) (src:Y 0=(r:ℂ)):
    HasDerivWithinAt Y 0 (Iic 1) 1∧D 1=0:=by
  have S:0≤(r:ℂ).re:=by simpa using r0.le
  have s0:(r:ℂ)≠0:=ofReal_ne_zero.mpr r0.ne'
  obtain ⟨H,X,E,B,x0,HX,HE⟩:=axial_extremal_strong_dirichlet (by norm_num:0≤(0:ℝ))
    homogeneous_tensor_ext_root S s0 (r:ℂ)
  have eq:=axial_arbitrary_regular_unique (by norm_num:0≤(0:ℝ)) homogeneous_tensor_ext_root S s0 A B
    (src.trans x0.symm)
  have D1:=slope_eqOn A B eq (show (1:ℝ)∈Icc 0 1 by norm_num)
  have Z:D 1=0:=by rw [D1,HE];norm_num [V,c0]
  have P:∀u∈Ioo (0:ℝ) 1,HasDerivAt Y (D u) u:=by
    intro u U;obtain ⟨_,H,_,_⟩:=A.equation u U;exact H
  have Q:=horizon_derivative (A.fieldC.mono Ioc_subset_Icc_self) (A.slopeC.mono Ioc_subset_Icc_self) P
  exact ⟨Q.congr_deriv Z,Z⟩

lemma actual_tensor_Euclidean_slope_real {r:ℝ} (r0:0<r) {Y D:ℝ→ℂ}
    (A:RegularEF 3 0 (c0 3) (r:ℂ) Y D) (src:Y 0=(r:ℂ)):(D 0).im=0:=by
  have S:0≤(r:ℂ).re:=by simpa using r0.le
  have s0:(r:ℂ)≠0:=ofReal_ne_zero.mpr r0.ne'
  have e:conj (Y 0)=Y 0:=by rw [src,Complex.conj_ofReal]
  have E:=axial_arbitrary_regular_unique (by norm_num:0≤(0:ℝ)) homogeneous_tensor_ext_root S s0
    (actual_Euclidean_root_conjugate A) A e
  have D0:conj (D 0)=D 0:=slope_eqOn (actual_Euclidean_root_conjugate A) A E (by norm_num)
  have H:=congrArg Complex.im D0
  simp only [Complex.conj_im] at H
  linarith

theorem actual_tensor_Euclidean_slope_estimate {r δ:ℝ} (r0:0<r) (r1:r≤1) (δ0:0<δ) (δ1:δ≤1/2)
    {Y D:ℝ→ℂ} (A:RegularEF 3 0 (c0 3) (r:ℂ) Y D) (src:Y 0=(r:ℂ)):
    ‖D 0-1‖≤15*(22*δ+13*r/δ^4)+36*r:=by
  obtain ⟨H,T⟩:=true_tensor_Euclidean_horizon r0 A src
  have J:RealExteriorWave 0 12 r (fun u=>(Y u).re) (fun u=>(D u).re)
      (fun u=>(RNActualSecond 0 (c0 3) r Y D u).re):=by
    norm_num [c0] at *
    exact actual_Euclidean_real_wave A
  have h:HasDerivWithinAt (fun u=>(Y u).re) ((D 1).re) (Iic 1) 1:=by
    rw [T]
    exact Complex.reCLM.hasFDerivAt.comp_hasDerivWithinAt 1 H
  have E:=tensor_zero_mode_quantitative_match r0 r1 δ0 δ1 J
    (Complex.continuous_re.comp_continuousOn A.slopeC) (by rw [src,ofReal_re]) h (by rw [T,zero_re])
  have d:=actual_tensor_Euclidean_slope_real r0 A src
  have eq:D 0-1=(((D 0).re-1:ℝ):ℂ):=by apply Complex.ext <;>simp [d]
  rw [eq,Complex.norm_real,Real.norm_eq_abs]
  exact E.2

theorem true_tensor_Euclidean_UV_slope_limit {Y D:ℝ→ℝ→ℂ}
    (B:∀r:ℝ,0<r→RegularEF 3 0 (c0 3) (r:ℂ) (Y r) (D r)∧Y r 0=(r:ℂ)):
    Tendsto (fun r=>D r 0) (𝓝[>](0:ℝ)) (𝓝 (1:ℂ)):=by
  apply Metric.tendsto_nhds.2
  intro ε ε0
  let δ:=min (1/2:ℝ) (ε/1320)
  have δ0:0<δ:=lt_min (by norm_num) (by positivity)
  have δ1:δ≤1/2:=min_le_left _ _
  have δ2:δ≤ε/1320:=min_le_right _ _
  let C:=195/δ^4+36
  have C0:0<C:=by dsimp [C];positivity
  have I0:0 < min (1:ℝ) (ε/(2*C)):=lt_min (by norm_num) (by positivity)
  filter_upwards [Ioo_mem_nhdsGT I0] with r U
  have r1:r≤1:=U.2.le.trans (min_le_left _ _)
  have r2:r<ε/(2*C):=U.2.trans_le (min_le_right _ _)
  obtain ⟨A,src⟩:=B r U.1
  have H:=actual_tensor_Euclidean_slope_estimate U.1 r1 δ0 δ1 A src
  rw [dist_eq_norm]
  have C1:r*C<ε/2:=by nlinarith [(lt_div_iff₀ (show 0<2*C by positivity)).mp r2]
  have E:15*(22*δ+13*r/δ^4)+36*r=330*δ+r*C:=by unfold C;ring
  rw [E] at H
  linarith

def extremalTensorEuclideanNormal (r:ℝ) (D:ℝ→ℂ):ℂ:=((r:ℂ)^3-(r:ℂ)*D 0)/3

theorem actual_tensor_Euclidean_Kubo_limit {Y D:ℝ→ℝ→ℂ}
    (B:∀r:ℝ,0<r→RegularEF 3 0 (c0 3) (r:ℂ) (Y r) (D r)∧Y r 0=(r:ℂ)):
    (∀r:ℝ,0<r→HasDerivWithinAt (extTensorSchDD (r:ℂ) (Y r) (D r))
      (6*extremalTensorEuclideanNormal r (D r)) (Ici 0) 0)∧
    Tendsto (fun r:ℝ=>extremalTensorEuclideanNormal r (D r)/(r:ℂ))
      (𝓝[>](0:ℝ)) (𝓝 (-1/3:ℂ)):=by
  constructor
  · intro r r0
    obtain ⟨A,src⟩:=B r r0
    have S:0≤(r:ℂ).re:=by simpa using r0.le
    have s0:(r:ℂ)≠0:=ofReal_ne_zero.mpr r0.ne'
    have J:=(actual_ext_tensor_Schwarzschild_UV S s0 A (R:=1) (by simpa using src)).2.2.2
    apply J.congr_deriv
    unfold extremalTensorEuclideanNormal
    ring
  · have D0:=true_tensor_Euclidean_UV_slope_limit B
    have rL:Tendsto (fun r:ℝ=>(r:ℂ)) (𝓝[>](0:ℝ)) (𝓝 0):=by
      have h:ContinuousAt (fun r:ℝ=>(r:ℂ)) 0:=Complex.continuous_ofReal.continuousAt
      simpa using h.tendsto.mono_left nhdsWithin_le_nhds
    have E:Tendsto (fun r:ℝ=>((r:ℂ)^2-D r 0)/3) (𝓝[>](0:ℝ)) (𝓝 (-1/3:ℂ)):=by
      simpa using ((rL.pow 2).sub D0).div_const (3:ℂ)
    apply E.congr'
    filter_upwards [self_mem_nhdsWithin] with r R
    have r0:(r:ℂ)≠0:=ofReal_ne_zero.mpr (show 0<r from R).ne'
    unfold extremalTensorEuclideanNormal
    field_simp [r0] <;>ring

end AdS4CFT3.Planar.Hydro.FiniteKStability.ExtremalAxial
