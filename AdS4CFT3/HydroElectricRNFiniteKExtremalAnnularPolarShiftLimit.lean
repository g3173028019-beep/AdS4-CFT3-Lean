import AdS4CFT3.HydroElectricRNFiniteKExtremalAnnularPolarMomentumCore
import AdS4CFT3.HydroElectricRNFiniteKExtremalAnnularHomogeneousLimit
noncomputable section
set_option maxHeartbeats 250000
open Real Complex Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.ExtremalAxial
open Polar Polar.Extremal

theorem small_K_shift_limits {ι:Type*} {l:Filter ι} {K:ι→ℝ}
    (Kpos:∀i,0<K i) (L:Tendsto K l (𝓝 0)):
    Tendsto (fun i=>(b (K i) (rootP 3 (K i)):ℂ)) l (𝓝 0)∧
    Tendsto (fun i=>(b (K i) (rootM 3 (K i)):ℂ)) l (𝓝 0)∧
    Tendsto (fun i=>((rootM 3 (K i)/K i:ℝ):ℂ)) l (𝓝 (-1)):=by
  have k:Tendsto (fun i=>(K i:ℂ)) l (𝓝 0):=by
    simpa [Function.comp_def] using Complex.continuous_ofReal.continuousAt.tendsto.comp L
  have p:=rootP_continuous_ext.continuousAt.tendsto.comp L
  rw [rootP_zero_ext] at p
  have P0:Tendsto (fun i=>(rootP 3 (K i):ℂ)) l (𝓝 12):=by
    simpa [Function.comp_def] using Complex.continuous_ofReal.continuousAt.tendsto.comp p
  constructor
  · unfold b
    push_cast
    simpa [Pi.div_def] using (k.pow 2).div (P0.const_mul 2) (show 2*(12:ℂ)≠0 by norm_num)
  constructor
  · have T:Tendsto (fun i=> -(K i:ℂ)*(rootP 3 (K i):ℂ)/24) l (𝓝 0):=by
      simpa [Pi.div_def] using ((k.neg.mul P0).div_const 24)
    apply T.congr'
    exact Eventually.of_forall (fun i=>by
      change -(K i:ℂ)*(rootP 3 (K i):ℂ)/24=(b (K i) (rootM 3 (K i)):ℂ)
      exact_mod_cast (ext_root_minus_special_shift (Kpos i)).symm)
  · have T:Tendsto (fun i=> -(12:ℂ)/(rootP 3 (K i):ℂ)) l (𝓝 (-1)):=by
      simpa [Pi.div_def] using (tendsto_const_nhds (x:=-(12:ℂ))).div P0 (by norm_num)
    apply T.congr'
    exact Eventually.of_forall (fun i=>by
      change -(12:ℂ)/(rootP 3 (K i):ℂ)=((rootM 3 (K i)/K i:ℝ):ℂ)
      exact_mod_cast (ext_root_minus_ratio (Kpos i)).symm)

theorem small_K_partner_den_limits {ι:Type*} {l:Filter ι} {K:ι→ℝ}
    (Kpos:∀i,0<K i) (L:Tendsto K l (𝓝 0)) {s:ℂ} (S:s∈closedPuncturedRight):
    Tendsto (fun i=>annularPartnerDenominator (K i) (rootP 3 (K i)) s) l (𝓝 (-(s^2)))∧
    Tendsto (fun i=>annularPartnerDenominator (K i) (rootM 3 (K i)) s) l (𝓝 (-(s^2))):=by
  have k:Tendsto (fun i=>(K i:ℂ)) l (𝓝 0):=by
    simpa [Function.comp_def] using Complex.continuous_ofReal.continuousAt.tendsto.comp L
  obtain ⟨AP,AM⟩:=actual_extremal_axial_root_limits L S
  obtain ⟨BP,BM,_⟩:=small_K_shift_limits Kpos L
  constructor
  · have T:=((BP.mul AP).sub (k.div_const 2)).sub_const (s^2)
    simp only [zero_mul,zero_div,sub_zero,zero_sub] at T
    apply T.congr'
    exact Eventually.of_forall (fun i=>(annular_partner_den_reduced (Kpos i)
      (roots (by norm_num:0≤(3:ℝ)) (Kpos i).le).1 s).symm)
  · have T:=((BM.mul AM).sub (k.div_const 2)).sub_const (s^2)
    simp only [zero_mul,zero_div,sub_zero,zero_sub] at T
    apply T.congr'
    exact Eventually.of_forall (fun i=>(annular_partner_den_reduced (Kpos i)
      (roots (by norm_num:0≤(3:ℝ)) (Kpos i).le).2 s).symm)

end AdS4CFT3.Planar.Hydro.FiniteKStability.ExtremalAxial
