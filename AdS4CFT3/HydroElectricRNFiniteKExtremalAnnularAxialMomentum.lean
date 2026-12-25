import AdS4CFT3.HydroElectricRNFiniteKExtremalAnnularUVLoadComparison
/-!
# Continuous physical axial master traces under momentum change

The nonzero-frequency RN axial load is a polynomial in
radius and linear in K and the root c. Its true incoming
field and UV normal slope vary continuously with these two
physical quantities by the radial contraction estimate.
In particular the limit K→0 of the two axial master
branches is controlled without invoking a singular polar
coordinate or exchanging a frequency threshold limit.
-/
noncomputable section
set_option maxHeartbeats 350000
open Real Complex Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.ExtremalAxial
open Polar.Extremal AdS4CFT3.Scalar.Thermal Jost

lemma axial_load_difference_bound (K c K' c':ℝ) {x:ℝ} (X:x∈Ioc 0 1):
    ‖(axialAnnularData K c).V x-(axialAnnularData K' c').V x‖≤|K-K'|+|c-c'|:=by
  change ‖load 3 K c x-load 3 K' c' x‖≤_
  unfold load V
  rw [←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
  have e:K-c*(1-x)+4*3*(1-x)^2-(K'-c'*(1-x)+4*3*(1-x)^2)=
      (K-K')-(c-c')*(1-x):=by ring
  rw [e]
  refine (abs_sub_le _ 0 _).trans ?_
  simp only [sub_zero,zero_sub,abs_neg]
  rw [abs_mul,abs_of_nonneg (sub_nonneg.mpr X.2)]
  have E:|c-c'| *(1-x)≤|c-c'| *1:=
    mul_le_mul_of_nonneg_left (by linarith [X.1]) (abs_nonneg _)
  linarith

theorem actual_axial_UV_momentum_limit {ι:Type*} {l:Filter ι}
    {K Kc:ι→ℝ} {K₀ c₀:ℝ} (KL:Tendsto K l (𝓝 K₀)) (CL:Tendsto Kc l (𝓝 c₀))
    {s:ℂ} (S:s∈closedPuncturedRight) (H:ℂ):
    Tendsto (fun i=>annularUVField (axialAnnularData (K i) (Kc i)) H s) l
      (𝓝 (annularUVField (axialAnnularData K₀ c₀) H s))∧
    Tendsto (fun i=>annularUVSlope (axialAnnularData (K i) (Kc i)) H s) l
      (𝓝 (annularUVSlope (axialAnnularData K₀ c₀) H s)):=by
  let A:=axialAnnularData K₀ c₀
  let B:=fun i=>axialAnnularData (K i) (Kc i)
  let ρ:=fun i=>|K₀-K i|+|c₀-Kc i|
  let cap:=A.M+2
  have cap0:0≤cap:=by unfold cap;linarith [A.cap]
  have s0:s≠0:=by simpa using S.2
  have sp:=norm_pos_iff.mpr s0
  let r:=1+2*cap/‖s‖
  have r0:0<r:=by dsimp [r];positivity
  have rEq:‖s‖*r=‖s‖+2*cap:=by unfold r;field_simp [sp.ne'] <;>ring
  have ac:A.M/(‖s‖*r)≤1/2:=by
    apply (div_le_iff₀ (mul_pos sp r0)).mpr
    rw [rEq]
    dsimp [cap]
    linarith
  have ρL:Tendsto ρ l (𝓝 0):=by
    unfold ρ
    have a:Tendsto (fun i=>K₀-K i) l (𝓝 (K₀-K₀)):=tendsto_const_nhds.sub KL
    have b:Tendsto (fun i=>c₀-Kc i) l (𝓝 (c₀-c₀)):=tendsto_const_nhds.sub CL
    simpa only [Function.comp_def,sub_self,abs_zero,add_zero] using ((continuous_abs.tendsto _).comp a).add ((continuous_abs.tendsto _).comp b)
  have bc:∀ᶠ i in l,(B i).M/(‖s‖*r)≤1/2:=by
    filter_upwards [ρL.eventually (Iio_mem_nhds (show (0:ℝ)<2 by norm_num))] with i I
    apply (div_le_iff₀ (mul_pos sp r0)).mpr
    rw [rEq]
    have e:(B i).M≤cap:=by
      change |K i|+|Kc i|+4*3≤|K₀|+|c₀|+4*3+2
      have u:=abs_sub_le (K i) K₀ 0
      have v:=abs_sub_le (Kc i) c₀ 0
      simp only [sub_zero,abs_sub_comm (K i) K₀,abs_sub_comm (Kc i) c₀] at u v
      change |K₀-K i|+|c₀-Kc i|<2 at I
      linarith
    linarith
  have R:∀i,0≤ρ i:=fun i=>by unfold ρ;positivity
  have D:∀i,∀x∈Ioc (0:ℝ) 1,‖A.V x-(B i).V x‖≤ρ i:=
    fun i x X=>axial_load_difference_bound K₀ c₀ (K i) (Kc i) X
  have L: Tendsto (fun i=>4*ρ i*‖H‖/(‖s‖*r)*weight r 0 1) l (𝓝 0):=by
    simpa only [mul_zero,zero_mul,zero_div] using (((ρL.const_mul 4).mul_const ‖H‖).div_const (‖s‖*r)).mul_const (weight r 0 1)
  have U:Tendsto (fun i=>A.M*(4*ρ i*‖H‖/(‖s‖*r)*weight r 0 1)+ρ i*(2*‖H‖*weight r 0 1)) l (𝓝 0):=by
    simpa only [mul_zero,zero_mul,add_zero] using (L.const_mul A.M).add (ρL.mul_const (2*‖H‖*weight r 0 1))
  constructor
  · apply tendsto_iff_norm_sub_tendsto_zero.mpr
    apply squeeze_zero' (Filter.Eventually.of_forall (fun _=>norm_nonneg _)) _ L
    filter_upwards [bc] with i I
    rw [norm_sub_rev]
    exact actual_annular_UV_load_field_difference A (B i) (R i) (D i) S r0 ac I H
  · apply tendsto_iff_norm_sub_tendsto_zero.mpr
    apply squeeze_zero' (Filter.Eventually.of_forall (fun _=>norm_nonneg _)) _ U
    filter_upwards [bc] with i I
    rw [norm_sub_rev]
    exact actual_annular_UV_load_slope_difference A (B i) (R i) (D i) S r0 ac I H

theorem actual_axial_green_momentum_limit {ι:Type*} {l:Filter ι}
    {K Kc:ι→ℝ} {K₀ c₀:ℝ} (KL:Tendsto K l (𝓝 K₀)) (CL:Tendsto Kc l (𝓝 c₀))
    (K0:0≤K₀) (rt:rootEq 3 K₀ c₀) {s:ℂ} (S:s∈closedPuncturedRight):
    Tendsto (fun i=>extAxialAnnularGreen (K i) (Kc i) s) l (𝓝 (extAxialAnnularGreen K₀ c₀ s)):=by
  obtain ⟨F,D⟩:=actual_axial_UV_momentum_limit KL CL S 1
  exact (D.div F (axial_annular_source_ne K0 rt S)).sub_const s

end AdS4CFT3.Planar.Hydro.FiniteKStability.ExtremalAxial
