import AdS4CFT3.HydroElectricRNFiniteKHotTransverseHydroMaxwellActual
/-!
# Actual hot Maxwell threshold has no path-independent joint limit

Take physical K→0⁺ along the static line s=0 and along
the causal Laplace line s=K. The exact finite-K optical
Maxwell readout has distinct limiting values. Thus
there is no continuous extension of that genuine response
at the hydrodynamic corner, despite separate causal and
momentum regularity away from it.
-/
noncomputable section
set_option maxHeartbeats 200000
open Real Complex Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.HotShearHydro
open HomogeneousStatic

def hotMaxwellCurve (a K:ℝ) (ha:0≤a) (hot:a<3) (s:ℂ):ℂ:=
  AA a K (greenCurve a K (rootP a K) ha hot s) (greenCurve a K (rootM a K) ha hot s)

theorem actual_hot_Maxwell_distinct_threshold_paths {a:ℝ} (ha:0<a) (hot:a<3):
    Tendsto (fun K:ℝ=>hotMaxwellCurve a K ha.le hot 0) (𝓝[>](0:ℝ)) (𝓝 0)∧
    Tendsto (fun K:ℝ=>hotMaxwellCurve a K ha.le hot (K:ℂ)) (𝓝[>](0:ℝ))
      (𝓝 (-(gamma a:ℂ)/(1+(shearD a:ℂ))))∧
    -(gamma a:ℂ)/(1+(shearD a:ℂ))≠0:=by
  let l:=𝓝[>](0:ℝ)
  have KL:Tendsto (fun K:ℝ=>K) l (𝓝 0):=nhdsWithin_le_nhds
  have KP:∀ᶠ K in l,0<K:=self_mem_nhdsWithin
  have S0:∀ᶠ K in l,(0:ℂ)∈closedRight:=Eventually.of_forall (fun _=>by simp [closedRight])
  have ratio0:Tendsto (fun K:ℝ=>(0:ℂ)/(K:ℂ)) l (𝓝 0):=by simp
  have L0:Tendsto (fun K:ℝ=>hotMaxwellCurve a K ha.le hot 0) l (𝓝 0):=by
    have T:=actual_hot_transverse_hydro_Maxwell ha.le hot KL tendsto_const_nhds KP S0 ratio0 (by simp [closedRight])
    simpa only [hotMaxwellCurve,mul_zero,zero_div] using T
  have SL:Tendsto (fun K:ℝ=>(K:ℂ)) l (𝓝 0):=by
    simpa only [Function.comp_def,ofReal_zero] using (Complex.continuous_ofReal.tendsto 0).comp KL
  have S:∀ᶠ K:ℝ in l,(K:ℂ)∈closedRight:=KP.mono (fun K K0=>by simp [closedRight,K0.le])
  have ratio:Tendsto (fun K:ℝ=>(K:ℂ)/(K:ℂ)) l (𝓝 1):=by
    apply tendsto_const_nhds.congr'
    filter_upwards [KP] with K K0
    exact (div_self (ofReal_ne_zero.mpr K0.ne')).symm
  have L1:Tendsto (fun K:ℝ=>hotMaxwellCurve a K ha.le hot (K:ℂ)) l
      (𝓝 (-(gamma a:ℂ)/(1+(shearD a:ℂ)))):=by
    simpa only [hotMaxwellCurve,mul_one] using actual_hot_transverse_hydro_Maxwell ha.le hot KL SL KP S ratio (by simp [closedRight])
  have g0:(gamma a:ℂ)≠0:=ofReal_ne_zero.mpr (by unfold gamma;positivity)
  have d0:1+(shearD a:ℂ)≠0:=shear_scale_denom_nonzero ha.le (by simp [closedRight])
  exact ⟨L0,L1,div_ne_zero (neg_ne_zero.mpr g0) d0⟩

theorem no_continuous_hot_Maxwell_extension {a:ℝ} (ha:0<a) (hot:a<3) {F:ℝ × ℂ → ℂ}
    (agree:∀ K:ℝ,0<K→∀s:ℂ,s∈closedRight→F (K,s)=hotMaxwellCurve a K ha.le hot s):
    ¬ContinuousAt F (0,0):=by
  intro C
  obtain ⟨A,B,N⟩:=actual_hot_Maxwell_distinct_threshold_paths ha hot
  let l:=𝓝[>](0:ℝ)
  have KL:Tendsto (fun K:ℝ=>K) l (𝓝 0):=nhdsWithin_le_nhds
  have F0:Tendsto (fun K:ℝ=>F (K,0)) l (𝓝 (F (0,0))):=
    C.tendsto.comp (KL.prodMk_nhds tendsto_const_nhds)
  have SL:Tendsto (fun K:ℝ=>(K:ℂ)) l (𝓝 0):=by
    simpa only [Function.comp_def,ofReal_zero] using (Complex.continuous_ofReal.tendsto 0).comp KL
  have F1:Tendsto (fun K:ℝ=>F (K,(K:ℂ))) l (𝓝 (F (0,0))):=
    C.tendsto.comp (KL.prodMk_nhds SL)
  have KP:∀ᶠ K in l,0<K:=self_mem_nhdsWithin
  have A':Tendsto (fun K:ℝ=>F (K,0)) l (𝓝 0):=A.congr' (KP.mono (fun K I=>(agree K I 0 (by simp [closedRight])).symm))
  have B':Tendsto (fun K:ℝ=>F (K,(K:ℂ))) l (𝓝 (-(gamma a:ℂ)/(1+(shearD a:ℂ)))):=
    B.congr' (KP.mono (fun K I=>(agree K I (K:ℂ) (by simp [closedRight,I.le])).symm))
  have H0:F (0,0)=0:=tendsto_nhds_unique F0 A'
  have H1:F (0,0)= -(gamma a:ℂ)/(1+(shearD a:ℂ)):=tendsto_nhds_unique F1 B'
  exact N (H1.symm.trans H0)

end AdS4CFT3.Planar.Hydro.FiniteKStability.HotShearHydro
