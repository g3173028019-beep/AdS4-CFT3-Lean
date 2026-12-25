import AdS4CFT3.HydroElectricRNFiniteKHotShearHydroScale
import AdS4CFT3.HydroElectricRNFiniteKHotPhotonHydroJoint
import AdS4CFT3.HydroElectricRNFiniteKResponseMatrix
import AdS4CFT3.HydroElectricRNFiniteKHotTransverseHydroLimitEntries
import AdS4CFT3.HydroElectricRNFiniteKHotTransverseHydroMixedLimit
import AdS4CFT3.HydroElectricRNFiniteKHotTransverseHydroMaxwellLimit
/-!
# True charged transverse 2×2 response in joint hydrodynamic scaling

The two actual UV masters mix with the exact RN eigenbasis.
The singular positive branch and regular negative branch
combine in the physical Maxwell readout. In particular the
static optical term −γ cancels the diffusive contribution
when s/K→0, whereas the finite ratio ell interpolates as
−γ ell/(ell+D). This derives the shear-controlled charge pole
instead of independently fitting a Drude form.
-/
noncomputable section
set_option maxHeartbeats 300000
open Real Complex Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.HotShearHydro
open HomogeneousStatic

lemma delta_limit {ι:Type*} {l:Filter ι} {a:ℝ} (ha:0≤a)
    {K:ι→ℝ} (KL:Tendsto K l (𝓝 0)):
    Tendsto (fun i=>(delta a (K i):ℂ)) l (𝓝 (c0 a:ℂ)):=by
  have P:=((rootP_cont a).tendsto 0).comp KL
  have M:=((rootM_cont a).tendsto 0).comp KL
  have T:=P.sub M
  rw [rootP_zero ha,rootM_zero ha,sub_zero] at T
  simpa only [Function.comp_def,delta] using (Complex.continuous_ofReal.tendsto _).comp T

theorem actual_hot_transverse_hydrodynamic_matrix {ι:Type*} {l:Filter ι} {a μ:ℝ}
    (ha:0≤a) (hot:a<3) (ma:μ^2=a)
    {K:ι→ℝ} {s:ι→ℂ} {ell:ℂ}
    (KL:Tendsto K l (𝓝 0)) (SL:Tendsto s l (𝓝 0))
    (KP:∀ᶠ i in l,0<K i) (S:∀ᶠ i in l,s i∈closedRight)
    (ratio:Tendsto (fun i=>s i/(K i:ℂ)) l (𝓝 ell)) (Lc:ell∈closedRight):
    let P:=fun i=>greenCurve a (K i) (rootP a (K i)) ha hot (s i)
    let M:=fun i=>greenCurve a (K i) (rootM a (K i)) ha hot (s i)
    Tendsto (fun i=>(K i:ℂ)*YY a (K i) (P i) (M i)) l
      (𝓝 (1/(ell+(shearD a:ℂ))))∧
    Tendsto (fun i=>(Real.sqrt (K i):ℂ)*YA a (K i) (2*μ*Real.sqrt (K i)) (P i) (M i)) l
      (𝓝 (2*(μ:ℂ)/(c0 a:ℂ)*(1/(ell+(shearD a:ℂ)))))∧
    Tendsto (fun i=>AA a (K i) (P i) (M i)) l
      (𝓝 (-(gamma a:ℂ)*ell/(ell+(shearD a:ℂ)))):=by
  let P:=fun i=>greenCurve a (K i) (rootP a (K i)) ha hot (s i)
  let M:=fun i=>greenCurve a (K i) (rootM a (K i)) ha hot (s i)
  let D:=ell+(shearD a:ℂ)
  have Rp:Tendsto (fun i=>(rootP a (K i):ℂ)) l (𝓝 (c0 a:ℂ)):=by
    simpa only [Function.comp_def,rootP_zero ha] using
      (Complex.continuous_ofReal.tendsto (rootP a 0)).comp (((rootP_cont a).tendsto 0).comp KL)
  have Rm:Tendsto (fun i=>(rootM a (K i):ℂ)) l (𝓝 0):=by
    simpa only [Function.comp_def,rootM_zero ha,ofReal_zero] using
      (Complex.continuous_ofReal.tendsto (rootM a 0)).comp (((rootM_cont a).tendsto 0).comp KL)
  have c0nz:(c0 a:ℂ)≠0:=ofReal_ne_zero.mpr (by unfold c0;linarith)
  have Δ:=delta_limit ha KL
  have P0:Tendsto (fun i=>(K i:ℂ)*P i) l (𝓝 (1/D)):=
    actual_hot_shear_scaled_green ha hot KL SL KP S ratio Lc
  have M0:Tendsto M l (𝓝 (-(gamma a:ℂ))):=actual_hot_photon_joint_green ha hot KL SL S
  have Kc:Tendsto (fun i=>(K i:ℂ)) l (𝓝 0):=by
    simpa only [ofReal_zero,Function.comp_def] using (Complex.continuous_ofReal.tendsto 0).comp KL
  have KM:Tendsto (fun i=>(K i:ℂ)*M i) l (𝓝 0):=by
    simpa only [zero_mul] using Kc.mul M0
  exact ⟨hydro_YY_limit c0nz Rp Rm Δ P0 KM,hydro_YA_limit c0nz KP Δ P0 KM,
    hydro_AA_limit ha (shear_scale_denom_nonzero ha Lc) KP Rp Δ P0 M0⟩

end AdS4CFT3.Planar.Hydro.FiniteKStability.HotShearHydro
