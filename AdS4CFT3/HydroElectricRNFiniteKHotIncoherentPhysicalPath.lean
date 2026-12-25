import AdS4CFT3.HydroElectricRNFiniteKHotIncoherentSpecialRemoval
import AdS4CFT3.HydroElectricRNFiniteKPolarFullResponse
/-!
# Physical projected path with true Robin trace normalization
A fixed positive μ and collapsing nonzero real spatial momentum
give K=(μq)²→0. On any causal complex frequency path with
s/K→ell the exact unit source Robin value, not merely its
holomorphic curve notation, obeys the incoherent diffusion limit.
This explicit normalization is useful for original Maxwell readouts.
-/
noncomputable section
set_option maxHeartbeats 220000
open Real Complex Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.HotPhotonHydro
open Polar HotShearHydro HomogeneousStatic

def incoherentPhysicalPath (μ q:ℝ) (μ0:0<μ) (hot:μ^2<3) (q0:q≠0):PhysicalFamily:=
  ⟨μ,q,μ0,hot,q0⟩

theorem incoherent_path_K_limit {ι:Type*} {l:Filter ι} {μ:ℝ} (μ0:0<μ) (hot:μ^2<3)
    {q:ι→ℝ} (q0:∀i,q i≠0) (QL:Tendsto q l (𝓝 0)):
    Tendsto (fun i=>(incoherentPhysicalPath μ (q i) μ0 hot (q0 i)).K) l (𝓝 0):=by
  have T:Tendsto (fun i=>(μ*q i)^2) l (𝓝 ((μ*0)^2)):= (QL.const_mul μ).pow 2
  simpa [incoherentPhysicalPath,PhysicalFamily.K] using T

lemma incoherent_path_causal {ell:ℂ} (C:ell∈closedRight) (F:PhysicalFamily):
    ell*(F.K:ℂ)∈closedRight:=by
  change 0≤(ell*(F.K:ℂ)).re
  simp only [mul_re,ofReal_re,ofReal_im,mul_zero,sub_zero]
  exact mul_nonneg C F.Kpos.le

lemma physical_minus_curve_eq (F:PhysicalFamily) {s:ℂ} (S:s∈closedRight):
    trueHotPolarMinusTrace F.a F.K F.apos.le F.hot F.Kpos s=
      polarMinus (s:=s) F.apos.le F.hot F.Kpos S:=by
  unfold trueHotPolarMinusTrace
  rw [(minusFamily F.a F.K F.apos.le F.hot F.Kpos).actual_green S]
  simp only [Polar.response,polarMinus,neg_neg] <;>rfl

theorem incoherent_actual_path_polar_limit {ι:Type*} {l:Filter ι} [l.IsCountablyGenerated]
    {μ:ℝ} (μ0:0<μ) (hot:μ^2<3) {q:ι→ℝ} (q0:∀i,q i≠0) (QL:Tendsto q l (𝓝 0))
    {s:ι→ℂ} (S:∀i,s i∈closedRight) (SL:Tendsto s l (𝓝 0))
    {ell:ℂ} (C:ell∈closedRight)
    (RL:Tendsto (fun i=>s i/(((μ*q i)^2:ℝ):ℂ)) l (𝓝 ell)):
    let F:=fun i=>incoherentPhysicalPath μ (q i) μ0 hot (q0 i)
    Tendsto (fun i=>((F i).K:ℂ)*polarMinus (s:=s i) (F i).apos.le (F i).hot (F i).Kpos (S i)) l
      (𝓝 (limitingIncoherentPolar (μ^2) ell)):=by
  let F:=fun i=>incoherentPhysicalPath μ (q i) μ0 hot (q0 i)
  let K:=fun i=>(F i).K
  have a0:0<μ^2:=sq_pos_of_pos μ0
  have KL:Tendsto K l (𝓝 0):=incoherent_path_K_limit μ0 hot q0 QL
  have T:=actual_hot_incoherent_diffusion_all_ratios a0 hot (fun i=>(F i).Kpos) KL SL
    (Eventually.of_forall S) RL C
  apply T.congr'
  exact Eventually.of_forall (fun i=>congrArg (fun x=>(K i:ℂ)*x) (physical_minus_curve_eq (F i) (S i)))

theorem incoherent_actual_path_fixed_ray {ι:Type*} {l:Filter ι} [l.IsCountablyGenerated]
    {μ:ℝ} (μ0:0<μ) (hot:μ^2<3) {q:ι→ℝ} (q0:∀i,q i≠0) (QL:Tendsto q l (𝓝 0))
    {ell:ℂ} (C:ell∈closedRight):
    let F:=fun i=>incoherentPhysicalPath μ (q i) μ0 hot (q0 i)
    let s:=fun i=>ell*((F i).K:ℂ)
    let S:=fun i=>incoherent_path_causal C (F i)
    Tendsto (fun i=>((F i).K:ℂ)*polarMinus (s:=s i) (F i).apos.le (F i).hot (F i).Kpos (S i)) l
      (𝓝 (limitingIncoherentPolar (μ^2) ell)):=by
  let F:=fun i=>incoherentPhysicalPath μ (q i) μ0 hot (q0 i)
  let K:=fun i=>(F i).K
  let s:=fun i=>ell*(K i:ℂ)
  let S:=fun i=>incoherent_path_causal C (F i)
  have KC:Tendsto (fun i=>(K i:ℂ)) l (𝓝 0):=by
    simpa only [Function.comp_def,ofReal_zero] using
      (Complex.continuous_ofReal.tendsto 0).comp (incoherent_path_K_limit μ0 hot q0 QL)
  have SL:Tendsto s l (𝓝 0):=by simpa only [s,mul_zero] using KC.const_mul ell
  have R:Tendsto (fun i=>s i/(K i:ℂ)) l (𝓝 ell):=
    tendsto_const_nhds.congr' (Eventually.of_forall (fun i=>
      (mul_div_cancel_right₀ _ (ofReal_ne_zero.mpr (F i).Kpos.ne')).symm))
  exact incoherent_actual_path_polar_limit μ0 hot q0 QL S SL C R

theorem incoherent_actual_path_plus_root {ι:Type*} {l:Filter ι} {μ:ℝ} (μ0:0<μ) (hot:μ^2<3)
    {q:ι→ℝ} (q0:∀i,q i≠0) (QL:Tendsto q l (𝓝 0)):
    let F:=fun i=>incoherentPhysicalPath μ (q i) μ0 hot (q0 i)
    Tendsto (fun i=>(rootP (F i).a (F i).K:ℂ)) l (𝓝 (c0 (μ^2):ℂ)):=by
  let F:=fun i=>incoherentPhysicalPath μ (q i) μ0 hot (q0 i)
  let K:=fun i=>(F i).K
  have KL:Tendsto K l (𝓝 0):=incoherent_path_K_limit μ0 hot q0 QL
  have H:Tendsto (fun i=>(rootP (μ^2) (K i):ℂ)) l (𝓝 (rootP (μ^2) 0:ℂ)):=
    (Complex.continuous_ofReal.tendsto (rootP (μ^2) 0)).comp (((rootP_cont (μ^2)).tendsto 0).comp KL)
  rw [rootP_zero (sq_nonneg μ)] at H
  exact H

end AdS4CFT3.Planar.Hydro.FiniteKStability.HotPhotonHydro
