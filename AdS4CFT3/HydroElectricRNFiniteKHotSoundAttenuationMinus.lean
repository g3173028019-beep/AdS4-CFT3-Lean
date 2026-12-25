import AdS4CFT3.HydroElectricRNFiniteKHotSoundAttenuationPath
/-!
# Negative-master suppression at the hot genuine sound resonance
The small negative master has no competing acoustic enhancement.
The exact Darboux equation together with its jointly regular
axial photon and the nonzero sound value s²/K→−1/2 proves
K P₋→0 even at the singular positive-root sound scale.
-/
noncomputable section
set_option maxHeartbeats 220000
open Real Complex Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.HotShearHydro
open HotDarboux HomogeneousStatic Polar

theorem actual_hot_sound_resonant_minus {ι:Type*} {l:Filter ι} {a:ℝ}
    (ha:0<a) (hot:a<3) {ε:ι→ℝ} (P:∀i,0<ε i) (EL:Tendsto ε l (𝓝 0))
    {ell d:ℂ} (L:ell^2= -1/2) (LR:ell.re=0) (D:0≤d.re):
    let K:=fun i=>ε i^2
    let s:=fun i=>acousticFrequency (ε i) ell d
    Tendsto (fun i=>(K i:ℂ)*trueHotPolarMinusTrace a (K i) ha.le hot (sq_pos_of_pos (P i)) (s i))
      l (𝓝 0):=by
  let K:=fun i=>ε i^2
  let s:=fun i=>acousticFrequency (ε i) ell d
  let Z:=fun i=>ell+d*(ε i:ℂ)
  let g:=fun i=>FiniteKStability.greenCurve a (K i) (rootM a (K i)) ha.le hot (s i)
  let r:=fun i=>(minusFamily a (K i) ha.le hot (sq_pos_of_pos (P i))).greenCurve (s i)
  have EC:Tendsto (fun i=>(ε i:ℂ)) l (𝓝 0):=by
    simpa only [Function.comp_def,ofReal_zero] using (Complex.continuous_ofReal.tendsto 0).comp EL
  have ZL:Tendsto Z l (𝓝 ell):=by
    simpa only [mul_zero,add_zero,Z] using (EC.const_mul d).const_add ell
  have KL:Tendsto K l (𝓝 0):=by simpa only [K,zero_pow (by norm_num:2≠0)] using EL.pow 2
  have SL:Tendsto s l (𝓝 0):=by simpa only [s,Z,acousticFrequency,zero_mul] using EC.mul ZL
  have KP:∀i,0<K i:=fun i=>sq_pos_of_pos (P i)
  have S:∀i,s i∈closedRight:=fun i=>acoustic_frequency_causal (ε i) (P i) LR D
  have RP:Tendsto (fun i=>(rootP a (K i):ℂ)) l (𝓝 (c0 a:ℂ)):=by
    have H:Tendsto (fun i=>rootP a (K i)) l (𝓝 (rootP a 0)):=((rootP_cont a).tendsto 0).comp KL
    rw [rootP_zero ha.le] at H
    exact (Complex.continuous_ofReal.tendsto _).comp H
  have GP:Tendsto g l (𝓝 (-(4*(a:ℂ)/(c0 a:ℂ)))):=by
    have H:=actual_hot_photon_joint_green ha.le hot KL SL (Eventually.of_forall S)
    change Tendsto g l (𝓝 (-(gamma a:ℂ))) at H
    rw [gamma_eq_root] at H
    exact H
  have SW:Tendsto (fun i=>s i^2/(K i:ℂ)) l (𝓝 (-1/2)):=by
    have T:=ZL.pow 2
    rw [L] at T
    apply T.congr'
    exact Eventually.of_forall (fun i=>by
      have e:(ε i:ℂ)≠0:=ofReal_ne_zero.mpr (P i).ne'
      change Z i^2=((ε i:ℂ)*Z i)^2/((ε i^2:ℝ):ℂ)
      push_cast
      field_simp [e] <;>ring)
  have E:∀ᶠ i in l,((b (K i) (rootM a (K i)):ℂ)*g i-(K i:ℂ)/2-s i^2)*r i=
      -((b (K i) (rootM a (K i)):ℂ)+(rootM a (K i)/K i:ℝ)-g i):=by
    exact Eventually.of_forall (fun i=>by
      have H:=true_hot_minus_trace_identity ha hot (KP i) (S i)
      change ((b (K i) (rootM a (K i)):ℂ)*g i-(K i:ℂ)/2-s i^2)*(-r i)=
        (b (K i) (rootM a (K i)):ℂ)+(rootM a (K i)/K i:ℝ)-g i at H
      simpa only [mul_neg,neg_neg] using congrArg Neg.neg H)
  have T:=sound_minus_scaled_partner_limit ha (show (-1/2:ℂ)≠0 by norm_num)
    (Eventually.of_forall KP) KL RP GP SW E
  have H:=T.neg
  simp only [neg_zero] at H
  apply H.congr'
  exact Eventually.of_forall (fun i=>(mul_neg _ _).symm)

end AdS4CFT3.Planar.Hydro.FiniteKStability.HotShearHydro
