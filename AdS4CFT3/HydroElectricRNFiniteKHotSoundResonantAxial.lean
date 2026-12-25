import AdS4CFT3.HydroElectricRNFiniteKHotSoundAttenuationCore
import AdS4CFT3.HydroElectricRNFiniteKHotPolarSoundScaling
/-!
# True hot RN resonant axial sound path
Take positive physical |k|=ε→0 and s=ell ε+d ε² with
ell=±i/√2, d in the closed causal half-plane. The exact
actual axial response, with no pole approximation, has
εG₊→1/ell. The physical polar resonant path uses this genuine axial limit.
-/
noncomputable section
set_option maxHeartbeats 220000
open Real Complex Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.HotShearHydro
open HotDarboux HomogeneousStatic Polar

def acousticFrequency (ε:ℝ) (ell d:ℂ):ℂ:=(ε:ℂ)*(ell+d*(ε:ℂ))

lemma acoustic_frequency_causal (ε:ℝ) (E:0<ε) {ell d:ℂ}
    (L:ell.re=0) (D:0≤d.re):acousticFrequency ε ell d∈closedRight:=by
  unfold acousticFrequency
  change 0≤((ε:ℂ)*(ell+d*(ε:ℂ))).re
  simp only [mul_re,add_re,ofReal_re,ofReal_im,mul_zero,zero_mul,sub_zero,L,zero_add]
  positivity

theorem actual_hot_sound_resonant_axial {ι:Type*} {l:Filter ι} {a:ℝ}
    (ha:0≤a) (hot:a<3) {ε:ι→ℝ} (P:∀i,0<ε i) (EL:Tendsto ε l (𝓝 0))
    {ell d:ℂ} (L:ell^2= -1/2) (LR:ell.re=0) (D:0≤d.re):
    let K:=fun i=>ε i^2
    let s:=fun i=>acousticFrequency (ε i) ell d
    Tendsto (fun i=>(ε i:ℂ)*greenCurve a (K i) (rootP a (K i)) ha hot (s i)) l (𝓝 (1/ell)):=by
  let K:=fun i=>ε i^2
  let s:=fun i=>acousticFrequency (ε i) ell d
  let Z:=fun i=>ell+d*(ε i:ℂ)
  have en:=acoustic_ell_ne L
  have EC:Tendsto (fun i=>(ε i:ℂ)) l (𝓝 0):=by
    simpa only [Function.comp_def,ofReal_zero] using (Complex.continuous_ofReal.tendsto 0).comp EL
  have ZL:Tendsto Z l (𝓝 ell):=by
    simpa only [mul_zero,add_zero,Z] using (EC.const_mul d).const_add ell
  have KL:Tendsto K l (𝓝 0):=by simpa only [K,zero_pow (by norm_num:2≠0)] using EL.pow 2
  have SL:Tendsto s l (𝓝 0):=by simpa only [s,Z,acousticFrequency,zero_mul] using EC.mul ZL
  have KP:∀i,0<K i:=fun i=>sq_pos_of_pos (P i)
  have S:∀i,s i∈closedRight:=fun i=>acoustic_frequency_causal (ε i) (P i) LR D
  have ZN:∀ᶠ i in l,Z i≠0:=ZL.eventually_ne en
  have SN:∀ᶠ i in l,s i≠0:=by
    filter_upwards [ZN] with i I
    exact mul_ne_zero (ofReal_ne_zero.mpr (P i).ne') I
  have Ratio:Tendsto (fun i=>(K i:ℂ)/s i) l (𝓝 0):=by
    have T:=EC.div ZL en
    simp only [zero_div] at T
    apply T.congr'
    filter_upwards [ZN] with i I
    have e:(ε i:ℂ)≠0:=ofReal_ne_zero.mpr (P i).ne'
    change (ε i:ℂ)/Z i=((ε i^2:ℝ):ℂ)/((ε i:ℂ)*Z i)
    push_cast
    field_simp [e,I]
  have A:=actual_hot_frequency_dominant_green ha hot KL SL (Eventually.of_forall KP)
    (Eventually.of_forall S) SN Ratio
  have T:=A.div ZL en
  apply T.congr'
  filter_upwards [ZN] with i I
  change (ε i:ℂ)*Z i*greenCurve a (K i) (rootP a (K i)) ha hot (s i)/Z i=
    (ε i:ℂ)*greenCurve a (K i) (rootP a (K i)) ha hot (s i)
  field_simp [I]


end AdS4CFT3.Planar.Hydro.FiniteKStability.HotShearHydro
