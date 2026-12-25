import AdS4CFT3.HydroElectricRNFiniteKHotFrobeniusSoundPartner
import AdS4CFT3.HydroElectricRNFiniteKHotFrobeniusSoundDeterminantCore
/-!
# Genuine polar Robin determinant has the affine acoustic limit
All coefficients here are evaluated on the same actual
continued partner. The quartic scaled Robin determinant
converges to d+Γ and the scaled physical boundary value
to c₀ ell, including arbitrary noncausal complex d.
-/
noncomputable section
set_option maxHeartbeats 180000
open Real Complex Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.HotFrobenius
open HotShearHydro HotDarboux Polar

def scaledSoundSource (a:ℝ) (ha:0≤a) (hot:a<3) (ell:ℂ) (ε:ℝ) (d:ℂ):ℂ:=
  soundRobinSource a (ε^2) ha hot (soundContinuedFrequency ε ell d)/(ε:ℂ)^4

def scaledSoundValue (a:ℝ) (ha:0≤a) (hot:a<3) (ell:ℂ) (ε:ℝ) (d:ℂ):ℂ:=
  (ε:ℂ)*soundRobinValue a (ε^2) ha hot (soundContinuedFrequency ε ell d)

lemma sound_scaled_source_exact {a ε:ℝ} (ha:0≤a) (hot:a<3) (EP:0<ε)
    {ell d:ℂ} (L:ell^2= -1/2):
    let s:=soundContinuedFrequency ε ell d
    let p:ℂ:=rootP a (ε^2)
    let U:=shearContinuedU a (ε^2) ha hot s
    let C:=shearContinuedC a (ε^2) ha hot s
    scaledSoundSource a ha hot ell ε d=C/(2*p)-(2*ell*d+d^2*(ε:ℂ))*(U/(ε:ℂ)):=by
  dsimp only
  let s:=soundContinuedFrequency ε ell d
  let p:ℂ:=rootP a (ε^2)
  let U:=shearContinuedU a (ε^2) ha hot s
  let C:=shearContinuedC a (ε^2) ha hot s
  have en:(ε:ℂ)≠0:=ofReal_ne_zero.mpr EP.ne'
  have pn:p≠0:=ofReal_ne_zero.mpr (lt_of_lt_of_le (by unfold c0;linarith)
    (roots_order ha (sq_nonneg ε)).2.1).ne'
  have B:(b (ε^2) (rootP a (ε^2)):ℂ)=(ε:ℂ)^4/(2*p):=by
    unfold b p
    push_cast
    ring
  have H:=acoustic_robin_determinant_exact (ell:=ell) (d:=d) (U:=U) (C:=C) en pn L
  change soundRobinSource a (ε^2) ha hot s/(ε:ℂ)^4=_
  unfold soundRobinSource
  rw [B]
  push_cast
  exact H

lemma sound_scaled_value_exact {a ε:ℝ} (ha:0≤a) (hot:a<3) (EP:0<ε) (ell d:ℂ):
    let s:=soundContinuedFrequency ε ell d
    let p:ℂ:=rootP a (ε^2)
    let U:=shearContinuedU a (ε^2) ha hot s
    let C:=shearContinuedC a (ε^2) ha hot s
    scaledSoundValue a ha hot ell ε d=((ε:ℂ)^6/(2*p)+p)*(U/(ε:ℂ))-(ε:ℂ)*C:=by
  dsimp only
  let s:=soundContinuedFrequency ε ell d
  let p:ℂ:=rootP a (ε^2)
  let U:=shearContinuedU a (ε^2) ha hot s
  let C:=shearContinuedC a (ε^2) ha hot s
  have en:(ε:ℂ)≠0:=ofReal_ne_zero.mpr EP.ne'
  have pn:p≠0:=ofReal_ne_zero.mpr (lt_of_lt_of_le (by unfold c0;linarith)
    (roots_order ha (sq_nonneg ε)).2.1).ne'
  have B:(b (ε^2) (rootP a (ε^2)):ℂ)=(ε:ℂ)^4/(2*p):=by
    unfold b p
    push_cast
    ring
  have H:=acoustic_robin_value_exact (U:=U) (C:=C) en pn
  change (ε:ℂ)*soundRobinValue a (ε^2) ha hot s=_
  unfold soundRobinValue
  rw [B]
  push_cast
  exact H

theorem actual_continued_sound_determinant_limit {ι:Type*} {l:Filter ι} {a:ℝ}
    (ha:0≤a) (hot:a<3) {ε:ι→ℝ} (EP:∀ᶠ i in l,0<ε i) (EL:Tendsto ε l (𝓝 0))
    {ell d0:ℂ} (L:ell^2= -1/2) {d:ι→ℂ} (DL:Tendsto d l (𝓝 d0)):
    Tendsto (fun i=>scaledSoundSource a ha hot ell (ε i) (d i)) l
      (𝓝 (d0+(soundAttenuation a:ℂ)))∧
    Tendsto (fun i=>scaledSoundValue a ha hot ell (ε i) (d i)) l
      (𝓝 ((c0 a:ℂ)*ell)):=by
  let K:=fun i=>ε i^2
  let s:=fun i=>soundContinuedFrequency (ε i) ell (d i)
  let p:=fun i=>(rootP a (K i):ℂ)
  let U:=fun i=>shearContinuedU a (K i) ha hot (s i)
  let C:=fun i=>shearContinuedC a (K i) ha hot (s i)
  have EC:Tendsto (fun i=>(ε i:ℂ)) l (𝓝 0):=by
    simpa only [Function.comp_def,ofReal_zero] using (Complex.continuous_ofReal.tendsto 0).comp EL
  have KL:Tendsto K l (𝓝 0):=by simpa only [K,zero_pow (by norm_num:2≠0)] using EL.pow 2
  have PL:Tendsto p l (𝓝 (c0 a:ℂ)):=by
    simpa only [p,Function.comp_def,rootP_zero ha] using
      (Complex.continuous_ofReal.tendsto (rootP a 0)).comp (((rootP_cont a).tendsto 0).comp KL)
  obtain ⟨UL,CL⟩:=actual_continued_sound_axial_limits ha hot EP EL (acoustic_ell_ne L) DL
  obtain ⟨D0,N0⟩:=acoustic_robin_determinant_limit ha L EC PL (U:=U) (C:=C) UL CL DL
  constructor
  · apply D0.congr'
    filter_upwards [EP] with i E
    exact (sound_scaled_source_exact ha hot E L (d:=d i)).symm
  · apply N0.congr'
    filter_upwards [EP] with i E
    exact (sound_scaled_value_exact ha hot E ell (d i)).symm

end AdS4CFT3.Planar.Hydro.FiniteKStability.HotFrobenius
