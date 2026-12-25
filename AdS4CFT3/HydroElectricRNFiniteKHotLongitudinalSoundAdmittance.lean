import AdS4CFT3.HydroElectricRNFiniteKHotPolarSoundRays
import AdS4CFT3.HydroElectricRNFiniteKHotLongitudinalSoundReadoutLimits
/-!
# Actual longitudinal electric sound-ray admittance

With fixed electric source and zero invariant metric drive,
the physical longitudinal electric current coefficient is
−s times the genuine density-electric readout. Along the
nonzero nonsingular acoustic rays s=ell√K, its scaled
value √K L tends to γ ell/(ell²+1/2). This uses the same
true master fields and physical UV density matrix, not a
separate sound conductivity ansatz.
-/
noncomputable section
set_option maxHeartbeats 200000
open Real Complex Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.HotShearHydro
open Polar HomogeneousStatic

theorem actual_hot_longitudinal_sound_admittance {ι:Type*} {l:Filter ι} {a ν:ℝ}
    (ha:0<a) (hot:a<3) (ν0:ν≠0) {K:ι→ℝ} (Kpos:∀i,0<K i) (KL:Tendsto K l (𝓝 0))
    {ell:ℂ} (Lc:ell∈closedRight) (e0:ell≠0) (acoustic:ell^2+1/2≠0):
    Tendsto (fun i=>(Real.sqrt (K i):ℂ)*
      (-(ell*(Real.sqrt (K i):ℂ))*
        (densityCurve ha.le hot (Kpos i) ν (ell*(Real.sqrt (K i):ℂ))).densityElectric)) l
      (𝓝 ((gamma a:ℂ)*ell/(ell^2+1/2))):=by
  let k:=fun i=>(Real.sqrt (K i):ℂ)
  let s:=fun i=>ell*k i
  let P:=fun i=>trueHotPolarPlusTrace a (K i) ha.le hot (Kpos i) (s i)
  let M:=fun i=>trueHotPolarMinusTrace a (K i) ha.le hot (Kpos i) (s i)
  let R:=fun i=>densityCurve ha.le hot (Kpos i) ν (s i)
  have Rp:Tendsto (fun i=>(rootP a (K i):ℂ)) l (𝓝 (c0 a:ℂ)):=by
    simpa only [Function.comp_def,rootP_zero ha.le] using
      (Complex.continuous_ofReal.tendsto (rootP a 0)).comp (((rootP_cont a).tendsto 0).comp KL)
  have Rm:Tendsto (fun i=>(rootM a (K i):ℂ)) l (𝓝 0):=by
    simpa only [Function.comp_def,rootM_zero ha.le,ofReal_zero] using
      (Complex.continuous_ofReal.tendsto (rootM a 0)).comp (((rootM_cont a).tendsto 0).comp KL)
  have Δ:Tendsto (fun i=>(delta a (K i):ℂ)) l (𝓝 (c0 a:ℂ)):=by
    simpa only [delta,ofReal_sub,sub_zero] using Rp.sub Rm
  have X:Tendsto (fun i=>(K i:ℂ)^2*P i) l (𝓝 (-(c0 a:ℂ)/(ell^2+1/2))):=
    (actual_hot_polar_fixed_sound_ray ha hot Kpos KL Lc e0 acoustic).1
  have Y:Tendsto (fun i=>(K i:ℂ)*M i) l (𝓝 0):=
    (actual_hot_polar_fixed_sound_ray ha hot Kpos KL Lc e0 acoustic).2
  have D:Tendsto (fun i=>(K i:ℂ)*(R i).densityElectric) l
    (𝓝 (-(gamma a:ℂ)/(ell^2+1/2))):=
    (sound_readout_limits ha ν0 acoustic (Eventually.of_forall Kpos) KL Rp Rm Δ X Y).2.2.2
  have T:=D.const_mul (-ell)
  have E: -ell*(-(gamma a:ℂ)/(ell^2+1/2))=(gamma a:ℂ)*ell/(ell^2+1/2):=by ring
  rw [E] at T
  apply T.congr'
  exact Eventually.of_forall (fun i=>by
    have Q:k i^2=(K i:ℂ):=by unfold k;exact_mod_cast Real.sq_sqrt (Kpos i).le
    change -ell*((K i:ℂ)*(R i).densityElectric)=k i*(-s i*(R i).densityElectric)
    rw [←Q]
    unfold s
    ring)

end AdS4CFT3.Planar.Hydro.FiniteKStability.HotShearHydro
