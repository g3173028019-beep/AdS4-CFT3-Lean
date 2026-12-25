import AdS4CFT3.HydroElectricRNFiniteKHotPolarSoundScaling
import AdS4CFT3.HydroElectricRNFiniteKHotLongitudinalSoundReadoutLimits
/-!
# Actual hot CFT energy-density and charge-density acoustic susceptibility

All four rows are now the verified genuine causal polar curve
in the fixed invariant source dictionary. No hydrodynamic
constitutive equation or independently postulated sound pole
is inserted. The density metric local contact is kept
explicit before taking its finite scaled susceptibility.
-/
noncomputable section
set_option maxHeartbeats 220000
open Real Complex Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.HotShearHydro
open Polar HomogeneousStatic

theorem actual_hot_longitudinal_sound_density_matrix {ι:Type*} {l:Filter ι} {a ν:ℝ}
    (ha:0<a) (hot:a<3) (ν0:ν≠0)
    {K:ι→ℝ} {s:ι→ℂ} {z:ℂ} (Kpos:∀i,0<K i) (z0:z≠0) (sound0:z+1/2≠0)
    (KL:Tendsto K l (𝓝 0)) (SL:Tendsto s l (𝓝 0))
    (S:∀ᶠ i in l,s i∈closedRight) (SN:∀ᶠ i in l,s i≠0)
    (ratio:Tendsto (fun i=>(K i:ℂ)/s i) l (𝓝 0))
    (square:Tendsto (fun i=>s i^2/(K i:ℂ)) l (𝓝 z)):
    let R:=fun i=>densityCurve ha.le hot (Kpos i) ν (s i)
    Tendsto (fun i=>(K i:ℂ)*(R i).energyMetric) l (𝓝 (-(c0 a:ℂ)/(6*(z+1/2))))∧
    Tendsto (fun i=>(K i:ℂ)*(R i).energyElectric) l (𝓝 (-4*(ν:ℂ)/(3*(z+1/2))))∧
    Tendsto (fun i=>(K i:ℂ)*((R i).densityMetric-(a:ℂ)/(2*(ν:ℂ)*(K i:ℂ)))) l
      (𝓝 (-(a:ℂ)/(2*(ν:ℂ)*(z+1/2))))∧
    Tendsto (fun i=>(K i:ℂ)*(R i).densityElectric) l (𝓝 (-(gamma a:ℂ)/(z+1/2))):=by
  let P:=fun i=>trueHotPolarPlusTrace a (K i) ha.le hot (Kpos i) (s i)
  let M:=fun i=>trueHotPolarMinusTrace a (K i) ha.le hot (Kpos i) (s i)
  have Rp:Tendsto (fun i=>(rootP a (K i):ℂ)) l (𝓝 (c0 a:ℂ)):=by
    simpa only [Function.comp_def,rootP_zero ha.le] using
      (Complex.continuous_ofReal.tendsto (rootP a 0)).comp (((rootP_cont a).tendsto 0).comp KL)
  have Rm:Tendsto (fun i=>(rootM a (K i):ℂ)) l (𝓝 0):=by
    simpa only [Function.comp_def,rootM_zero ha.le,ofReal_zero] using
      (Complex.continuous_ofReal.tendsto (rootM a 0)).comp (((rootM_cont a).tendsto 0).comp KL)
  have Δ:Tendsto (fun i=>(delta a (K i):ℂ)) l (𝓝 (c0 a:ℂ)):=by
    simpa only [delta,ofReal_sub,sub_zero] using Rp.sub Rm
  have X:Tendsto (fun i=>(K i:ℂ)^2*P i) l (𝓝 (-(c0 a:ℂ)/(z+1/2))):=
    (actual_hot_polar_sound_scaling ha hot Kpos z0 sound0 KL SL S SN ratio square).1
  have Y:Tendsto (fun i=>(K i:ℂ)*M i) l (𝓝 0):=
    (actual_hot_polar_sound_scaling ha hot Kpos z0 sound0 KL SL S SN ratio square).2
  exact sound_readout_limits ha ν0 sound0 (Eventually.of_forall Kpos) KL Rp Rm Δ X Y

end AdS4CFT3.Planar.Hydro.FiniteKStability.HotShearHydro
