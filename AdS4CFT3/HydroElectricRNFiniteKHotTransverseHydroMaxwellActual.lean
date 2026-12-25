import AdS4CFT3.HydroElectricRNFiniteKHotShearHydroScale
import AdS4CFT3.HydroElectricRNFiniteKHotPhotonHydroJoint
import AdS4CFT3.HydroElectricRNFiniteKHotTransverseHydroMaxwellLimit
/-!
# Actual physical transverse Maxwell readout at the shear hydrodynamic scale

The exact charged eigenbasis in the already verified covariant
transverse bulk response has Maxwell entry AA. Its regular
negative-root part and the small mixing coefficient multiplying
the singular positive-root response yield the true interpolation
−γ ell/(ell+D), without separately assuming hydrodynamic
electric constitutive data. In particular the static-scaling
value ell=0 vanishes, whereas finite ell leaves a charge/momentum
pole contribution.
-/
noncomputable section
set_option maxHeartbeats 220000
open Real Complex Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.HotShearHydro
open HomogeneousStatic

theorem actual_hot_transverse_hydro_Maxwell {ι:Type*} {l:Filter ι} {a:ℝ}
    (ha:0≤a) (hot:a<3) {K:ι→ℝ} {s:ι→ℂ} {ell:ℂ}
    (KL:Tendsto K l (𝓝 0)) (SL:Tendsto s l (𝓝 0))
    (KP:∀ᶠ i in l,0<K i) (S:∀ᶠ i in l,s i∈closedRight)
    (ratio:Tendsto (fun i=>s i/(K i:ℂ)) l (𝓝 ell)) (Lc:ell∈closedRight):
    Tendsto (fun i=>AA a (K i)
      (greenCurve a (K i) (rootP a (K i)) ha hot (s i))
      (greenCurve a (K i) (rootM a (K i)) ha hot (s i))) l
      (𝓝 (-(gamma a:ℂ)*ell/(ell+(shearD a:ℂ)))):=by
  let P:=fun i=>greenCurve a (K i) (rootP a (K i)) ha hot (s i)
  let M:=fun i=>greenCurve a (K i) (rootM a (K i)) ha hot (s i)
  have Rp:Tendsto (fun i=>(rootP a (K i):ℂ)) l (𝓝 (c0 a:ℂ)):=by
    simpa only [Function.comp_def,rootP_zero ha] using
      (Complex.continuous_ofReal.tendsto (rootP a 0)).comp (((rootP_cont a).tendsto 0).comp KL)
  have Rm:Tendsto (fun i=>(rootM a (K i):ℂ)) l (𝓝 0):=by
    simpa only [Function.comp_def,rootM_zero ha,ofReal_zero] using
      (Complex.continuous_ofReal.tendsto (rootM a 0)).comp (((rootM_cont a).tendsto 0).comp KL)
  have Δ:Tendsto (fun i=>(delta a (K i):ℂ)) l (𝓝 (c0 a:ℂ)):=by
    simpa only [delta,ofReal_sub,sub_zero] using Rp.sub Rm
  have P0:Tendsto (fun i=>(K i:ℂ)*P i) l (𝓝 (1/(ell+(shearD a:ℂ)))):=
    actual_hot_shear_scaled_green ha hot KL SL KP S ratio Lc
  have M0:Tendsto M l (𝓝 (-(gamma a:ℂ))):=actual_hot_photon_joint_green ha hot KL SL S
  exact hydro_AA_limit ha (shear_scale_denom_nonzero ha Lc) KP Rp Δ P0 M0

end AdS4CFT3.Planar.Hydro.FiniteKStability.HotShearHydro
