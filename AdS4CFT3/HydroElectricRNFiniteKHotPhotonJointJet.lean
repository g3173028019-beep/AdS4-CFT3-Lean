import AdS4CFT3.HydroElectricRNFiniteKHotPhotonJointMoments
import AdS4CFT3.HydroElectricRNFiniteKHotShearHydroWronskian
import AdS4CFT3.HydroElectricRNFiniteKHotSoundDarbouxLimitsCore
import AdS4CFT3.HydroElectricRNFiniteKHotTransverseHydroMatrixCore
/-!
# Actual hot photon master joint momentum-frequency first jet

The static optical value −γ is subtracted before dividing
by physical K. For arbitrary causal s/K→ell, exact radial
Wronskian and actual joint moments give
(G₋+γ)/K→−(1−γ)² ell − ℓ₀, with
ℓ₀=1−γ/2−γ²/3+γ³/4. In contrast to a fixed-s optical
expansion, this includes the true momentum perturbation
and its actual negative-root displacement.
-/
noncomputable section
set_option maxHeartbeats 220000
open Real Complex Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.HotPhotonHydro
open HotShearHydro HotDarboux HomogeneousStatic

theorem photon_scaled_jet_of_moments {ι:Type*} {l:Filter ι} {a:ℝ}
    {K:ι→ℝ} {s U B M0 M1 c:ι→ℂ} {ell:ℂ}
    (KP:∀ᶠ i in l,0<K i)
    (ratio:Tendsto (fun i=>s i/(K i:ℂ)) l (𝓝 ell))
    (bc:Tendsto B l (𝓝 (-(opticalIncoherentResidue a))))
    (m0:Tendsto M0 l (𝓝 (weightedOpticalMoment a 0 (HomogeneousOptical.staticX a))))
    (m1:Tendsto M1 l (𝓝 (weightedOpticalMoment a 1 (HomogeneousOptical.staticX a))))
    (cr:Tendsto (fun i=>c i/(K i:ℂ)) l (𝓝 (-(gamma a:ℂ))))
    (E:∀ᶠ i in l,U i+(gamma a:ℂ)=s i*B i-(K i:ℂ)*M0 i+c i*M1 i):
    Tendsto (fun i=>(U i+(gamma a:ℂ))/(K i:ℂ)) l
      (𝓝 (-(opticalIncoherentResidue a)*ell-opticalMomentumCoefficient a)):=by
  have H:ell*(-(opticalIncoherentResidue a))-
      weightedOpticalMoment a 0 (HomogeneousOptical.staticX a)+
      (-(gamma a:ℂ))*weightedOpticalMoment a 1 (HomogeneousOptical.staticX a)=
    -(opticalIncoherentResidue a)*ell-opticalMomentumCoefficient a:=by
    rw [←optical_momentum_coefficient_from_moments a]
    ring
  have T:Tendsto (fun i=>s i/(K i:ℂ)*B i-M0 i+(c i/(K i:ℂ))*M1 i) l
    (𝓝 (ell*(-(opticalIncoherentResidue a))-
      weightedOpticalMoment a 0 (HomogeneousOptical.staticX a)+
      (-(gamma a:ℂ))*weightedOpticalMoment a 1 (HomogeneousOptical.staticX a))):=
    ((ratio.mul bc).sub m0).add (cr.mul m1)
  rw [H] at T
  apply T.congr'
  filter_upwards [KP,E] with i I H
  change s i/(K i:ℂ)*B i-M0 i+c i/(K i:ℂ)*M1 i=(U i+(gamma a:ℂ))/(K i:ℂ)
  rw [H]
  field_simp [ofReal_ne_zero.mpr I.ne'] <;>ring

theorem actual_hot_photon_joint_scaled_jet {ι:Type*} {l:Filter ι} [l.IsCountablyGenerated] {a:ℝ} (ha:0<a) (hot:a<3)
    {K:ι→ℝ} {s:ι→ℂ} {ell:ℂ}
    (KL:Tendsto K l (𝓝 0)) (SL:Tendsto s l (𝓝 0))
    (KP:∀ᶠ i in l,0<K i) (S:∀ᶠ i in l,s i∈closedRight)
    (ratio:Tendsto (fun i=>s i/(K i:ℂ)) l (𝓝 ell)):
    Tendsto (fun i=>(greenCurve a (K i) (rootM a (K i)) ha.le hot (s i)+(gamma a:ℂ))/(K i:ℂ)) l
      (𝓝 (-(opticalIncoherentResidue a)*ell-opticalMomentumCoefficient a)):=by
  let U:=fun i=>greenCurve a (K i) (rootM a (K i)) ha.le hot (s i)
  let Y:=fun i=>photonUnit a (K i) ha.le hot (s i)
  let B:=fun i=>photonFrequencyBracket a (Y i)
  let M0:=fun i=>weightedOpticalMoment a 0 (Y i)
  let M1:=fun i=>weightedOpticalMoment a 1 (Y i)
  let c:=fun i=>(rootM a (K i):ℂ)
  have bc:Tendsto B l (𝓝 (-(opticalIncoherentResidue a))):=
    photon_frequency_bracket_joint_limit ha.le hot KL SL S
  have m0:Tendsto M0 l (𝓝 (weightedOpticalMoment a 0 (HomogeneousOptical.staticX a))):=
    weightedOptical_joint_moment_limit ha.le hot KL SL S 0
  have m1:Tendsto M1 l (𝓝 (weightedOpticalMoment a 1 (HomogeneousOptical.staticX a))):=
    weightedOptical_joint_moment_limit ha.le hot KL SL S 1
  have Rp:Tendsto (fun i=>(rootP a (K i):ℂ)) l (𝓝 (c0 a:ℂ)):=by
    simpa only [Function.comp_def,rootP_zero ha.le] using
      (Complex.continuous_ofReal.tendsto (rootP a 0)).comp (((rootP_cont a).tendsto 0).comp KL)
  have cn:(c0 a:ℂ)≠0:=ofReal_ne_zero.mpr (by unfold c0;linarith)
  have cr:Tendsto (fun i=>c i/(K i:ℂ)) l (𝓝 (-(gamma a:ℂ))):=by
    have T:Tendsto (fun i=> -4*(a:ℂ)/(rootP a (K i):ℂ)) l (𝓝 (-4*(a:ℂ)/(c0 a:ℂ))):=
      (tendsto_const_nhds (x:= -4*(a:ℂ))).div Rp cn
    have E: -4*(a:ℂ)/(c0 a:ℂ)= -(gamma a:ℂ):=by rw [gamma_eq_root];ring
    rw [E] at T
    apply T.congr'
    filter_upwards [KP] with i I
    change -4*(a:ℂ)/(rootP a (K i):ℂ)=(rootM a (K i):ℂ)/(K i:ℂ)
    exact_mod_cast (minus_shift_ratio ha I).symm
  have E:∀ᶠ i in l,U i+(gamma a:ℂ)=s i*B i-(K i:ℂ)*M0 i+c i*M1 i:=by
    filter_upwards [KP,S] with i I Si
    exact actual_hot_photon_momentum_identity ha.le hot I Si
  exact photon_scaled_jet_of_moments KP ratio bc m0 m1 cr E

end AdS4CFT3.Planar.Hydro.FiniteKStability.HotPhotonHydro
