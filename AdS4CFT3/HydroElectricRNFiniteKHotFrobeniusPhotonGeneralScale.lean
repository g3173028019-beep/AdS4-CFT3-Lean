import AdS4CFT3.HydroElectricRNFiniteKHotFrobeniusPhotonMoments
/-!
# Actual photon optical jet along arbitrary joint momentum-frequency scales
For a positive scale h→0 with K/h→κ and s/h→ℓ, the
same real exact Wronskian and jointly convergent physical
weighted moments determine (G+γ)/h. In particular the
frequency-dominant acoustic scaling has κ=0, not the
different diffusive K-scale limit. This gives a genuine
criterion for separating the two polar source zero branches.
-/
noncomputable section
set_option maxHeartbeats 175000
open Real Complex Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.HotFrobenius
open HotShearHydro HotPhotonHydro HomogeneousStatic HomogeneousOptical HotDarboux

theorem actual_photon_arbitrary_scale_jet {ι:Type*} {l:Filter ι} {a:ℝ} (ha:0<a) (hot:a<3)
    {K h:ι→ℝ} {s:ι→ℂ} {ell kappa:ℂ}
    (KL:Tendsto K l (𝓝 0)) (SL:Tendsto s l (𝓝 0))
    (KP:∀ᶠ i in l,0<K i) (hP:∀ᶠ i in l,0<h i)
    (SR:Tendsto (fun i=>s i/(h i:ℂ)) l (𝓝 ell))
    (KR:Tendsto (fun i=>(K i:ℂ)/(h i:ℂ)) l (𝓝 kappa)):
    Tendsto (fun i=>(photonJointG a ha.le hot (photonContinuedP a (K i) (s i))+(gamma a:ℂ))/(h i:ℂ))
      l (𝓝 (-(opticalIncoherentResidue a)*ell-kappa*opticalMomentumCoefficient a)):=by
  let p:=fun i=>photonContinuedP a (K i) (s i)
  let Y:=fun i=>photonJointY a ha.le hot (p i)
  let g:=fun i=>photonJointG a ha.le hot (p i)
  let B:=fun i=>photonFrequencyBracket a (Y i)
  let M:=fun n i=>weightedOpticalMoment a n (Y i)
  let c:=fun i=>(rootM a (K i):ℂ)
  have P:Tendsto p l (𝓝 photonBase):=photon_physical_tendsto ha.le KL SL
  have Reg:∀ᶠ i in l,p i∈photonJointDomain a ha.le hot:=P.eventually (photon_joint_domain_mem_nhds ha.le hot)
  have BC:Tendsto B l (𝓝 (-(opticalIncoherentResidue a))):=(photon_joint_bracket_limit ha.le hot).comp P
  have MC:∀n,Tendsto (M n) l (𝓝 (weightedOpticalMoment a n (staticX a))):=
    fun n=>(photon_joint_weighted_optical_limit ha.le hot n).comp P
  have Rp:Tendsto (fun i=>(rootP a (K i):ℂ)) l (𝓝 (c0 a:ℂ)):=by
    simpa only [Function.comp_def,rootP_zero ha.le] using
      (Complex.continuous_ofReal.tendsto (rootP a 0)).comp (((rootP_cont a).tendsto 0).comp KL)
  have cn:(c0 a:ℂ)≠0:=ofReal_ne_zero.mpr (by unfold c0;linarith)
  have cr:Tendsto (fun i=>c i/(h i:ℂ)) l (𝓝 (-(gamma a:ℂ)*kappa)):=by
    have T:Tendsto (fun i=> -4*(a:ℂ)/(rootP a (K i):ℂ)) l (𝓝 (-4*(a:ℂ)/(c0 a:ℂ))):=
      (tendsto_const_nhds (x:= -4*(a:ℂ))).div Rp cn
    have E: -4*(a:ℂ)/(c0 a:ℂ)= -(gamma a:ℂ):=by rw [gamma_eq_root];ring
    rw [E] at T
    apply (T.mul KR).congr'
    filter_upwards [KP,hP] with i I H
    have R: -4*(a:ℂ)/(rootP a (K i):ℂ)=(rootM a (K i):ℂ)/(K i:ℂ):=by
      exact_mod_cast (minus_shift_ratio ha I).symm
    rw [R]
    unfold c
    field_simp [ofReal_ne_zero.mpr I.ne',ofReal_ne_zero.mpr H.ne']
  have T:=((SR.mul BC).sub (KR.mul (MC 0))).add (cr.mul (MC 1))
  have Z:ell*(-(opticalIncoherentResidue a))-kappa*weightedOpticalMoment a 0 (staticX a)+
        (-(gamma a:ℂ)*kappa)*weightedOpticalMoment a 1 (staticX a)=
      -(opticalIncoherentResidue a)*ell-kappa*opticalMomentumCoefficient a:=by
    rw [←optical_momentum_coefficient_from_moments a]
    ring
  rw [Z] at T
  apply T.congr'
  filter_upwards [Reg,hP] with i R I
  obtain ⟨A,U,G⟩:=actual_photon_joint_regular ha.le hot R
  have E:=actual_photon_momentum_Wronskian ha.le A U
  rw [G] at E
  change g i+(gamma a:ℂ)=s i*B i-(K i:ℂ)*M 0 i+c i*M 1 i at E
  change s i/(h i:ℂ)*B i-(K i:ℂ)/(h i:ℂ)*M 0 i+c i/(h i:ℂ)*M 1 i=(g i+(gamma a:ℂ))/(h i:ℂ)
  rw [E]
  field_simp [ofReal_ne_zero.mpr I.ne']

end AdS4CFT3.Planar.Hydro.FiniteKStability.HotFrobenius
