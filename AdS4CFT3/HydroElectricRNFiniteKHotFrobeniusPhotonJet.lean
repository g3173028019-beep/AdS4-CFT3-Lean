import AdS4CFT3.HydroElectricRNFiniteKHotFrobeniusPhotonMoments
noncomputable section
set_option maxHeartbeats 180000
open Real Complex Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.HotFrobenius
open HotShearHydro HotPhotonHydro HomogeneousStatic HomogeneousOptical HotDarboux

def photonContinuedG (a K:ℝ) (ha:0≤a) (hot:a<3) (s:ℂ):ℂ:=
  photonJointG a ha hot (photonContinuedP a K s)

theorem actual_continued_photon_scaled_jet {ι:Type*} {l:Filter ι} {a:ℝ} (ha:0<a) (hot:a<3)
    {K:ι→ℝ} {s:ι→ℂ} {ell:ℂ}
    (KL:Tendsto K l (𝓝 0)) (SL:Tendsto s l (𝓝 0))
    (KP:∀ᶠ i in l,0<K i) (ratio:Tendsto (fun i=>s i/(K i:ℂ)) l (𝓝 ell)):
    Tendsto (fun i=>(photonContinuedG a (K i) ha.le hot (s i)+(gamma a:ℂ))/(K i:ℂ)) l
      (𝓝 (-(opticalIncoherentResidue a)*ell-opticalMomentumCoefficient a)):=by
  let p:=fun i=>photonContinuedP a (K i) (s i)
  let Y:=fun i=>photonJointY a ha.le hot (p i)
  let C:=fun i=>(rootM a (K i):ℂ)
  have P:Tendsto p l (𝓝 photonBase):=photon_physical_tendsto ha.le KL SL
  have Reg:∀ᶠ i in l,p i∈photonJointDomain a ha.le hot:=P.eventually (photon_joint_domain_mem_nhds ha.le hot)
  have B:= (photon_joint_bracket_limit ha.le hot).comp P
  have M0:=(photon_joint_weighted_optical_limit ha.le hot 0).comp P
  have M1:=(photon_joint_weighted_optical_limit ha.le hot 1).comp P
  have Rp:Tendsto (fun i=>(rootP a (K i):ℂ)) l (𝓝 (c0 a:ℂ)):=by
    simpa only [Function.comp_def,rootP_zero ha.le] using
      (Complex.continuous_ofReal.tendsto (rootP a 0)).comp (((rootP_cont a).tendsto 0).comp KL)
  have cn:(c0 a:ℂ)≠0:=ofReal_ne_zero.mpr (by unfold c0;linarith)
  have cr:Tendsto (fun i=>C i/(K i:ℂ)) l (𝓝 (-(gamma a:ℂ))):=by
    have T:Tendsto (fun i=> -4*(a:ℂ)/(rootP a (K i):ℂ)) l (𝓝 (-4*(a:ℂ)/(c0 a:ℂ))):=
      (tendsto_const_nhds (x:= -4*(a:ℂ))).div Rp cn
    have E: -4*(a:ℂ)/(c0 a:ℂ)= -(gamma a:ℂ):=by rw [gamma_eq_root];ring
    rw [E] at T
    apply T.congr'
    filter_upwards [KP] with i I
    change -4*(a:ℂ)/(rootP a (K i):ℂ)=(rootM a (K i):ℂ)/(K i:ℂ)
    exact_mod_cast (minus_shift_ratio ha I).symm
  apply photon_scaled_jet_of_moments KP ratio B M0 M1 cr
  filter_upwards [Reg] with i R
  obtain ⟨A,U,G⟩:=actual_photon_joint_regular ha.le hot R
  have E:=actual_photon_momentum_Wronskian ha.le A U
  rw [G] at E
  exact E

end AdS4CFT3.Planar.Hydro.FiniteKStability.HotFrobenius
