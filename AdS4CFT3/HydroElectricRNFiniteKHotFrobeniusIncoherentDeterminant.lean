import AdS4CFT3.HydroElectricRNFiniteKHotFrobeniusIncoherentPartner
/-!
# True continued incoherent polar scaled determinant/value
The physical unit-source photon Wronskian yields the same
momentum-corrected jet without a causal frequency restriction.
The exact algebraic finite-K factors are therefore valid
on all complex ratio paths: D/K² tends to (B−ell)(ell+D_inc)
and V/K tends to η(ell−B). On a disk about the negative
diffusion root the special factor B−ell never vanishes.
-/
noncomputable section
set_option maxHeartbeats 200000
open Real Complex Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.HotFrobenius
open HotDarboux HotShearHydro HotPhotonHydro HomogeneousStatic Polar

def incoherentScaledSource (a:ℝ) (ha:0≤a) (hot:a<3) (K:ℝ) (ell:ℂ):ℂ:=
  incoherentRobinSource a K ha hot (ell*(K:ℂ))/(K:ℂ)^2
def incoherentScaledValue (a:ℝ) (ha:0≤a) (hot:a<3) (K:ℝ) (ell:ℂ):ℂ:=
  incoherentRobinValue a K ha hot (ell*(K:ℂ))/(K:ℂ)

theorem actual_continued_incoherent_det_limit {ι:Type*} {l:Filter ι} {a:ℝ}
    (ha:0<a) (hot:a<3) {K:ι→ℝ} (KP:∀ᶠ i in l,0<K i) (KL:Tendsto K l (𝓝 0))
    {ell0:ℂ} {ell:ι→ℂ} (EL:Tendsto ell l (𝓝 ell0)):
    Tendsto (fun i=>incoherentScaledSource a ha.le hot (K i) (ell i)) l
      (𝓝 (((specialScale a:ℂ)-ell0)*(ell0+(incoherentD a:ℂ))))∧
    Tendsto (fun i=>incoherentScaledValue a ha.le hot (K i) (ell i)) l
      (𝓝 (opticalIncoherentResidue a*(ell0-(specialScale a:ℂ)))):=by
  let s:=fun i=>ell i*(K i:ℂ)
  let p:=fun i=>(rootP a (K i):ℂ)
  let q:=fun i=>(p i-(c0 a:ℂ))/(K i:ℂ)
  let g:=fun i=>photonContinuedG a (K i) ha.le hot (s i)
  let j:=fun i=>(g i+(gamma a:ℂ))/(K i:ℂ)
  have KC:Tendsto (fun i=>(K i:ℂ)) l (𝓝 0):=by
    simpa only [Function.comp_def,ofReal_zero] using (Complex.continuous_ofReal.tendsto 0).comp KL
  have SL:Tendsto s l (𝓝 0):=by simpa only [s,mul_zero] using EL.mul KC
  have R:Tendsto (fun i=>s i/(K i:ℂ)) l (𝓝 ell0):=by
    apply EL.congr'
    filter_upwards [KP] with i E
    exact (mul_div_cancel_right₀ _ (ofReal_ne_zero.mpr E.ne')).symm
  have P:Tendsto p l (𝓝 (c0 a:ℂ)):=by
    simpa only [p,Function.comp_def,rootP_zero ha.le] using
      (Complex.continuous_ofReal.tendsto (rootP a 0)).comp (((rootP_cont a).tendsto 0).comp KL)
  have cn:(c0 a:ℂ)≠0:=ofReal_ne_zero.mpr (by unfold c0;linarith)
  have Q:Tendsto q l (𝓝 (gamma a:ℂ)):=by
    have T:Tendsto (fun i=>4*(a:ℂ)/p i) l (𝓝 (4*(a:ℂ)/(c0 a:ℂ))):=
      (tendsto_const_nhds (x:=4*(a:ℂ))).div P cn
    rw [←gamma_eq_root] at T
    apply T.congr'
    filter_upwards [KP] with i E
    have k0:(K i:ℂ)≠0:=ofReal_ne_zero.mpr E.ne'
    have H:p i-(c0 a:ℂ)=4*(a:ℂ)*(K i:ℂ)/p i:=by
      dsimp [p]
      exact_mod_cast rootP_displacement_exact ha.le E.le
    have p0:p i≠0:=ofReal_ne_zero.mpr
      (lt_of_lt_of_le (by unfold c0;linarith) (roots_order ha.le E.le).2.1).ne'
    unfold q;rw [H];field_simp [k0,p0]
  have J:Tendsto j l (𝓝 (-(opticalIncoherentResidue a)*ell0-opticalMomentumCoefficient a)):=
    actual_continued_photon_scaled_jet ha hot KL SL KP R
  have B:Tendsto (fun i=> -p i/(8*(a:ℂ))) l (𝓝 (-(c0 a:ℂ)/(8*(a:ℂ)))):=P.neg.div_const _
  have C:Tendsto (fun i=>(gamma a:ℂ)*q i/p i) l (𝓝 ((gamma a:ℂ)*(gamma a:ℂ)/(c0 a:ℂ))):=
    (Q.const_mul _).div P cn
  have N:Tendsto (fun i=>incoherentScaledNum a (p i) (q i) (j i)) l
      (𝓝 (incoherentScaledNum a (c0 a:ℂ) (gamma a:ℂ)
        (-(opticalIncoherentResidue a)*ell0-opticalMomentumCoefficient a))):=(B.add C).sub J
  have D:Tendsto (fun i=>incoherentScaledDen a (p i) (q i) (j i) (s i/(K i:ℂ))) l
      (𝓝 (incoherentScaledDen a (c0 a:ℂ) (gamma a:ℂ)
        (-(opticalIncoherentResidue a)*ell0-opticalMomentumCoefficient a) ell0)):=
    ((B.mul J).add (Q.div_const (2*(c0 a:ℂ)))).sub (R.pow 2)
  rw [incoherent_scaled_num_at_limit ha ell0] at N
  rw [incoherent_scaled_den_at_limit ha ell0] at D
  constructor
  · apply D.congr'
    filter_upwards [KP] with i E
    have H: (K i:ℂ)^2*incoherentScaledDen a (p i) (q i) (j i) (s i/(K i:ℂ))=
      incoherentRobinSource a (K i) ha.le hot (s i):=
        (exact_negative_scaled_partner_factors ha E (s i) (g i)).2
    exact (eq_div_iff (pow_ne_zero _ (ofReal_ne_zero.mpr E.ne'))).mpr (by rw [mul_comm];exact H)
  · apply N.congr'
    filter_upwards [KP] with i E
    have H:(K i:ℂ)*incoherentScaledNum a (p i) (q i) (j i)=
      incoherentRobinValue a (K i) ha.le hot (s i):=
        (exact_negative_scaled_partner_factors ha E (s i) (g i)).1
    exact (eq_div_iff (ofReal_ne_zero.mpr E.ne')).mpr (by rw [mul_comm];exact H)

end AdS4CFT3.Planar.Hydro.FiniteKStability.HotFrobenius
