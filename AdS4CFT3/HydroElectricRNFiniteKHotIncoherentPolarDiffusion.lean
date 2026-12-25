import AdS4CFT3.HydroElectricRNFiniteKHotPhotonJointJet
import AdS4CFT3.HydroElectricRNFiniteKHotIncoherentScaledPartnerIdentity
import AdS4CFT3.HydroElectricRNFiniteKHotPolarSoundScaling
/-!
# Actual hot negative-root longitudinal diffusion scaling

The complete true radial momentum/frequency first jet and
exact finite-K axial-to-polar factorization determine the
negative-root physical Robin trace. For causal s/K→ell it
has a genuine K⁻¹ diffusive response with
D_inc=(3+a)/[3(1+a)], residue (1−γ)².
The algebraically special positive-real ell=B=c₀/(8a)
is explicitly excluded from the ratio argument; it does
not affect any physical Fourier ray. No lower-half-plane
pole continuation is claimed.
-/
noncomputable section
set_option maxHeartbeats 220000
open Real Complex Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.HotPhotonHydro
open HotShearHydro HomogeneousStatic

theorem actual_hot_incoherent_polar_diffusion {ι:Type*} {l:Filter ι}
    [l.IsCountablyGenerated] {a:ℝ} (ha:0<a) (hot:a<3) {K:ι→ℝ} {s:ι→ℂ} {ell:ℂ}
    (Kpos:∀i,0<K i) (KL:Tendsto K l (𝓝 0)) (SL:Tendsto s l (𝓝 0))
    (S:∀ᶠ i in l,s i∈closedRight)
    (ratio:Tendsto (fun i=>s i/(K i:ℂ)) l (𝓝 ell))
    (Lc:ell∈closedRight) (sp:ell≠(specialScale a:ℂ)):
    Tendsto (fun i=>(K i:ℂ)*trueHotPolarMinusTrace a (K i) ha.le hot (Kpos i) (s i)) l
      (𝓝 (-(opticalIncoherentResidue a)/(ell+(incoherentD a:ℂ)))):=by
  let p:=fun i=>(rootP a (K i):ℂ)
  let q:=fun i=>(p i-(c0 a:ℂ))/(K i:ℂ)
  let G:=fun i=>greenCurve a (K i) (rootM a (K i)) ha.le hot (s i)
  let j:=fun i=>(G i+(gamma a:ℂ))/(K i:ℂ)
  let r:=fun i=>s i/(K i:ℂ)
  let U:=fun i=>(K i:ℂ)*trueHotPolarMinusTrace a (K i) ha.le hot (Kpos i) (s i)
  have RP:Tendsto p l (𝓝 (c0 a:ℂ)):=by
    simpa only [p,Function.comp_def,rootP_zero ha.le] using
      (Complex.continuous_ofReal.tendsto (rootP a 0)).comp (((rootP_cont a).tendsto 0).comp KL)
  have cn:(c0 a:ℂ)≠0:=ofReal_ne_zero.mpr (by unfold c0;linarith)
  have Q:Tendsto q l (𝓝 (gamma a:ℂ)):=by
    have T:Tendsto (fun i=>4*(a:ℂ)/p i) l (𝓝 (4*(a:ℂ)/(c0 a:ℂ))):=
      (tendsto_const_nhds (x:=4*(a:ℂ))).div RP cn
    rw [←gamma_eq_root] at T
    apply T.congr'
    exact Eventually.of_forall (fun i=>by
      have k0:(K i:ℂ)≠0:=ofReal_ne_zero.mpr (Kpos i).ne'
      have E:(p i-(c0 a:ℂ))=4*(a:ℂ)*(K i:ℂ)/p i:=by
        change ((rootP a (K i):ℂ)-(c0 a:ℂ))=4*(a:ℂ)*(K i:ℂ)/(rootP a (K i):ℂ)
        exact_mod_cast rootP_displacement_exact ha.le (Kpos i).le
      change 4*(a:ℂ)/p i=(p i-(c0 a:ℂ))/(K i:ℂ)
      rw [E]
      have p0:p i≠0:=ofReal_ne_zero.mpr (lt_of_lt_of_le (by unfold c0;linarith) (roots_order ha.le (Kpos i).le).2.1).ne'
      field_simp [k0,p0])
  have J:Tendsto j l (𝓝 (-(opticalIncoherentResidue a)*ell-opticalMomentumCoefficient a)):=
    actual_hot_photon_joint_scaled_jet ha hot KL SL (Eventually.of_forall Kpos) S ratio
  have E:∀ᶠ i in l,incoherentScaledDen a (p i) (q i) (j i) (r i)*U i=
      incoherentScaledNum a (p i) (q i) (j i):=by
    filter_upwards [S] with i I
    have H:=true_hot_minus_trace_identity ha hot (Kpos i) I
    exact scaled_negative_partner_equation ha (Kpos i) (s i) (G i)
      (trueHotPolarMinusTrace a (K i) ha.le hot (Kpos i) (s i)) H
  exact incoherent_scaled_ratio_limit ha hot Lc sp RP Q J ratio E

lemma actual_hot_incoherent_Fourier_special_ne {a:ℝ} (ha:0<a) (r:ℝ):
    realAxis r≠(specialScale a:ℂ):=by
  intro z
  have E:=congrArg Complex.re z
  simp [realAxis,mul_re] at E
  linarith [specialScale_pos ha]

theorem actual_hot_incoherent_fixed_diffusive_ray {ι:Type*} {l:Filter ι} [l.IsCountablyGenerated]
    {a:ℝ} (ha:0<a) (hot:a<3) {K:ι→ℝ} (Kpos:∀i,0<K i) (KL:Tendsto K l (𝓝 0))
    {ell:ℂ} (Lc:ell∈closedRight) (sp:ell≠(specialScale a:ℂ)):
    Tendsto (fun i=>(K i:ℂ)*trueHotPolarMinusTrace a (K i) ha.le hot (Kpos i) (ell*(K i:ℂ))) l
      (𝓝 (-(opticalIncoherentResidue a)/(ell+(incoherentD a:ℂ)))):=by
  let s:=fun i=>ell*(K i:ℂ)
  have Kc:Tendsto (fun i=>(K i:ℂ)) l (𝓝 0):=by
    simpa only [ofReal_zero,Function.comp_def] using (Complex.continuous_ofReal.tendsto 0).comp KL
  have SL:Tendsto s l (𝓝 0):=by simpa only [mul_zero,s] using Kc.const_mul ell
  have S:∀ᶠ i in l,s i∈closedRight:=Eventually.of_forall (fun i=>by
    change 0≤(ell*(K i:ℂ)).re
    simp only [mul_re,ofReal_re,ofReal_im,mul_zero,sub_zero]
    exact mul_nonneg Lc (Kpos i).le)
  have R:Tendsto (fun i=>s i/(K i:ℂ)) l (𝓝 ell):=by
    apply tendsto_const_nhds.congr'
    exact Eventually.of_forall (fun i=>by
      change ell=ell*(K i:ℂ)/(K i:ℂ)
      exact (mul_div_cancel_right₀ _ (ofReal_ne_zero.mpr (Kpos i).ne')).symm)
  exact actual_hot_incoherent_polar_diffusion ha hot Kpos KL SL S R Lc sp

end AdS4CFT3.Planar.Hydro.FiniteKStability.HotPhotonHydro
