import AdS4CFT3.HydroElectricRNFiniteKHotSoundDarbouxLimitArithmetic
import AdS4CFT3.HydroElectricRNFiniteKHotShearHydroScaleCore
import AdS4CFT3.HydroElectricRNFiniteKResponseMatrix
import AdS4CFT3.HydroElectricRNFiniteKPolarDeformation
/-!
# Sound-scale partner limit arithmetic for the charged RN roots

The physical Robin product identity gives two different
scalings. The positive-root polar trace has a K⁻² sound
propagator; the negative-root trace is smaller than K⁻¹
when s²/K tends to a nonzero nonsound value. This file
isolates the limit arithmetic before supplying actual
Dirichlet and physical Robin curves.
-/
noncomputable section
set_option maxHeartbeats 250000
open Real Complex Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.HotDarboux
open Polar HotShearHydro

lemma minus_shift_ratio {a K:ℝ} (ha:0<a) (K0:0<K):
    rootM a K/K= -4*a/rootP a K:=by
  have rp:0<rootP a K:=lt_of_lt_of_le (by unfold c0;linarith) (roots_order ha.le K0.le).2.1
  field_simp [K0.ne',rp.ne']
  have E:=root_product ha.le K0.le
  nlinarith

lemma minus_b_ratio {a K:ℝ} (ha:0<a) (K0:0<K):
    b K (rootM a K)/K= -rootP a K/(8*a):=by
  have rp:0<rootP a K:=lt_of_lt_of_le (by unfold c0;linarith) (roots_order ha.le K0.le).2.1
  have E:=root_product ha.le K0.le
  have rm:rootM a K≠0:=by intro h;rw [h,mul_zero] at E;nlinarith [mul_pos ha K0]
  unfold b
  field_simp [K0.ne',ha.ne',rm]
  nlinarith

theorem sound_plus_scaled_partner_limit {ι:Type*} {l:Filter ι} {a:ℝ} (ha:0<a)
    {K:ι→ℝ} {s G P:ι→ℂ} {z:ℂ} (z0:z+1/2≠0)
    (KP:∀ᶠ i in l,0<K i) (KL:Tendsto K l (𝓝 0))
    (rp:Tendsto (fun i=>(rootP a (K i):ℂ)) l (𝓝 (c0 a:ℂ)))
    (SG:Tendsto (fun i=>(K i:ℂ)*G i) l (𝓝 0))
    (SL:Tendsto (fun i=>s i^2/(K i:ℂ)) l (𝓝 z))
    (E:∀ᶠ i in l,((b (K i) (rootP a (K i)):ℂ)*G i-(K i:ℂ)/2-s i^2)*P i=
      -((b (K i) (rootP a (K i)):ℂ)+(rootP a (K i)/K i:ℝ)-G i)):
    Tendsto (fun i=>(K i:ℂ)^2*P i) l (𝓝 ((c0 a:ℂ)/(z+1/2))):=by
  let p:=fun i=>(rootP a (K i):ℂ)
  let cK:=fun i=>(K i:ℂ)
  have c0nz:(c0 a:ℂ)≠0:=ofReal_ne_zero.mpr (by unfold c0;linarith)
  have KC:Tendsto cK l (𝓝 0):=by simpa only [ofReal_zero,Function.comp_def] using (Complex.continuous_ofReal.tendsto 0).comp KL
  have KN:∀ᶠ i in l,cK i≠0:=KP.mono (fun _ I=>ofReal_ne_zero.mpr I.ne')
  have PN:∀ᶠ i in l,p i≠0:=KP.mono (fun _ I=>ofReal_ne_zero.mpr
    (lt_of_lt_of_le (by unfold c0;linarith) (roots_order ha.le I.le).2.1).ne')
  have EQ:∀ᶠ i in l,((cK i^2/(2*p i))*G i-cK i/2-s i^2)*P i=
    -(cK i^2/(2*p i)+p i/cK i-G i):=by
    filter_upwards [E] with i H
    simpa only [b,ofReal_div,ofReal_mul,ofReal_pow,ofReal_ofNat,p,cK] using H
  exact sound_plus_limit_arithmetic c0nz z0 KN PN KC rp SG SL EQ

theorem sound_minus_scaled_partner_limit {ι:Type*} {l:Filter ι} {a:ℝ} (ha:0<a)
    {K:ι→ℝ} {s G P:ι→ℂ} {z:ℂ} (z0:z≠0)
    (KP:∀ᶠ i in l,0<K i) (KL:Tendsto K l (𝓝 0))
    (rp:Tendsto (fun i=>(rootP a (K i):ℂ)) l (𝓝 (c0 a:ℂ)))
    (Gn:Tendsto G l (𝓝 (-(4*(a:ℂ)/(c0 a:ℂ)))))
    (SL:Tendsto (fun i=>s i^2/(K i:ℂ)) l (𝓝 z))
    (E:∀ᶠ i in l,((b (K i) (rootM a (K i)):ℂ)*G i-(K i:ℂ)/2-s i^2)*P i=
      -((b (K i) (rootM a (K i)):ℂ)+(rootM a (K i)/K i:ℝ)-G i)):
    Tendsto (fun i=>(K i:ℂ)*P i) l (𝓝 0):=by
  let p:=fun i=>(rootP a (K i):ℂ)
  let cK:=fun i=>(K i:ℂ)
  have a0:(a:ℂ)≠0:=ofReal_ne_zero.mpr ha.ne'
  have c0nz:(c0 a:ℂ)≠0:=ofReal_ne_zero.mpr (by unfold c0;linarith)
  have KC:Tendsto cK l (𝓝 0):=by simpa only [ofReal_zero,Function.comp_def] using (Complex.continuous_ofReal.tendsto 0).comp KL
  have KN:∀ᶠ i in l,cK i≠0:=KP.mono (fun _ I=>ofReal_ne_zero.mpr I.ne')
  have PN:∀ᶠ i in l,p i≠0:=KP.mono (fun _ I=>ofReal_ne_zero.mpr
    (lt_of_lt_of_le (by unfold c0;linarith) (roots_order ha.le I.le).2.1).ne')
  have EQ:∀ᶠ i in l,((cK i*(-p i/(8*(a:ℂ))))*G i-cK i/2-s i^2)*P i=
      -(cK i*(-p i/(8*(a:ℂ)))+(-4*(a:ℂ)/p i)-G i):=by
    filter_upwards [KP,E] with i I Ei
    have k0:cK i≠0:=ofReal_ne_zero.mpr I.ne'
    have B:(b (K i) (rootM a (K i)):ℂ)=cK i*(-p i/(8*(a:ℂ))):=by
      have h:((b (K i) (rootM a (K i))/K i:ℝ):ℂ)= -p i/(8*(a:ℂ)):=by
        change ((b (K i) (rootM a (K i))/K i:ℝ):ℂ)= -(rootP a (K i):ℂ)/(8*(a:ℂ))
        exact_mod_cast minus_b_ratio ha I
      push_cast at h
      change (b (K i) (rootM a (K i)):ℂ)/cK i= -p i/(8*(a:ℂ)) at h
      exact ((div_eq_iff k0).mp h).trans (mul_comm _ _)
    have M:((rootM a (K i)/K i:ℝ):ℂ)= -4*(a:ℂ)/p i:=by
      change ((rootM a (K i)/K i:ℝ):ℂ)= -4*(a:ℂ)/(rootP a (K i):ℂ)
      exact_mod_cast minus_shift_ratio ha I
    rw [B,M] at Ei
    exact Ei
  exact sound_minus_limit_arithmetic a0 c0nz z0 KN PN KC rp Gn SL EQ

end AdS4CFT3.Planar.Hydro.FiniteKStability.HotDarboux
