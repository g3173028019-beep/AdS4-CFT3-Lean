import AdS4CFT3.HydroElectricRNFiniteKHotSoundDarbouxLimitsCore
/-!
# Sound resonant scaling of the hot RN Darboux partner
Write real k=ε>0, K=ε² and s=ε(ell+d ε), ell²=−1/2.
At this sound scale the nominal ideal denominator K/2+s²
is cubic in ε. The actual axial source has εG→1/ell.
Retaining bG=K²G/(2c₊) at the same order yields the
sound attenuation coefficient 1/(2c₀). This core proves the
exact finite-K rescaling and convergence algebra before
substituting the true radial solution.
-/
noncomputable section
set_option maxHeartbeats 180000
open Real Complex Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.HotShearHydro
open HotDarboux

def soundAttenuation (a:ℝ):ℝ:=1/(2*c0 a)

lemma sound_attenuation_positive {a:ℝ} (ha:0≤a):0<soundAttenuation a:=by
  unfold soundAttenuation c0
  positivity

lemma acoustic_ell_ne {ell:ℂ} (L:ell^2= -1/2):ell≠0:=by
  intro H
  rw [H] at L
  norm_num at L

lemma acoustic_denominator_nonzero {a:ℝ} (ha:0≤a) {ell d:ℂ}
    (L:ell^2= -1/2) (D:0≤d.re):
    2*ell*(d+(soundAttenuation a:ℂ))≠0:=by
  have P:=sound_attenuation_positive ha
  have S:d+(soundAttenuation a:ℂ)≠0:=by
    intro E
    have R:=congrArg Complex.re E
    simp only [add_re,ofReal_re,zero_re] at R
    linarith
  exact mul_ne_zero (mul_ne_zero (by norm_num) (acoustic_ell_ne L)) S

lemma acoustic_den_value {a:ℝ} (ha:0≤a) {ell d:ℂ} (L:ell^2= -1/2):
    (1/ell)/(2*(c0 a:ℂ))-2*ell*d= -2*ell*(d+(soundAttenuation a:ℂ)):=by
  have c:(c0 a:ℂ)≠0:=ofReal_ne_zero.mpr (by unfold c0;linarith)
  have e:=acoustic_ell_ne L
  unfold soundAttenuation
  push_cast
  field_simp [c,e]
  linear_combination (norm:=ring) (2:ℂ)*L

theorem acoustic_exact_scaled_equation {ε p ell d g P:ℂ}
    (ek:ε≠0) (pk:p≠0) (L:ell^2= -1/2)
    (H:(ε^4/(2*p)*g-ε^2/2-(ε*(ell+d*ε))^2)*P=
      ε^4/(2*p)+p/ε^2-g):
    (ε*g/(2*p)-2*ell*d-d^2*ε)*(ε^5*P)=
      ε^6/(2*p)+p-ε^2*g:=by
  have E:ε^2/2+(ε*(ell+d*ε))^2=
      ε^3*(2*ell*d+d^2*ε):=by
    linear_combination (norm:=ring) ε^2*L
  have H':(ε^4/(2*p)*g-(ε^2/2+(ε*(ell+d*ε))^2))*P=
      ε^4/(2*p)+p/ε^2-g:=by
    linear_combination (norm:=ring) H
  rw [E] at H'
  field_simp [ek,pk] at H' ⊢
  linear_combination (norm:=ring) H'

theorem acoustic_scaled_response_limit {ι:Type*} {l:Filter ι} {a:ℝ}
    (ha:0≤a) {ell d:ℂ} (L:ell^2= -1/2) (D:0≤d.re) {ε p g P:ι→ℂ}
    (EL:Tendsto ε l (𝓝 0)) (PL:Tendsto p l (𝓝 (c0 a:ℂ)))
    (G:Tendsto (fun i=>ε i*g i) l (𝓝 (1/ell)))
    (eqn:∀ᶠ i in l,
      (ε i*g i/(2*p i)-2*ell*d-d^2*ε i)*(ε i^5*P i)= ε i^6/(2*p i)+p i-ε i^2*g i):
    Tendsto (fun i=>ε i^5*P i) l
      (𝓝 (-(c0 a:ℂ)/(2*ell*(d+(soundAttenuation a:ℂ))))) :=by
  have c:(c0 a:ℂ)≠0:=ofReal_ne_zero.mpr (by unfold c0;linarith)
  have DenN:2*(c0 a:ℂ)≠0:=mul_ne_zero (by norm_num) c
  have DN:=acoustic_denominator_nonzero ha L D
  have Den:Tendsto (fun i=>ε i*g i/(2*p i)-2*ell*d-d^2*ε i) l
      (𝓝 (-(2*ell*(d+(soundAttenuation a:ℂ))))) :=by
    have T:=((G.div (PL.const_mul 2) DenN).sub_const (2*ell*d)).sub (EL.const_mul (d^2))
    simp only [mul_zero,sub_zero] at T
    rw [acoustic_den_value ha L] at T
    simpa only [neg_mul,Pi.div_apply] using T
  have KG:Tendsto (fun i=>ε i^2*g i) l (𝓝 0):=by
    have T:=EL.mul G
    simp only [zero_mul] at T
    apply T.congr'
    exact Eventually.of_forall (fun i=>by ring)
  have Num:Tendsto (fun i=>ε i^6/(2*p i)+p i-ε i^2*g i) l (𝓝 (c0 a:ℂ)):=by
    have T:=(((EL.pow 6).div (PL.const_mul 2) DenN).add PL).sub KG
    simpa only [zero_pow (by norm_num:6≠0),zero_div,zero_add,sub_zero,Pi.div_apply] using T
  have NZ:∀ᶠ i in l, ε i*g i/(2*p i)-2*ell*d-d^2*ε i≠0:=
    Den.eventually_ne (neg_ne_zero.mpr DN)
  have T:=Num.div Den (neg_ne_zero.mpr DN)
  have E:(c0 a:ℂ)/(-(2*ell*(d+(soundAttenuation a:ℂ))))=
    -(c0 a:ℂ)/(2*ell*(d+(soundAttenuation a:ℂ))):=by rw [div_neg,neg_div]
  rw [E] at T
  apply T.congr'
  filter_upwards [eqn,NZ] with i H N
  exact (div_eq_iff N).mpr (by rw [mul_comm];exact H.symm)

end AdS4CFT3.Planar.Hydro.FiniteKStability.HotShearHydro
