import AdS4CFT3.RenyiDiskFourier
/-! # Off-diagonal Abel limit is the real twist-displacement two-point kernel
On a unit circle its chord length is ‖1−e^(iφ)‖. No Fourier coefficient
is postulated: `RenyiDiskFourier` computes the actual Haar projection. -/
noncomputable section
namespace AdS4CFT3.Renyi.Disk.Fourier
open Real Complex Filter
open scoped ComplexConjugate Topology
lemma chord_algebra {z:ℂ}(h:‖z‖=1)(hne:z≠1):
    z^2/(1-z)^4=1/(‖1-z‖:ℂ)^4:=by
  have nz:z≠0:=by intro e;rw [e,norm_zero] at h;norm_num at h
  have nz1:1-z≠0:=sub_ne_zero.mpr hne.symm
  have inv:conj z=1/z:=by apply (eq_div_iff nz).mpr;rw [mul_comm,Complex.mul_conj',h];norm_num
  have sq:(‖1-z‖:ℂ)^2= -(1-z)^2/z:=by
    rw [←Complex.mul_conj',map_sub,map_one,inv];field_simp [nz];ring
  rw [show (‖1-z‖:ℂ)^4=((‖1-z‖:ℂ)^2)^2 by ring,sq];field_simp [nz,nz1] <;> ring
lemma ch_neg(k:ℤ)(t:T):ch (-k) t=conj (ch k t):=AddCircle.fourier_neg
lemma ch_shift(k:ℤ)(t u:T):ch k (t+u)=ch k t*ch k u:=by
  simp only [ch,AddCircle.fourier_apply,zsmul_add,AddCircle.toCircle_add,Circle.coe_mul]
lemma hKernel_one {k:ℤ}{t:T}(hne:ch k t≠1):hKernel 1 k t=1/(‖1-ch k t‖:ℂ)^4:=by
  simpa [hKernel] using chord_algebra (ch_norm k t) hne
lemma radialC {k:ℤ}{t:T}(hne:ch k t≠1):ContinuousAt (fun a:ℝ=>hKernel a k t) 1:=by
  have c:ContinuousAt (fun a:ℝ=>(a:ℂ)*ch k t) 1:=Complex.continuous_ofReal.continuousAt.mul continuousAt_const
  exact (c.pow 2).div ((continuousAt_const.sub c).pow 4) (by simpa using pow_ne_zero 4 (sub_ne_zero.mpr hne.symm))
lemma chMinus_ne {t:T}(hne:ch 1 t≠1):ch (-1) t≠1:=by
  intro H;apply hne
  have E:conj (ch 1 t)=1:=(ch_neg 1 t).symm.trans H
  have h:=congrArg (starRingEnd ℂ) E;simpa only [starRingEnd_self_apply,map_one] using h
lemma chMinus_mag(t:T):‖1-ch (-1) t‖=‖1-ch 1 t‖:=by
  calc ‖1-ch (-1) t‖=‖conj (1-ch 1 t)‖:=by rw [ch_neg 1 t,map_sub,map_one]
       _=_:=Complex.norm_conj _
lemma even_one {t:T}(hne:ch 1 t≠1):evenKernel 1 t=1/(‖1-ch 1 t‖:ℂ)^4:=by
  unfold evenKernel;rw [hKernel_one (k:=1) hne,hKernel_one (k:=(-1)) (chMinus_ne hne),chMinus_mag];ring
lemma even_pointC {t:T}(hne:ch 1 t≠1):ContinuousAt (fun a=>evenKernel a t) 1:=by
  have p:=radialC (k:=1) hne
  have m:=radialC (k:=(-1)) (chMinus_ne hne)
  have s:ContinuousAt (fun a:ℝ=>hKernel a 1 t+hKernel a (-1) t) 1:=p.add m
  exact s.const_mul (1/2:ℂ)
theorem off_diagonal {t:T}(hne:ch 1 t≠1):
    Tendsto (fun a=>evenKernel a t) (𝓝[<] (1:ℝ)) (𝓝 (1/(‖1-ch 1 t‖:ℂ)^4)):=by
  have h:Tendsto (fun a=>evenKernel a t) (𝓝[<] (1:ℝ)) (𝓝 (evenKernel 1 t)):=(even_pointC hne).tendsto.mono_left nhdsWithin_le_nhds
  simpa only [even_one hne] using h
end AdS4CFT3.Renyi.Disk.Fourier
