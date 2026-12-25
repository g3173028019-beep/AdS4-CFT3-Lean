import AdS4CFT3.RenyiDiskKernel
/-! # The actual two-angle integral for a real polarized boundary deformation
The field f(t) is Re[c exp(2πint)]. c=a−ib gives the boundary shape
a cos(nφ)+b sin(nφ); normalized Haar probabilities are converted to dφ
with two explicit factors 2π. Kernel limiting values are never exchanged
with an integral through the coincident singularity. -/
noncomputable section
namespace AdS4CFT3.Renyi.Disk.Fourier
open MeasureTheory AddCircle Complex Filter Set
open scoped ComplexConjugate Topology
def harmonic(n:ℤ)(c:ℂ)(t:T):ℂ:=(c*ch n t+conj c*ch (-n) t)/2
def paired(a:ℝ)(n:ℤ)(c:ℂ):ℂ:=(2*(Real.pi:ℂ))^2*∫u:T, evenKernel a u*
    (∫t:T,harmonic n c t*harmonic n c (t+u) ∂haarAddCircle) ∂haarAddCircle
lemma mean(k:ℤ):(∫t:T,ch k t ∂haarAddCircle)=if k=0 then 1 else 0:=by
  calc (∫t:T,ch k t ∂haarAddCircle)=AddCircle.fourierCoeff (T:=(1:ℝ)) (AddCircle.fourier k) 0:=by simp [AddCircle.fourierCoeff,AddCircle.fourier_zero,ch]
       _=_:=by rw [AddCircle.fourierCoeff_fourier,Pi.single_apply];split_ifs <;> simp_all
lemma mean3 {k:ℤ}(hk:k≠0)(a b d:ℂ):
    (∫t:T,a*ch k t+b*ch (-k) t+d ∂haarAddCircle)=d:=by
  have h(k:ℤ)(v:ℂ):Integrable (fun t:T=>v*ch k t) haarAddCircle:=(continuous_const.mul (ch_cont k)).integrable_of_hasCompactSupport (.of_compactSpace _)
  have ab:Integrable (fun t:T=>a*ch k t+b*ch (-k) t) haarAddCircle:=(h k a).add (h (-k) b)
  rw [integral_add ab (integrable_const d),integral_add (h k a) (h (-k) b),integral_const_mul,integral_const_mul,mean,mean]
  simp [hk]
lemma mulCh(k j:ℤ)(t:T):ch (k+j) t=ch k t*ch j t:=AddCircle.fourier_add
lemma invCh(k:ℤ)(t:T):ch k t*ch (-k) t=1:=by rw [←mulCh,add_neg_cancel];simp [ch,AddCircle.fourier_zero]
lemma correlation {n:ℤ}(hn:n≠0)(c:ℂ)(u:T):
    (∫t:T,harmonic n c t*harmonic n c (t+u) ∂haarAddCircle)=
      (c*conj c/4)*(ch n u+ch (-n) u):=by
  rw [←mean3 (k:=n+n) (by omega) (c^2*ch n u/4) ((conj c)^2*ch (-n) u/4) (c*conj c/4*(ch n u+ch (-n) u))]
  apply integral_congr_ae;filter_upwards with t
  simp only [harmonic,ch_shift,mulCh,neg_add];linear_combination (norm:=ring) c*conj c/4*(ch n u+ch (-n) u)*(invCh n t)
lemma evenC {a:ℝ}(h0:0≤a)(h1:a<1):Continuous (evenKernel a):=by
  have s:Continuous (fun t:T=>hKernel a 1 t+hKernel a (-1) t):=(kernel_cont h0 h1 1).add (kernel_cont h0 h1 (-1))
  exact s.const_mul (1/2:ℂ)
lemma projectCh(a:ℝ)(n:ℤ):
    (∫u:T,evenKernel a u*ch n u ∂haarAddCircle)=AddCircle.fourierCoeff (evenKernel a) (-n):=by
  unfold AddCircle.fourierCoeff;rw [neg_neg];apply integral_congr_ae;filter_upwards with t;exact mul_comm _ _
lemma paired_eval {a:ℝ}(h0:0≤a)(h1:a<1){n:ℕ}(hn:0<n)(c:ℂ):
    paired a n c=(2*(Real.pi:ℂ))^2*((‖c‖:ℂ)^2/2)*(↑(a^n*weight n):ℂ):=by
  have N:(n:ℤ)≠0:=by exact_mod_cast hn.ne'
  have int(k:ℤ):Integrable (fun u:T=>evenKernel a u*ch k u) haarAddCircle:=((evenC h0 h1).mul (ch_cont k)).integrable_of_hasCompactSupport (.of_compactSpace _)
  unfold paired;simp_rw [correlation N]
  have E:∀u:T,evenKernel a u*(c*conj c/4*(ch (n:ℤ) u+ch (-(n:ℤ)) u))=
      (c*conj c/4)*(evenKernel a u*ch (n:ℤ) u+evenKernel a u*ch (-(n:ℤ)) u):=by intro;ring
  simp_rw [E];rw [integral_const_mul,integral_add (int _) (int _),projectCh,projectCh,neg_neg,
    even_symm h0 h1,spectrum h0 h1,Complex.mul_conj'];ring
theorem limit_pair {n:ℕ}(hn:0<n)(c:ℂ):
    Tendsto (fun a=>paired a n c) (𝓝[<] (1:ℝ))
      (𝓝 ((2*(Real.pi:ℂ))^2*((‖c‖:ℂ)^2/2)*(weight n:ℂ))):=by
  have h:ContinuousAt (fun a:ℝ=>(2*(Real.pi:ℂ))^2*((‖c‖:ℂ)^2/2)*(↑(a^n*weight n):ℂ)) 1:=by fun_prop
  have l:=h.tendsto.mono_left (nhdsWithin_le_nhds (s:=Iio 1));simp only [one_pow,one_mul] at l
  apply l.congr';filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds (by norm_num:(0:ℝ)<1))] with a ha h0
  exact (paired_eval (le_of_lt h0) ha hn c).symm
theorem scale_zero {a:ℝ}(h0:0≤a)(h1:a<1)(c:ℂ):paired a 0 c=0:=by
  have S:=spectrum h0 h1 0
  have h:(∫u:T,evenKernel a u ∂haarAddCircle)=0:=by simpa [AddCircle.fourierCoeff,AddCircle.fourier_zero,weight] using S
  unfold paired;simp [harmonic,ch,AddCircle.fourier_zero,integral_mul_const,h]
end AdS4CFT3.Renyi.Disk.Fourier
