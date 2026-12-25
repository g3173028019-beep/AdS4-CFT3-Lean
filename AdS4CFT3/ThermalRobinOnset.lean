import AdS4CFT3.ThermalRobinPoles
import AdS4CFT3.ThermalSpectralShape
import Mathlib.Analysis.Complex.RealDeriv

/-! Location alone does not fix a critical pole. Its complex residue and the
linear motion of a growing mode are computed from the actual zero-frequency
transmission into the horizon for every H² momentum. -/
namespace AdS4CFT3.Scalar.Thermal
open Complex Real MeasureTheory Filter Set
open scoped Topology ComplexConjugate
noncomputable section

def horizonSlope (s xi ω:ℝ):ℝ:=Complex.normSq (inAmplitude s xi ω/sourceAmplitude s xi ω)/(2*s)
lemma horizonSlope_pos {s:ℝ}(S:0<s)(U:s<1)(xi ω:ℝ):0<horizonSlope s xi ω:=by
  obtain ⟨A,B⟩:=real_parameters xi ω U
  have H:inAmplitude s xi ω≠0:=(incoming_horizon A.le B S (horizonExp (ω:ℂ)) (betaMinus s)).2
  exact div_pos (Complex.normSq_pos.mpr (div_ne_zero H (sourceDatum_ne B S))) (by positivity)
lemma absorption_linear {s:ℝ}(S:0<s)(U:s<1)(xi ω:ℝ):
    (green s xi (ω:ℂ)).im=ω*horizonSlope s xi ω:=by
  have V:=normalized_absorption xi ω S U;unfold horizonSlope;field_simp[S.ne'];linear_combination V
lemma horizonSlope_cont {s:ℝ}(S:0<s)(U:s<1)(xi:ℝ):ContinuousAt (horizonSlope s xi) 0:=by
  obtain ⟨A,B⟩:=real_parameters xi 0 U
  have G(h:ℝ→ℂ)(Z:0<(h 0).re)(F:Continuous h):ContinuousAt (fun x=>Complex.Gamma (h x)) 0:=(gamma_right_cont Z).comp (f:=h) F.continuousAt
  have GA:=G (fun x=>aMode s xi (x:ℂ)+(s:ℂ)) (by simp only[Complex.add_re,Complex.ofReal_re];linarith) (by unfold aMode gaussA horizonExp;fun_prop)
  have GB:=G (fun x=>bMode s xi (x:ℂ)+(s:ℂ)) (by simp only[Complex.add_re,Complex.ofReal_re];linarith) (by unfold bMode gaussB horizonExp;fun_prop)
  have GC:=G (fun x=>1-I*(x:ℂ)) (by norm_num) (by fun_prop)
  have D:Complex.Gamma (1-I*((0:ℝ):ℂ))*Complex.Gamma (s:ℂ)≠0:=by simp only[Complex.ofReal_zero,mul_zero,sub_zero,Complex.Gamma_one,one_mul];exact Complex.Gamma_ne_zero_of_re_pos S
  have F:ContinuousAt (fun ω:ℝ=>(Complex.Gamma (aMode s xi (ω:ℂ)+(s:ℂ))*Complex.Gamma (bMode s xi (ω:ℂ)+(s:ℂ)))/(Complex.Gamma (1-I*(ω:ℂ))*Complex.Gamma (s:ℂ))) 0:=(GA.mul GB).div (GC.mul continuousAt_const) D
  unfold horizonSlope;simp_rw[transmission_gamma xi _ S U];exact (Complex.continuous_normSq.continuousAt.comp F).div_const _
lemma absorption_deriv {s:ℝ}(S:0<s)(U:s<1)(xi:ℝ):HasDerivAt (fun ω:ℝ=>(green s xi (ω:ℂ)).im) (horizonSlope s xi 0) 0:=by
  apply hasDerivAt_iff_tendsto_slope_zero.mpr;apply ((horizonSlope_cont S U xi).tendsto.mono_left (nhdsWithin_le_nhds (s:=({0}ᶜ:Set ℝ)))).congr'
  filter_upwards [self_mem_nhdsWithin] with w hw;have W:w≠0:=hw
  rw[zero_add,absorption_linear S U xi w,absorption_linear S U xi 0,zero_mul,sub_zero,smul_eq_mul];field_simp[W]
lemma green_at_origin {s:ℝ}(S:0<s)(xi:ℝ):AnalyticAt ℂ (green s xi) 0:=by
  have H(k:ℝ)(n:ℕ):(0:ℂ)≠qnm n s k:=by
    intro E;have J:=congrArg Complex.im E
    simp [qnm,Complex.mul_im,Complex.mul_re] at J;linarith [Nat.cast_nonneg (α:=ℝ) n]
  exact green_analytic_off (H xi) (H (-xi))
lemma static_mode (s xi:ℝ):green s xi 0=(euclidRobin s xi 0:ℂ):=by simpa only[imaginaryMode,Complex.ofReal_zero,mul_zero] using euclid_product s xi 0

/-- The complex derivative at ω=0 is fixed by the horizon, not merely its
imaginary part: euclidean-axis reality removes the other component. -/
theorem onset_derivative {s:ℝ}(S:0<s)(U:s<1)(xi:ℝ):
    HasDerivAt (green s xi) (I*(horizonSlope s xi 0:ℂ)) 0:=by
  let d:=deriv (green s xi) 0
  have A:HasDerivAt (green s xi) d 0:=(green_at_origin S xi).differentiableAt.hasDerivAt
  have AR:HasDerivAt (fun w:ℝ=>green s xi (w:ℂ)) d 0:=A.comp_ofReal
  have IM:HasDerivAt (fun w:ℝ=>(green s xi (w:ℂ)).im) d.im 0:=Complex.imCLM.hasFDerivAt.comp_hasDerivAt _ AR
  have ID:d.im=horizonSlope s xi 0:=IM.unique (absorption_deriv S U xi)
  have D:HasDerivAt (fun w:ℂ=>I*w) I 0:=by simpa only[id_eq,mul_one] using ((hasDerivAt_id (0:ℂ)).const_mul I)
  have W:HasDerivAt (fun w:ℂ=>green s xi (I*w)) (d*I) 0:=(show HasDerivAt (green s xi) d (I*0) by simpa using A).comp 0 D
  have Z:HasDerivAt (fun w:ℝ=>(green s xi (imaginaryMode w)).im) (d*I).im 0:=Complex.imCLM.hasFDerivAt.comp_hasDerivAt _ W.comp_ofReal
  have E:(fun w:ℝ=>(green s xi (imaginaryMode w)).im)=fun _=>0:=funext fun w=>by rw[euclid_product,Complex.ofReal_im]
  rw[E] at Z;have Y:=Z.unique (hasDerivAt_const (0:ℝ) (0:ℝ))
  apply A.congr_deriv;apply Complex.ext <;> simp_all [Complex.mul_im,Complex.mul_re]

/-- Finite critical residue in the prescribed B=κA scheme. -/
theorem critical_residue {s:ℝ}(S:0<s)(U:s<1)(xi:ℝ):
    Tendsto (fun ω:ℂ=>ω*mixedThermalGreen s (euclidRobin s xi 0) xi ω) (𝓝[≠]0) (𝓝 ((-I*(horizonSlope s xi 0:ℂ))⁻¹)):=by
  let α:=horizonSlope s xi 0;have P:0<α:=horizonSlope_pos S U xi 0
  have D:HasDerivAt (fun w:ℂ=>(euclidRobin s xi 0:ℂ)-green s xi w) (-(I*(α:ℂ))) 0:=(onset_derivative S U xi).const_sub (euclidRobin s xi 0:ℂ)
  have V:=D.tendsto_slope_zero
  simp only[zero_add,static_mode,sub_self,sub_zero,smul_eq_mul] at V
  have T:= V.inv₀ (neg_ne_zero.mpr (mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr P.ne')))
  rw[neg_mul];apply T.congr;intro w;unfold mixedThermalGreen;rw[mul_inv,inv_inv]

/-- Exact motion of the imaginary-frequency crossing as the physical
mixed coupling leaves its static value, at arbitrary H² momentum. -/
theorem euclid_onset {s:ℝ}(S:0<s)(U:s<1)(xi:ℝ):HasDerivAt (euclidRobin s xi) (-horizonSlope s xi 0) 0:=by
  let α:=horizonSlope s xi 0;have A:=onset_derivative S U xi
  have D:HasDerivAt (fun w:ℂ=>I*w) I 0:=by simpa only[id_eq,mul_one] using ((hasDerivAt_id (0:ℂ)).const_mul I)
  have G:HasDerivAt (fun w:ℂ=>green s xi (I*w)) (I*(α:ℂ)*I) 0:=(show HasDerivAt (green s xi) (I*(α:ℂ)) (I*0) by simpa only[mul_zero] using A).comp 0 D
  have H:HasDerivAt (fun w:ℝ=>(green s xi (imaginaryMode w)).re) (I*(α:ℂ)*I).re 0:=Complex.reCLM.hasFDerivAt.comp_hasDerivAt _ G.comp_ofReal
  have E:(fun w:ℝ=>(green s xi (imaginaryMode w)).re)=euclidRobin s xi:=funext fun w=>by rw[euclid_product,Complex.ofReal_re]
  rw[E] at H;apply H.congr_deriv;simp [α,Complex.mul_re,Complex.mul_im]

theorem critical_simple_order {s:ℝ}(S:0<s)(U:s<1)(xi:ℝ):
    meromorphicOrderAt (mixedThermalGreen s (euclidRobin s xi 0) xi) 0= -1:=by
  let f:=fun w:ℂ=>(euclidRobin s xi 0:ℂ)-green s xi w
  have A:AnalyticAt ℂ f 0:=analyticAt_const.sub (green_at_origin S xi)
  have Z:f 0=0:=by unfold f;rw[static_mode,sub_self]
  have D:HasDerivAt f (-(I*(horizonSlope s xi 0:ℂ))) 0:=(onset_derivative S U xi).const_sub _
  have N:deriv f 0≠0:=by rw[D.deriv];exact neg_ne_zero.mpr (mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr (horizonSlope_pos S U xi 0).ne'))
  change meromorphicOrderAt (f⁻¹) 0= -1
  rw[meromorphicOrderAt_inv,A.meromorphicOrderAt_eq,A.analyticOrderAt_eq_one_of_zero_deriv_ne_zero Z N];rfl

#print axioms critical_residue
#print axioms critical_simple_order
end
end AdS4CFT3.Scalar.Thermal
