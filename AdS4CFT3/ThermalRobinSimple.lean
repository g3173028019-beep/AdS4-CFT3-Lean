import AdS4CFT3.ThermalRobinQuadrant

/-! A right-half-plane ray argument fixes the order of a zero of the true
bulk retarded response on the imaginary axis. In contrast to a sign of a
finite difference, it gives a strictly nonzero local slope at every rate. -/
namespace AdS4CFT3.Scalar.Thermal
open Complex Real Filter Set
open scoped Topology ComplexConjugate
noncomputable section

lemma right_ray_lead {f g:ℂ→ℂ}{c:ℂ}{n:ℕ}(C:c.re=0)(G:ContinuousAt g c)
    (E:∀ᶠ z in 𝓝 c,f z=(z-c)^n*g z)(H:∀ᶠ z in 𝓝 c,0≤z.re→0≤(f z).im)
    (d:ℂ)(D:0≤d.re):0≤(d^n*g c).im:=by
  let p:=fun t:ℝ=>c+(t:ℂ)*d
  have T:Tendsto p (𝓝[>](0:ℝ)) (𝓝 c):=by
    have V:Continuous p:=by unfold p;fun_prop
    have Z:p 0=c:=by simp [p]
    simpa only[Z] using (V.continuousAt (x:=0)).tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))
  have L:Tendsto (fun t:ℝ=>(d^n*g (p t)).im) (𝓝[>](0:ℝ)) (𝓝 (d^n*g c).im):=Complex.continuous_im.continuousAt.tendsto.comp ((G.tendsto.comp T).const_mul _)
  apply ge_of_tendsto L
  filter_upwards [T.eventually E,T.eventually H,self_mem_nhdsWithin] with t e h ht
  have P:0<t:=ht
  have R:0≤(p t).re:=by simp [p,Complex.mul_re,C,mul_nonneg P.le D]
  have S:p t-c=(t:ℂ)*d:=by simp [p]
  have Z:=h R
  rw[e,S,mul_pow,←Complex.ofReal_pow, mul_assoc,Complex.mul_im,Complex.ofReal_im,zero_mul,add_zero,Complex.ofReal_re] at Z
  exact nonneg_of_mul_nonneg_right Z (pow_pos P n)

lemma right_power_order {g:ℂ}{n:ℕ}(N:0<n)(G:g≠0)(H:∀d:ℂ,0≤d.re→0≤(d^n*g).im):n=1:=by
  by_contra V;have N2:2≤n:=by omega
  have T:(2:ℝ)≤(n:ℝ):=by exact_mod_cast N2
  have P:0<(n:ℝ):=by positivity
  have Q:∀θ:ℝ, -(Real.pi)≤θ→θ≤Real.pi→0≤(Complex.exp ((θ:ℂ)*I)*g).im:=by
    intro θ L U
    let d:=Complex.exp (((θ/(n:ℝ):ℝ):ℂ)*I)
    have A:0≤d.re:=by
      rw[show d=Complex.exp (((θ/(n:ℝ):ℝ):ℂ)*I) from rfl,Complex.exp_ofReal_mul_I_re]
      apply Real.cos_nonneg_of_mem_Icc;constructor
      · apply (le_div_iff₀ P).mpr;nlinarith [mul_nonneg (sub_nonneg.mpr T) Real.pi_pos.le]
      · apply (div_le_iff₀ P).mpr;nlinarith [mul_nonneg (sub_nonneg.mpr T) Real.pi_pos.le]
    have B:d^n=Complex.exp ((θ:ℂ)*I):=by
      unfold d;rw[←Complex.exp_mul_natCast];congr 1;push_cast;field_simp [(show (n:ℂ)≠0 by exact_mod_cast N.ne')] <;> ring
    simpa only[B] using H d A
  have A:=H 1 (by norm_num)
  have B:=Q Real.pi (by linarith [Real.pi_pos]) le_rfl
  have C:=Q (Real.pi/2) (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
  have E:=Q (-(Real.pi/2)) (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
  simp only[one_pow,one_mul] at A
  rw[Complex.exp_pi_mul_I,neg_one_mul,Complex.neg_im] at B
  rw[Complex.ofReal_div,Complex.ofReal_ofNat,Complex.exp_pi_div_two_mul_I,Complex.I_mul_im] at C
  rw[Complex.ofReal_neg,Complex.ofReal_div,Complex.ofReal_ofNat,neg_mul,Complex.exp_neg,Complex.exp_pi_div_two_mul_I,Complex.inv_I,neg_mul,Complex.neg_im,Complex.I_mul_im] at E
  apply G;apply Complex.ext <;> simp only[Complex.zero_re,Complex.zero_im] <;> linarith

lemma right_germ_slope {f:ℂ→ℂ}{c:ℂ}(A:AnalyticAt ℂ f c)(C:c.re=0)(Z:f c=0)
    (F:¬∀ᶠ z in 𝓝 c,f z=0)(H:∀ᶠ z in 𝓝 c,0≤z.re→0≤(f z).im):
    (deriv f c).re=0 ∧ 0<(deriv f c).im:=by
  obtain ⟨n,g,G,N,E⟩:=A.exists_eventuallyEq_pow_smul_ne_zero_iff.mpr F
  simp only[smul_eq_mul] at E
  have P:0<n:=by
    by_contra! V;have W:n=0:=by omega
    have X:=E.self_of_nhds;rw[Z,W,pow_zero,one_mul] at X;exact N X.symm
  have X:=right_ray_lead C G.continuousAt E H
  have N1:=right_power_order P N X
  subst n;simp only[pow_one] at E X
  have D:HasDerivAt (fun z:ℂ=>(z-c)*g z) (g c) c:=by
    simpa only[id_eq,Pi.mul_apply,one_mul,sub_self,zero_mul,add_zero] using (((hasDerivAt_id c).sub_const c).fun_mul G.differentiableAt.hasDerivAt)
  have EQ:f =ᶠ[𝓝 c] (fun z:ℂ=>(z-c)*g z):=E
  have K:deriv f c=g c:=EQ.deriv_eq.trans D.deriv
  rw[K]
  have Y:=X 1 (by norm_num);have I1:=X I (by norm_num);have I2:=X (-I) (by norm_num)
  simp only[one_mul] at Y;rw[Complex.I_mul_im] at I1
  rw[neg_mul,Complex.neg_im,Complex.I_mul_im] at I2
  have R:(g c).re=0:=le_antisymm (by linarith) I1
  exact ⟨R,Y.lt_of_ne (fun h=>N (Complex.ext R h.symm))⟩

end
end AdS4CFT3.Scalar.Thermal
