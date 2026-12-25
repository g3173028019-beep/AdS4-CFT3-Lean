import AdS4CFT3.TwistedIndependentKernel
/-! # One global physical logarithm and its actual derivative at two independent flavors
The negative of the Möbius scattering factor misses the logarithmic cut.
Using this *one* logarithm avoids false square-root or separately unwrapped
phase identities. The strict dissipativity survives the Chamber.line integral on
the full asymmetric strip. -/
noncomputable section
namespace AdS4CFT3.Twisted.AlgebraicBethe.Flavor.Independent
open Complex Set Filter MeasureTheory Chamber Chamber.Homotopy
open scoped Topology
theorem good {p:Region}{z:ℂ}(w:window p z):pole (b p) z≠0 ∧ pole (-a p) z≠0:=by
  simpa only [sa_of] using pole_regular (p:=p) (q:=-z.im) w z.re
theorem lift_scatter {p:Region}{z:ℂ}(w:window p z):Complex.exp (logChi p z)=Abelian.scattering (fug (lift p)) (Complex.exp z):=by
  rw [←Abelian.physical_scattering,kernel_mobius,logChi,Complex.exp_sub,Complex.exp_log (Complex.mem_slitPlane_iff_arg.mp (cut w)).2]
  have c:Complex.exp Homotopy.center= -1:=Complex.exp_pi_mul_I
  rw [c];ring
theorem chi_flip (p:Region)(z:ℂ):chi p (Chamber.flip z)=starRingEnd ℂ (chi p z):=by
  have e(c:ℝ):pole c (Chamber.flip z)= -starRingEnd ℂ (pole c z):=by unfold pole Chamber.flip bar;simp only [Complex.sinh_neg,Complex.sinh_conj,map_add,map_mul,Complex.conj_ofReal,Complex.conj_I];ring
  unfold chi;rw [e,e,neg_div_neg_eq,map_div₀]
theorem log_flip {p:Region}{z:ℂ}(w:window p z):logChi p (Chamber.flip z)=bar (logChi p z)-period:=by
  have e:(-starRingEnd ℂ (chi p z))=starRingEnd ℂ (-chi p z):=by simp
  simp only [logChi,chi_flip,e,Complex.log_conj _ (Complex.mem_slitPlane_iff_arg.mp (cut w)).1,bar,map_sub,Homotopy.center,period,map_mul,Complex.conj_ofReal,Complex.conj_I];ring
theorem log_deriv {p:Region}{z:ℂ}(w:window p z):HasDerivAt (logChi p) (coeff p z) z:=by
  obtain ⟨u,d⟩:=good w
  have g(c:ℝ):HasDerivAt (pole c) (Complex.cosh z) z:=(Complex.hasDerivAt_sinh z).add_const _
  have f:=((g (b p)).div (g (-a p)) d).neg
  have J:HasDerivAt (fun x=> -chi p x) (-((Complex.cosh z*pole (-a p) z-pole (b p) z*Complex.cosh z)/pole (-a p) z^2)) z:=f
  apply ((J.clog (cut w)).sub_const Homotopy.center).congr_deriv
  unfold coeff chi;field_simp [u,d] <;>ring
set_option maxHeartbeats 1600000 in
attribute [local irreducible] chi in
attribute [local fun_prop] Complex.contDiffAt_log in
theorem smooth_log {p:Region}{z:ℂ}(w:window p z):ContDiffAt ℂ 1 (logChi p) z:=by
  obtain ⟨_,d⟩:=good w
  have c:ContDiffAt ℂ 1 (fun t=> -chi p t) z:=by unfold chi;apply ContDiffAt.neg;apply ContDiffAt.div _ _ d <;>unfold pole <;>fun_prop
  have C:ContDiffAt ℂ 1 (fun t=>Complex.log (-chi p t)) z:=ContDiffAt.comp (g:=Complex.log) (f:=fun t=> -chi p t) z (Complex.contDiffAt_log (cut w)) c
  exact C.sub contDiffAt_const
theorem cont_coeff {p:Region}{z:ℂ}(w:window p z):ContinuousAt (coeff p) z:=by
  obtain ⟨u,d⟩:=good w
  unfold coeff;apply ContinuousAt.sub <;>first | exact Complex.continuous_cosh.continuousAt.div (by unfold pole;fun_prop) u | exact Complex.continuous_cosh.continuousAt.div (by unfold pole;fun_prop) d
theorem in_line {p:Region}{x y:ℂ}(hx:window p x)(hy:window p y){t:ℝ}(ht:t∈Icc 0 1):window p (Chamber.line x y t):=by
  have e: -(Chamber.line x y t).im=(1-t)*(-x.im)+t*(-y.im):=by simp [Chamber.line,Complex.mul_im];ring
  unfold window;rw [e];apply (convex_Ioo (lower p) (upper p)) hx hy (sub_nonneg.mpr ht.2) ht.1 (by ring)
def av (p:Region)(x y:ℂ):ℂ:=∫t in (0:ℝ)..1,coeff p (Chamber.line x y t)
attribute [local irreducible] logChi coeff in
theorem secant {p:Region}{x y:ℂ}(hx:window p x)(hy:window p y):
    logChi p y-logChi p x=av p x y*(y-x) ∧ 0< -(av p x y).im:=by
  let g:=fun t:ℝ=>coeff p (Chamber.line x y t)
  have ct:Continuous (Chamber.line x y):=by unfold Chamber.line;fun_prop
  have C:ContinuousOn g (Icc (0:ℝ) 1):=fun t h=>((cont_coeff (in_line hx hy h)).comp ct.continuousAt).continuousWithinAt
  have gi:IntervalIntegrable g volume 0 1:=by apply ContinuousOn.intervalIntegrable;simpa only [uIcc_of_le (show (0:ℝ)≤1 by norm_num)] using C
  have n(t:ℝ)(h:t∈Icc 0 1):0< -(g t).im:=dissipative (in_line hx hy h)
  constructor
  · have D(t:ℝ)(h:t∈uIcc 0 1):HasDerivAt (fun r:ℝ=>logChi p (Chamber.line x y r)) (g t*(y-x)) t:=by
      rw [uIcc_of_le (by norm_num)] at h
      have v:HasDerivAt (fun s:ℂ=>x+s*(y-x)) (y-x) (t:ℂ):=by simpa using ((hasDerivAt_id' (t:ℂ)).mul_const (y-x)).const_add x
      have u:HasDerivAt (logChi p) (g t) (x+(t:ℂ)*(y-x)):=log_deriv (in_line hx hy h)
      exact (u.comp (t:ℂ) v).comp_ofReal
    have eq:=intervalIntegral.integral_eq_sub_of_hasDerivAt D (gi.mul_const (y-x))
    rw [intervalIntegral.integral_mul_const] at eq
    have h0:Chamber.line x y 0=x:=by simp [Chamber.line]
    have h1:Chamber.line x y 1=y:=by simp [Chamber.line]
    rw [h0,h1] at eq;exact eq.symm
  · have P:=intervalIntegral.integral_pos (show (0:ℝ)<1 by norm_num) ((Complex.continuous_im.comp_continuousOn C).neg)
        (fun r h=>(n r ⟨h.1.le,h.2⟩).le) ⟨0,⟨le_rfl,by norm_num⟩,n 0 ⟨le_rfl,by norm_num⟩⟩
    change 0<∫t in (0:ℝ)..1,-(g t).im at P;rw [intervalIntegral.integral_neg] at P
    have E:(∫r in (0:ℝ)..1,(g r).im)=(∫r in (0:ℝ)..1,g r).im:=intervalIntegral.intervalIntegral_im gi
    rw [E] at P;exact P
#print axioms secant
#print axioms lift_scatter
end AdS4CFT3.Twisted.AlgebraicBethe.Flavor.Independent
