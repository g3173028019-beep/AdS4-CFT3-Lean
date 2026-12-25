import Mathlib

/-!
# Real-axis Weyl monotonicity from the physical imaginary sign

The growing half-plane parameter z, rather than a planar
momentum or a prescribed probe mass, is the analytic
parameter. The upper imaginary side of the positive real
axis has strictly negative imaginary scalar response by
the coupled physical Wronskian. Wherever a real analytic
Weyl response is finite, this sign forces it to decrease
along the real growth axis.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar
open Set Filter Complex
open scoped Topology

theorem complex_imaginary_line_derivative {f:ℂ→ℂ} {a:ℝ} {d:ℂ}
    (h:HasDerivAt f d (a:ℂ)):
    HasDerivAt (fun t:ℝ=>(f ((a:ℂ)+Complex.I*(t:ℂ))).im) d.re 0:=by
  let F:=fun t:ℂ=>(a:ℂ)+Complex.I*t
  let G:=fun t:ℂ=>-Complex.I*f (F t)
  have A:HasDerivAt F Complex.I 0:=by
    simpa only [one_mul,mul_one] using ((hasDerivAt_id' (0:ℂ)).const_mul Complex.I).const_add (a:ℂ)
  have H:HasDerivAt f d (F 0):=by simpa [F] using h
  have D:HasDerivAt G d 0:=by
    have j:HasDerivAt G (-Complex.I*(d*Complex.I)) 0:=(H.comp (0:ℂ) A).const_mul (-Complex.I)
    have e: -Complex.I*(d*Complex.I)=d:=by
      calc _= -(d*(Complex.I*Complex.I)):=by ring
        _=_:=by simp [Complex.I_mul_I]
    rwa [e] at j
  have E:=D.real_of_complex (z:=0)
  simpa only [G,F,Complex.mul_re,Complex.neg_re,Complex.neg_im,Complex.I_re,Complex.I_im,
    neg_zero,zero_mul,one_mul,zero_sub,neg_neg,sub_neg_eq_add,neg_mul,mul_one,zero_add] using E

theorem real_weyl_derivative_nonpos {f:ℂ→ℂ} {a:ℝ} {d:ℂ}
    (h:HasDerivAt f d (a:ℂ)) (H:(f (a:ℂ)).im=0)
    (sign:∀ᶠ t:ℝ in 𝓝[>] (0:ℝ),(f ((a:ℂ)+Complex.I*(t:ℂ))).im≤0):
    d.re≤0:=by
  have J:=complex_imaginary_line_derivative h
  have L:=J.tendsto_slope_zero_right
  apply le_of_tendsto L
  filter_upwards [self_mem_nhdsWithin,sign] with t tp s
  change 0<t at tp
  simp only [zero_add,Complex.ofReal_zero,mul_zero,add_zero,H,sub_zero,smul_eq_mul]
  exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr tp.le) s

theorem real_weyl_antitone {f:ℂ→ℂ} {a b:ℝ}
    (A:∀r∈Ioo a b,AnalyticAt ℂ f (r:ℂ))
    (H:∀r∈Ioo a b,(f (r:ℂ)).im=0)
    (sign:∀r∈Ioo a b,∀ᶠ t:ℝ in 𝓝[>] (0:ℝ),(f ((r:ℂ)+Complex.I*(t:ℂ))).im≤0):
    AntitoneOn (fun r:ℝ=>(f (r:ℂ)).re) (Ioo a b):=by
  have D(r:ℝ)(hr:r∈Ioo a b):
      HasDerivAt (fun t:ℝ=>(f (t:ℂ)).re) (deriv f (r:ℂ)).re r:=
    (A r hr).differentiableAt.hasDerivAt.real_of_complex
  apply antitoneOn_of_deriv_nonpos (convex_Ioo a b)
  · intro r hr;exact (D r hr).continuousAt.continuousWithinAt
  · intro r hr;rw [interior_Ioo] at hr
    exact (D r hr).differentiableAt.differentiableWithinAt
  · intro r hr;rw [interior_Ioo] at hr
    rw [(D r hr).deriv]
    exact real_weyl_derivative_nonpos (A r hr).differentiableAt.hasDerivAt (H r hr) (sign r hr)

/-- Upper-side strict sign rules out a constant real interval.
Hence an analytic finite response is strictly decreasing,
even without proving a pointwise strict derivative bound. -/
theorem real_weyl_strict_antitone {f:ℂ→ℂ} {a b:ℝ}
    (A:∀r∈Ioo a b,AnalyticAt ℂ f (r:ℂ))
    (H:∀r∈Ioo a b,(f (r:ℂ)).im=0)
    (sign:∀r∈Ioo a b,∀ᶠ t:ℝ in 𝓝[>] (0:ℝ),(f ((r:ℂ)+Complex.I*(t:ℂ))).im<0):
    StrictAntiOn (fun r:ℝ=>(f (r:ℂ)).re) (Ioo a b):=by
  have mono:=real_weyl_antitone A H (fun r hr=>(sign r hr).mono fun _ h=>h.le)
  intro x hx y hy hxy
  by_contra! bad
  have eq:(f (x:ℂ)).re=(f (y:ℂ)).re:=le_antisymm bad (mono hx hy hxy.le)
  let m:ℝ:=(x+y)/2
  have xm:x < m:=by dsimp [m];linarith
  have my:m < y:=by dsimp [m];linarith
  have hm:m∈Ioo a b:=⟨hx.1.trans xm,my.trans hy.2⟩
  have plateau:∀r∈Ioo x y,f (r:ℂ)=f (m:ℂ):=by
    intro r hr
    have h:r∈Ioo a b:=⟨hx.1.trans hr.1,hr.2.trans hy.2⟩
    have R:(f (r:ℂ)).re=(f (x:ℂ)).re:=le_antisymm (mono hx h hr.1.le)
      (by rw [eq];exact mono h hy hr.2.le)
    have M:(f (m:ℂ)).re=(f (x:ℂ)).re:=le_antisymm (mono hx hm xm.le)
      (by rw [eq];exact mono hm hy my.le)
    apply Complex.ext
    · exact R.trans M.symm
    · rw [H r h,H m hm]
  have T:Tendsto (fun r:ℝ=>(r:ℂ)) (𝓝[>]m) (𝓝[≠](m:ℂ)):=by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨(Complex.continuous_ofReal.tendsto m).mono_left nhdsWithin_le_nhds,?_⟩
    filter_upwards [self_mem_nhdsWithin] with r hr
    change (r:ℂ)≠(m:ℂ)
    intro e
    have t:=congrArg Complex.re e
    simp only [Complex.ofReal_re] at t
    exact (ne_of_gt hr) t
  have E:∀ᶠ r:ℝ in 𝓝[>]m,f (r:ℂ)=f (m:ℂ):=by
    filter_upwards [Ioo_mem_nhdsGT my] with r h
    exact plateau r ⟨xm.trans h.1,h.2⟩
  have freq:∃ᶠ z in 𝓝[≠](m:ℂ),f z=f (m:ℂ):=by
    by_contra! hn
    obtain ⟨r,e,n⟩:=(E.and (T.eventually hn)).exists
    exact n e
  have eqC:f=ᶠ[𝓝 (m:ℂ)] fun _=>f (m:ℂ):=
    ((A m hm).frequently_eq_iff_eventually_eq analyticAt_const).mp freq
  have path:Tendsto (fun t:ℝ=>(m:ℂ)+Complex.I*(t:ℂ)) (𝓝[>] (0:ℝ)) (𝓝 (m:ℂ)):=by
    have C:Continuous (fun t:ℝ=>(m:ℂ)+Complex.I*(t:ℂ)):=by fun_prop
    simpa using (C.tendsto 0).mono_left nhdsWithin_le_nhds
  obtain ⟨t,e,h⟩:=((path.eventually eqC).and (sign m hm)).exists
  rw [e,H m hm] at h
  exact (lt_irrefl _ h)

theorem at_most_one_Weyl_Robin_root {f:ℂ→ℂ} {a b κ:ℝ}
    (M:StrictAntiOn (fun r:ℝ=>(f (r:ℂ)).re) (Ioo a b)):
    ∀x∈Ioo a b,∀y∈Ioo a b,(f (x:ℂ)).re=κ→(f (y:ℂ)).re=κ→x=y:=by
  intro x hx y hy X Y
  by_contra h
  rcases lt_or_gt_of_ne h with e|e
  · have m:=M hx hy e
    change (f (y:ℂ)).re<(f (x:ℂ)).re at m
    rw [X,Y] at m;exact lt_irrefl _ m
  · have m:=M hy hx e
    change (f (x:ℂ)).re<(f (y:ℂ)).re at m
    rw [X,Y] at m;exact lt_irrefl _ m

#print axioms real_weyl_derivative_nonpos
#print axioms real_weyl_strict_antitone
end AdS4CFT3.Scalar.Thermal.Polar
