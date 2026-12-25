import AdS4CFT3.ThermalHairHomogeneousStaticForcedDifferential

/-!
# Completeness of the forced static regular Volterra class

Conversely, a genuine exterior solution of (p h')'=U h+Q
with finite horizon scalar value and zero horizon momentum
satisfies the actual twice-integrated forced Volterra
equation. Compare its moment with the two checked inner
primitives: their difference has zero derivative and zero
regular horizon limit. A second application recovers the
field with its specified scalar seed. Consequently the
constructed global forced family is unique not merely
within a chosen Picard implementation, but among every
regular solution of the true static differential equation.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Homogeneous
open Set Filter MeasureTheory Jost
open scoped Topology Interval

theorem zero_derivative_zero_tip_on_slab {R b:ℝ} (rb:R<b)
    {f:ℝ→ℂ} (D:∀r∈Ioo R b,HasDerivAt f 0 r)
    (tip:Tendsto f (𝓝[>]R) (𝓝 0)):
    ∀r∈Ioo R b,f r=0:=by
  obtain ⟨c,C⟩:=isOpen_Ioo.exists_is_const_of_deriv_eq_zero isPreconnected_Ioo
    (fun r hr=>(D r hr).differentiableAt.differentiableWithinAt) (fun r hr=>(D r hr).deriv)
  have L:Tendsto f (𝓝[>]R) (𝓝 c):=
    tendsto_const_nhds.congr' (by filter_upwards [Ioo_mem_nhdsGT rb] with r hr;exact (C r hr).symm)
  intro r hr
  exact (C r hr).trans (tendsto_nhds_unique L tip)

theorem forced_static_momentum_equals_primitives
    {R b c M c' M':ℝ} {U Q:ℝ→ℂ} {p:ℝ→ℝ} {h:ℝ→ℂ}
    (A:Jost.Patch R b c M (fun _=>1) U p)
    (B:Jost.Patch R b c' M' (fun _=>1) Q p)
    (H:ForcedStaticDifferential R U Q p h) (hc:Continuous h)
    (tip:Tendsto (Jost.momentum p h) (𝓝[>]R) (𝓝 0)):
    ∀r∈Ioo R b,Jost.momentum p h r=Jost.inner R b (fun _=>1) U h r+
      Jost.inner R b (fun _=>1) Q (fun _=>1) r:=by
  let m:=fun r=>Jost.inner R b (fun _=>1) U h r+Jost.inner R b (fun _=>1) Q (fun _=>1) r
  let f:=fun r=>Jost.momentum p h r-m r
  have D(r:ℝ)(hr:r∈Ioo R b):HasDerivAt f 0 r:=by
    have j:HasDerivAt m (U r*h r+Q r) r:=by
      simpa only [one_mul,mul_one] using (A.inner_jet hc hr).fun_add (B.inner_jet (h:=fun _=>1) continuous_const hr)
    simpa only [f,sub_self] using (H.momentum r hr.1).fun_sub j
  have C:Continuous m:=(A.inner_continuous hc).add (B.inner_continuous (h:=fun _=>1) continuous_const)
  have m0:m R=0:=by simp [m,Jost.inner]
  have L:Tendsto m (𝓝[>]R) (𝓝 0):=m0 ▸ C.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have f0:Tendsto f (𝓝[>]R) (𝓝 0):=by simpa only [f,sub_zero] using tip.sub L
  intro r hr
  exact sub_eq_zero.mp (zero_derivative_zero_tip_on_slab A.width D f0 r hr)

theorem forced_static_field_equals_primitives
    {R b c M c' M':ℝ} {U Q:ℝ→ℂ} {p:ℝ→ℝ} {h:ℝ→ℂ} {a:ℂ}
    (A:Jost.Patch R b c M (fun _=>1) U p)
    (B:Jost.Patch R b c' M' (fun _=>1) Q p)
    (H:ForcedStaticDifferential R U Q p h) (hc:Continuous h) (ha:h R=a)
    (tip:Tendsto (Jost.momentum p h) (𝓝[>]R) (𝓝 0)):
    ∀r∈Ioo R b,h r=a+Jost.integral R b (fun _=>1) U p h r+
      Jost.integral R b (fun _=>1) Q p (fun _=>1) r:=by
  let g:=fun r=>a+Jost.integral R b (fun _=>1) U p h r+
    Jost.integral R b (fun _=>1) Q p (fun _=>1) r
  let f:=fun r=>h r-g r
  have D(r:ℝ)(hr:r∈Ioo R b):HasDerivAt f 0 r:=by
    have M:=forced_static_momentum_equals_primitives A B H hc tip r hr
    have pn:(p r:ℂ)≠0:=Complex.ofReal_ne_zero.mpr (A.positive ⟨hr.1,hr.2.le⟩).ne'
    have eq:deriv h r=(Jost.inner R b (fun _=>1) U h r+Jost.inner R b (fun _=>1) Q (fun _=>1) r)/(p r:ℂ):=by
      unfold Jost.momentum at M
      exact (eq_div_iff pn).mpr (by rw [mul_comm];exact M)
    have E:=((A.integral_jet hc hr).const_add a).fun_add
      (B.integral_jet (h:=fun _=>1) continuous_const hr)
    have j:HasDerivAt g (deriv h r) r:=by
      apply E.congr_deriv
      rw [eq]
      simp only [one_mul]
      ring
    simpa only [f,sub_self] using ((H.field r hr.1).hasDerivAt).fun_sub j
  have G:Continuous g:=(continuous_const.add (A.primitive_continuous hc)).add
    (B.primitive_continuous (h:=fun _=>1) continuous_const)
  have gR:g R=a:=by simp [g,Jost.integral]
  have h0:Tendsto h (𝓝[>]R) (𝓝 a):=ha ▸ hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have g0:Tendsto g (𝓝[>]R) (𝓝 a):=gR ▸ G.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have f0:Tendsto f (𝓝[>]R) (𝓝 0):=by simpa only [f,sub_self] using h0.sub g0
  intro r hr
  exact sub_eq_zero.mp (zero_derivative_zero_tip_on_slab A.width D f0 r hr)

theorem forced_static_complete_volterra
    {R:ℝ} {U Q:ℝ→ℂ} {p:ℝ→ℝ} {a:ℂ} {h:ℝ→ℂ}
    (A:Jost.Admissible R (fun _=>1) U p) (B:Jost.Admissible R (fun _=>1) Q p)
    (H:ForcedStaticDifferential R U Q p h) (hc:Continuous h) (ha:h R=a)
    (tip:Tendsto (Jost.momentum p h) (𝓝[>]R) (𝓝 0)):
    ForcedStaticVolterraSeed R U Q p a h:=by
  refine ⟨hc,ha,?_⟩
  intro b rb r hr
  rcases hr.1.eq_or_lt with e|r0
  · subst r;simpa [Jost.integral] using ha
  · have bt:R<b+1:=rb.trans (lt_add_one _)
    obtain ⟨_,_,C⟩:=A (b+1) bt
    obtain ⟨_,_,D⟩:=B (b+1) bt
    have E:=forced_static_field_equals_primitives C D H hc ha tip r ⟨r0,hr.2.trans_lt (lt_add_one _)⟩
    rw [←Jost.integral_agrees (lt_add_one b).le hr,←Jost.integral_agrees (lt_add_one b).le hr] at E
    exact E

#print axioms forced_static_complete_volterra
end AdS4CFT3.Scalar.Thermal.Homogeneous
