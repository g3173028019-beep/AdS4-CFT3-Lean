import AdS4CFT3.RenyiShapeFactor
/-! # Exact finite-cutoff sum rule for the non-BPS displacement discrepancy
Normalize the integrating factor at the conformal boundary. The driving
term in inverse radius is u² ΦY/F, regular at u=0. The boundary response
constant is thereby proved to exist, not assumed as a flux datum. -/
noncomputable section
namespace AdS4CFT3.Renyi.Shape.General
open Filter Real Set MeasureTheory
open scoped Topology
def Y(y:ℝ→ℝ)(u:ℝ):=if 0<u then y (1/u) else 1
def kernel(M Q:ℝ)(y:ℝ→ℝ)(u:ℝ):=u^2*phi M Q u*Y y u/F M Q u
def primitive(M Q:ℝ)(y:ℝ→ℝ)(u:ℝ):=∫s in 0..u,kernel M Q y s
lemma Y0(y:ℝ→ℝ):Y y 0=1:=by simp [Y]
lemma Yp(y:ℝ→ℝ){u:ℝ}(hu:0<u):Y y u=y (1/u):=if_pos hu
lemma Y0C {H M Q:ℝ}{y:ℝ→ℝ}(m:Dirichlet H M Q y):ContinuousAt (Y y) 0:=by
  apply continuousAt_iff_continuous_left'_right'.2;constructor
  · unfold ContinuousWithinAt;rw [Y0];apply tendsto_const_nhds.congr'
    filter_upwards [self_mem_nhdsWithin] with t ht;exact (if_neg (not_lt.mpr (le_of_lt ht)) : Y y t=1).symm
  · unfold ContinuousWithinAt;rw [Y0]
    have i:Tendsto (fun t:ℝ=>1/t) (𝓝[>] 0) atTop:=by simpa [one_div] using (tendsto_inv_nhdsGT_zero (𝕜:=ℝ))
    apply (m.uv.comp i).congr';filter_upwards [self_mem_nhdsWithin] with t ht using (Yp y ht).symm
lemma YC {H M Q u:ℝ}{y:ℝ→ℝ}(e:Exterior H M Q)(m:Dirichlet H M Q y)(h0:0≤u)(hb:u<1/H):ContinuousAt (Y y) u:=by
  rcases eq_or_lt_of_le h0 with rfl|hp
  · exact Y0C m
  · have c:ContinuousAt (fun t:ℝ=>1/t) u:=continuousAt_const.div continuousAt_id hp.ne'
    apply ((m.d _ (reciprocal e.positive hp hb)).continuousAt.comp c).congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds hp] with t ht using Yp y ht
lemma kernelC {H M Q u:ℝ}{y:ℝ→ℝ}(e:Exterior H M Q)(m:Dirichlet H M Q y)(h0:0≤u)(hb:u<1/H):ContinuousAt (kernel M Q y) u:=by
  have c:=YC e m h0 hb
  have p:=(phiD e h0 hb).continuousAt
  have d:Continuous (F M Q):=by unfold F;fun_prop
  unfold kernel;fun_prop (disch:=exact (Fpos e h0 hb).ne')
lemma kernelI {H M Q u:ℝ}{y:ℝ→ℝ}(e:Exterior H M Q)(m:Dirichlet H M Q y)(h0:0≤u)(hb:u<1/H):IntervalIntegrable (kernel M Q y) volume 0 u:=by
  apply ContinuousOn.intervalIntegrable;intro t ht;rw [uIcc_of_le h0] at ht
  exact (kernelC e m ht.1 (ht.2.trans_lt hb)).continuousWithinAt
lemma primitiveD {H M Q u:ℝ}{y:ℝ→ℝ}(e:Exterior H M Q)(m:Dirichlet H M Q y)(hu:0<u)(hb:u<1/H):
    HasDerivAt (primitive M Q y) (kernel M Q y u) u:=by
  have loc:=ContinuousAt.stronglyMeasurableAtFilter (μ:=volume) isOpen_Ioo
    (fun t (ht:t∈Ioo 0 (1/H))=>kernelC e m ht.1.le ht.2) u ⟨hu,hb⟩
  exact intervalIntegral.integral_hasDerivAt_right (kernelI e m hu.le hb) loc (kernelC e m hu.le hb)
lemma primitiveUV {H M Q:ℝ}{y:ℝ→ℝ}(e:Exterior H M Q)(m:Dirichlet H M Q y):
    Tendsto (fun r=>primitive M Q y (1/r)) atTop (𝓝 0):=by
  let s:=1/H/2
  have k:=one_div_pos.mpr e.positive
  have a:0<s:=half_pos k
  have b:s<1/H:=half_lt_self k
  have c:=intervalIntegral.continuousOn_primitive_interval' (kernelI e m a.le b) (left_mem_uIcc (a:=0) (b:=s)) 0 left_mem_uIcc
  have u:Tendsto (fun r:ℝ=>1/r) atTop (𝓝 (0:ℝ)):=by simpa [one_div] using (tendsto_inv_atTop_zero (𝕜:=ℝ))
  have t:Tendsto (fun r:ℝ=>1/r) atTop (𝓝[uIcc 0 s] 0):=by
    apply tendsto_nhdsWithin_iff.mpr;refine ⟨u,?_⟩
    filter_upwards [eventually_gt_atTop (0:ℝ),u.eventually (Iio_mem_nhds a)] with r hr hs
    rw [uIcc_of_le a.le];exact ⟨(one_div_pos.mpr hr).le,le_of_lt hs⟩
  simpa only [intervalIntegral.integral_same,Function.comp_def,primitive] using c.tendsto.comp t
lemma primitive_radial {H M Q r:ℝ}{y:ℝ→ℝ}(e:Exterior H M Q)(m:Dirichlet H M Q y)(hr:H<r):
    HasDerivAt (fun t=>primitive M Q y (1/t)) (-(Phi M Q r*y r/(r^2*f M Q r))) r:=by
  have h:=e.positive.trans hr
  have u:=one_div_pos.mpr h
  have d:HasDerivAt (fun t:ℝ=>1/t) (-1/r^2) r:=by apply ((hasDerivAt_const r (1:ℝ)).fun_div (hasDerivAt_id' r) h.ne').congr_deriv;ring
  apply ((primitiveD e m u (one_div_lt_one_div_of_lt e.positive hr)).comp r d).congr_deriv
  unfold kernel Phi;rw [F_eq u.ne',Yp y u,one_div_one_div];field_simp [h.ne',(e.outside _ hr).ne'] <;> ring
theorem sum_rule {H M Q:ℝ}{y:ℝ→ℝ}(e:Exterior H M Q)(m:Dirichlet H M Q y):
    ∃d:ℝ,(∀r,H<r→Z M Q y r=d+(M^2-Q^2)*primitive M Q y (1/r)) ∧
          Tendsto (Z M Q y) atTop (𝓝 d) ∧ Tendsto (defect M Q y) atTop (𝓝 d):=by
  obtain ⟨d,id⟩:=Shape.const_on (H:=H) (F:=fun r=>Z M Q y r-(M^2-Q^2)*primitive M Q y (1/r))
    (fun r hr=>by apply ((ZD e m hr).fun_sub ((primitive_radial e m hr).const_mul (M^2-Q^2))).congr_deriv;ring)
  have eq(r:ℝ)(hr:H<r):Z M Q y r=d+(M^2-Q^2)*primitive M Q y (1/r):=by simpa [sub_eq_iff_eq_add] using id r hr
  have l:Tendsto (Z M Q y) atTop (𝓝 d):=by
    have h:=(primitiveUV e m).const_mul (M^2-Q^2);rw [mul_zero] at h
    have b:=h.const_add d;rw [add_zero] at b
    apply b.congr';filter_upwards [eventually_gt_atTop H] with r hr using (eq r hr).symm
  refine ⟨d,eq,l,?_⟩
  have v:=l.div (Phi_uv e) one_ne_zero;rw [div_one] at v
  apply v.congr;intro r;change (Phi M Q r*defect M Q y r)/Phi M Q r=defect M Q y r
  exact mul_div_cancel_left₀ _ (phiPos M Q (1/r)).ne'
theorem strict_uv {H M Q:ℝ}{y:ℝ→ℝ}(e:Exterior H M Q)(m:Dirichlet H M Q y)(ord:Q^2<M^2)
    {d:ℝ}(lim:Tendsto (Z M Q y) atTop (𝓝 d)):d<0:=by
  obtain ⟨B,hB⟩:=eventually_atTop.mp (m.uv (Ioi_mem_nhds (zero_lt_one:0<(1:ℝ))))
  let R:=max B H
  have er(t:ℝ)(ht:R<t):H<t:=(le_max_right B H).trans_lt ht
  have sy(t:ℝ)(ht:R<t):0<y t:=hB t ((le_max_left B H).trans ht.le)
  have anti:StrictAntiOn (Z M Q y) (Ioi R):=by
    apply strictAntiOn_of_deriv_neg (convex_Ioi R)
    · intro t ht;exact (ZD e m (er t ht)).continuousAt.continuousWithinAt
    · intro t ht;rw [interior_Ioi] at ht;rw [(ZD e m (er t ht)).deriv]
      exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (sub_neg.mpr ord) (phiPos ..)) (sy t ht))
        (mul_pos (sq_pos_of_pos (e.positive.trans (er t ht))) (e.outside _ (er t ht)))
  have a:R<R+1:=by linarith
  have b:R+1<R+2:=by linarith
  have zr:=nonpositive_Z e m ord.le (er _ a)
  have lo:=anti a (a.trans b) b
  have hi:d≤Z M Q y (R+2):=by
    apply le_of_tendsto lim;filter_upwards [eventually_gt_atTop (R+2)] with t ht
    exact (anti (a.trans b) ((a.trans b).trans ht) ht).le
  exact hi.trans_lt (lo.trans_le zr)
end AdS4CFT3.Renyi.Shape.General
