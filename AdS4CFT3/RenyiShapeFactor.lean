import AdS4CFT3.RenyiShapeMaximum
/-! # Normalized integrating factor on the full non-BPS RN exterior
Inverse radius u=1/r turns W/f dr into a nonsingular differential at
infinity. The integrating factor is positive, bounded by one towards
the bolt, and equals one at infinity. -/
noncomputable section
namespace AdS4CFT3.Renyi.Shape.General
open Filter Real Set MeasureTheory
open scoped Topology
structure Exterior(H M Q:ℝ):Prop where
  positive:0<H
  bolt:f M Q H=0
  outside:∀r,H<r→0<f M Q r
  shift:0≤H+M
def F(M Q u:ℝ):=1-u^2-2*M*u^3-Q^2*u^4
def g(M Q u:ℝ):=u*(1+M*u)/F M Q u
def phi(M Q u:ℝ):=exp (-(∫t in 0..u,g M Q t))
lemma reciprocal {H u:ℝ}(hH:0<H)(hu:0<u)(h:u<1/H):H<1/u:=by
  rw [lt_div_iff₀ hH] at h;rw [lt_div_iff₀ hu];linarith [mul_comm H u]
lemma F_eq {u:ℝ}(hu:u≠0)(M Q:ℝ):F M Q u=u^2*f M Q (1/u):=by unfold F f;field_simp [hu] <;> ring
lemma Fpos {H M Q u:ℝ}(e:Exterior H M Q)(h0:0≤u)(hb:u<1/H):0<F M Q u:=by
  rcases eq_or_lt_of_le h0 with rfl|hp
  · simp [F]
  · rw [F_eq hp.ne'];exact mul_pos (sq_pos_of_pos hp) (e.outside _ (reciprocal e.positive hp hb))
lemma gC {H M Q u:ℝ}(e:Exterior H M Q)(h0:0≤u)(hb:u<1/H):ContinuousAt (g M Q) u:=by
  have c:Continuous (F M Q):=by unfold F;fun_prop
  unfold g;fun_prop (disch:=exact (Fpos e h0 hb).ne')
lemma g_nonneg {H M Q u:ℝ}(e:Exterior H M Q)(h0:0≤u)(hb:u<1/H):0≤g M Q u:=by
  rcases eq_or_lt_of_le h0 with rfl|hp
  · simp [g]
  · have p:0<1/u+M:=by linarith [reciprocal e.positive hp hb,e.shift]
    have k:0<1+M*u:=by rw [show 1+M*u=(1/u+M)*u by field_simp [hp.ne']];exact mul_pos p hp
    unfold g;exact (div_pos (mul_pos hp k) (Fpos e hp.le hb)).le
lemma phiPos(M Q u:ℝ):0<phi M Q u:=exp_pos _
lemma phi0(M Q:ℝ):phi M Q 0=1:=by simp [phi]
lemma phi_le {H M Q u:ℝ}(e:Exterior H M Q)(h0:0≤u)(hb:u<1/H):phi M Q u≤1:=by
  apply exp_le_one_iff.mpr;apply neg_nonpos.mpr;apply intervalIntegral.integral_nonneg h0
  intro t ht;exact g_nonneg e ht.1 (ht.2.trans_lt hb)
lemma phiD {H M Q u:ℝ}(e:Exterior H M Q)(h0:0≤u)(hb:u<1/H):HasDerivAt (phi M Q) (-g M Q u*phi M Q u) u:=by
  have c:ContinuousOn (g M Q) (uIcc 0 u):=by
    intro t ht;rw [uIcc_of_le h0] at ht;exact (gC e ht.1 (ht.2.trans_lt hb)).continuousWithinAt
  have gm:Measurable (g M Q):=by unfold g F;fun_prop
  have h:=intervalIntegral.integral_hasDerivAt_right c.intervalIntegrable gm.stronglyMeasurable.stronglyMeasurableAtFilter (gC e h0 hb)
  apply h.neg.exp.congr_deriv;dsimp only [Pi.neg_apply,phi];ring
def Phi(M Q r:ℝ):=phi M Q (1/r)
lemma PhiD {H M Q r:ℝ}(e:Exterior H M Q)(hr:H<r):HasDerivAt (Phi M Q) (W M r/f M Q r*Phi M Q r) r:=by
  have rp:=e.positive.trans hr
  have u:HasDerivAt (fun t:ℝ=>1/t) (-1/r^2) r:=by
    apply ((hasDerivAt_const r (1:ℝ)).fun_div (hasDerivAt_id' r) rp.ne').congr_deriv;ring
  have pu:=one_div_pos.mpr rp
  apply ((phiD e pu.le (one_div_lt_one_div_of_lt e.positive hr)).comp r u).congr_deriv
  unfold g W Phi;rw [F_eq pu.ne'];simp only [one_div_one_div];field_simp [rp.ne',(e.outside r hr).ne'] <;> ring
lemma Phi_uv {H M Q:ℝ}(e:Exterior H M Q):Tendsto (Phi M Q) atTop (𝓝 1):=by
  have i:Tendsto (fun r:ℝ=>1/r) atTop (𝓝 (0:ℝ)):=by simpa [one_div] using (tendsto_inv_atTop_zero (𝕜:=ℝ)) 
  have c:=(phiD e (u:=0) le_rfl (one_div_pos.mpr e.positive)).continuousAt.tendsto.comp i
  change Tendsto (fun r:ℝ=>phi M Q (1/r)) atTop (𝓝 1)
  simpa only [Function.comp_def,phi0] using c
def Z(M Q:ℝ)(y:ℝ→ℝ)(r:ℝ):=Phi M Q r*defect M Q y r
lemma ZD {H M Q r:ℝ}{y:ℝ→ℝ}(e:Exterior H M Q)(m:Dirichlet H M Q y)(hr:H<r):
    HasDerivAt (Z M Q y) ((Q^2-M^2)*Phi M Q r*y r/(r^2*f M Q r)) r:=by
  apply ((PhiD e hr).fun_mul (defectD m hr (e.positive.trans hr) (e.outside _ hr))).congr_deriv;ring
lemma bolt_sequence {H M Q:ℝ}{y:ℝ→ℝ}(e:Exterior H M Q)(m:Dirichlet H M Q y):
    ∃u:ℕ→ℝ,(∀j,H<u j) ∧ Tendsto u atTop (𝓝[>] H) ∧ Tendsto (fun j=>Z M Q y (u j)) atTop (𝓝 0):=by
  obtain ⟨u,hu,hz,small⟩:=Shape.sampling m.d m.ir
  have H0:=e.positive
  have α:=(hasDerivAt_iff_tendsto_slope_left_right.mp (f_deriv M Q H0.ne')).2
  have s:_root_.slope (f M Q) H=fun r=>f M Q r/(r-H):=by funext r;rw [_root_.slope_def_field,e.bolt,sub_zero]
  rw [s] at α
  have z:=hz.mono_right nhdsWithin_le_nhds
  have fl:Tendsto (fun j=>flux M Q y (u j)) atTop (𝓝 0):=by
    have l:=((z.pow 2).mul (α.comp hz)).mul small;rw [mul_zero] at l
    apply l.congr;intro j;dsimp [flux,Function.comp_def];field_simp [(sub_pos.mpr (hu j)).ne'] <;> ring
  have δ:Tendsto (fun j=>defect M Q y (u j)) atTop (𝓝 0):=by
    have h:=fl.sub ((z.add_const M).mul (m.ir.comp hz));simpa only [Function.comp_apply,defect,mul_zero,sub_zero] using h
  have l:Tendsto (fun j=>Z M Q y (u j)) atTop (𝓝 0):=by
    apply squeeze_zero_norm _ (show Tendsto (fun j=>‖defect M Q y (u j)‖) atTop (𝓝 0) by simpa only [norm_zero] using δ.norm)
    intro j;unfold Z Phi;rw [norm_mul,Real.norm_of_nonneg (phiPos _ _ _).le]
    exact mul_le_of_le_one_left (norm_nonneg _) (phi_le e (one_div_pos.mpr (H0.trans (hu j))).le (one_div_lt_one_div_of_lt H0 (hu j)))
  exact ⟨u,hu,hz,l⟩
lemma nonpositive_Z {H M Q r:ℝ}{y:ℝ→ℝ}(e:Exterior H M Q)(m:Dirichlet H M Q y)(ord:Q^2≤M^2)(hr:H<r):Z M Q y r≤0:=by
  have anti:AntitoneOn (Z M Q y) (Ioi H):=by
    apply antitoneOn_of_deriv_nonpos (convex_Ioi H)
    · intro t ht;exact (ZD e m ht).continuousAt.continuousWithinAt
    · intro t ht;rw [interior_Ioi] at ht;exact (ZD e m ht).differentiableAt.differentiableWithinAt
    · intro t ht;rw [interior_Ioi] at ht;rw [(ZD e m ht).deriv]
      have y0:=nonnegative e.positive e.outside m ht
      exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ord) (phiPos _ _ _).le) y0) (mul_nonneg (sq_nonneg _) (e.outside _ ht).le)
  obtain ⟨u,hu,hz,l⟩:=bolt_sequence e m
  have z:=hz.mono_right nhdsWithin_le_nhds
  apply le_of_tendsto_of_tendsto (f:=fun _:ℕ=>Z M Q y r) (g:=fun j=>Z M Q y (u j)) tendsto_const_nhds l
  filter_upwards [z.eventually (Iio_mem_nhds hr)] with j hj using anti (hu j) hr (le_of_lt hj)
end AdS4CFT3.Renyi.Shape.General
