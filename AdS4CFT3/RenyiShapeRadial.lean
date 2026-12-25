import AdS4CFT3.RenyiShapeBPS
/-! # True BPS replica shape ODE and regularity of the normalized mode -/
noncomputable section
namespace AdS4CFT3.Renyi.Shape
open Real Filter Set
open scoped Topology
lemma exteriorG {H r:ℝ}(hH:1/2<H)(hr:H<r):0<G H r:=Renyi.exterior hH hr
lemma inv_range {H r:ℝ}(hH:1/2<H)(hr:H<r):0<1/r ∧ 1/r<1/H:=by
  have p:0<H:=by linarith
  exact ⟨one_div_pos.mpr (p.trans hr),one_div_lt_one_div_of_lt p hr⟩
lemma D_radial {H r:ℝ}(hH:1/2<H)(hr:H<r):G H r=r^2*D (m H) (1/r):=by
  have p:0<r:=by linarith
  unfold G D f;field_simp [p.ne'] <;> ring
theorem radialD {H r:ℝ}(hH:1/2<H)(hr:H<r):
    HasDerivAt (radial H) (W (m H) r/G H r*radial H r) r:=by
  have p:0<r:=by linarith
  have iv:=inv_range hH hr
  have hz:=near_pos hH iv.1.le iv.2
  have h:= (VD hH iv.1.le iv.2).comp r ((hasDerivAt_const r (1:ℝ)).fun_div (hasDerivAt_id' r) p.ne')
  apply h.congr_deriv;unfold radial logU W;rw [D_radial hH hr];field_simp [p.ne',hz.ne'] <;> ring
lemma positive {H r:ℝ}(hH:1/2<H)(hr:H<r):0<radial H r:=Vpos hH (inv_range hH hr).2
lemma normalized {H:ℝ}(hH:1/2<H):Tendsto (radial H) atTop (𝓝 1):=by
  have p:0<H:=by linarith
  have ce:ContinuousAt (V H) 0:=(VD hH le_rfl (one_div_pos.mpr p)).continuousAt
  have hi:Tendsto (fun r:ℝ=>1/r) atTop (𝓝 0):=by simpa [one_div] using (tendsto_inv_atTop_zero (𝕜:=ℝ))
  have h:=ce.tendsto.comp hi;rw [Vzero] at h;exact h
def Flux(H:ℝ)(v:ℝ→ℝ)(r:ℝ):=r^2*G H r*deriv v r
lemma actual_flux {H r:ℝ}(hH:1/2<H)(hr:H<r):
    Flux H (radial H) r=(r+m H)*radial H r:=by
  rw [Flux,(radialD hH hr).deriv];unfold W
  field_simp [(exteriorG hH hr).ne',show r≠0 by linarith] <;> ring
theorem shape_ODE {H r:ℝ}(hH:1/2<H)(hr:H<r):
    HasDerivAt (Flux H (radial H)) (r^2/G H r*radial H r) r:=by
  have e:Flux H (radial H)=ᶠ[𝓝 r] (fun s=>(s+m H)*radial H s):=(eventually_gt_nhds hr).mono (fun _ hu=>actual_flux hH hu)
  apply ((((hasDerivAt_id' r).add_const (m H)).fun_mul (radialD hH hr)).congr_of_eventuallyEq e).congr_deriv
  have h:=factorizable (m H) (show 0<r by linarith)
  change G H r+r^2*W (m H) r^2=r^2 at h
  have e:r+m H=r^2*W (m H) r:=by unfold W;field_simp [show r≠0 by linarith]
  calc _=(G H r+(r+m H)*W (m H) r)/G H r*radial H r:=by field_simp [(exteriorG hH hr).ne'] <;> ring
       _=_:=by rw [e,show G H r+r^2*W (m H) r*W (m H) r=r^2 by linear_combination h]
lemma horizon {H:ℝ}(hH:1/2<H):
    Tendsto (fun r=>radial H r/(r-H)^(exponent H)) (𝓝[>] H)
      (𝓝 ((1/H)^(exponent H)*exp (primitive H (1/H)))):=by
  have hp:0<H:=by linarith
  have ci:Tendsto (fun r:ℝ=>1/r) (𝓝[>] H) (𝓝 (1/H)):=((continuousAt_const.div continuousAt_id hp.ne').tendsto).mono_left nhdsWithin_le_nhds
  have cc:ContinuousAt (fun u=>exp (primitive H u)) (1/H):=Real.continuous_exp.continuousAt.comp (primD hH (one_div_pos.mpr hp).le le_rfl).continuousAt
  have K:= (ci.rpow_const (p:=exponent H) (Or.inl (one_div_pos.mpr hp).ne')).mul (cc.tendsto.comp ci)
  apply K.congr';filter_upwards [self_mem_nhdsWithin] with r hr
  change H<r at hr
  have p:=hp.trans hr
  unfold radial V
  rw [show 1-H*(1/r)=(r-H)*(1/r) by field_simp [p.ne'] <;> ring,Real.mul_rpow (sub_pos.mpr hr).le (one_div_pos.mpr p).le]
  dsimp only [Function.comp_apply]
  field_simp [(rpow_pos_of_pos (sub_pos.mpr hr) (exponent H)).ne'] <;> ring
lemma vanishes {H:ℝ}(hH:1/2<H):Tendsto (radial H) (𝓝[>] H) (𝓝 0):=by
  have pos:=exp_pos' hH
  have e:Tendsto (fun r:ℝ=>(r-H)^(exponent H)) (𝓝[>] H) (𝓝 0):=by
    have h:ContinuousAt (fun r:ℝ=>(r-H)^(exponent H)) H:=(continuousAt_id.sub continuousAt_const).rpow_const (Or.inr pos.le)
    simpa [zero_rpow pos.ne'] using h.tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi H))
  have h:=(horizon hH).mul e;rw [mul_zero] at h
  apply h.congr';filter_upwards [self_mem_nhdsWithin] with r hr
  exact div_mul_cancel₀ _ (rpow_pos_of_pos (sub_pos.mpr hr) _).ne'
lemma flux_vanishes {H:ℝ}(hH:1/2<H):Tendsto (Flux H (radial H)) (𝓝[>] H) (𝓝 0):=by
  have a:Tendsto (fun r:ℝ=>r+m H) (𝓝[>] H) (𝓝 (H+m H)):=(continuousAt_id.add continuousAt_const).tendsto.mono_left nhdsWithin_le_nhds
  have h:=a.mul (vanishes hH);rw [mul_zero] at h
  apply h.congr';filter_upwards [self_mem_nhdsWithin] with r hr using (actual_flux hH hr).symm
end AdS4CFT3.Renyi.Shape
