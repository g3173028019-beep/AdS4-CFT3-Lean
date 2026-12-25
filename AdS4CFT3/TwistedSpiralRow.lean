import AdS4CFT3.TwistedSpiralIntegral
import AdS4CFT3.TwistedRadialQuadrature
/-! # First subleading correction to each finite complex logarithmic row
Both real projections retain the endpoint factor −h/2 and the complex rotation
of the dilogarithm primitive. No asymptotic Euler--Maclaurin expansion is assumed. -/
noncomputable section
namespace AdS4CFT3.Twisted.RadialBethe
open Complex Filter Set MeasureTheory
open scoped Topology
def pickPart (p:Bool):ℂ→L[ℝ]ℝ:=if p then Complex.reCLM else Complex.imCLM
def pickLog (p:Bool):ℝ→ℝ→ℝ:=if p then realLog else logSlope
theorem part_le (p:Bool)(z:ℂ):|pickPart p z|≤‖z‖:=by
  cases p
  · exact Complex.abs_im_le_norm _
  · exact Complex.abs_re_le_norm _
theorem part_spiral (p:Bool)(θ D w x:ℝ):pickPart p (spiral θ D w x)=pickLog p (θ+w*x) (-D*x):=by
  unfold spiral;rw [wave_node];cases p <;>simp [pickPart,pickLog,realLog,logSlope,Complex.log_re,Complex.log_im]
theorem spiral_slope_norm {D:ℝ}(hD:0<D)(w:ℝ):D≤‖slope D w‖:=by
  simpa only [slope_re,abs_neg,abs_of_pos hD] using Complex.abs_re_le_norm (slope D w)
private theorem tailValue {D:ℝ}(hD:0<D)(ψ w A:ℕ→ℝ)(H:Tendsto A atTop atTop):
    Tendsto (fun N=>spiral (ψ N) D (w N) (A N)) atTop (𝓝 0):=by
  have he:Tendsto (fun N=>Real.exp (-D*A N)) atTop (𝓝 0):=by
    simpa only [Function.comp_def,neg_mul] using Real.tendsto_exp_neg_atTop_nhds_zero.comp (H.const_mul_atTop hD)
  have hz:Tendsto (fun N=>wave (ψ N) D (w N) (A N)) atTop (𝓝 0):=by
    rw [tendsto_zero_iff_norm_tendsto_zero];simpa only [norm_wave] using he
  have h1:Tendsto (fun N=>(1:ℂ)-wave (ψ N) D (w N) (A N)) atTop (𝓝 1):=by simpa using (tendsto_const_nhds (x:=(1:ℂ))).sub hz
  have e:=(Complex.hasDerivAt_log Complex.one_mem_slitPlane).continuousAt.tendsto.comp h1
  simpa only [Complex.log_one,neg_zero,Function.comp_def,spiral] using e.neg
theorem first_row {D κ θ:ℝ}(p:Bool)(hD:0<D)(hc:Real.cos θ<1){ψ h:ℕ→ℝ}{m:ℕ→ℕ}
    (hψ:Tendsto ψ atTop (𝓝 θ))(hh:Tendsto h atTop (𝓝[>] 0))
    (hm:Tendsto (fun N=>(m N:ℝ)*h N) atTop atTop)
    (ht:Tendsto (fun N=>Real.exp (-D*((m N:ℝ)*h N))/h N) atTop (𝓝 0)):
    Tendsto (fun N=>(phaseRow (pickLog p) D κ (ψ N) (h N) (m N)+h N/2*pickLog p (ψ N) 0+
      pickPart p (unitLi (ψ N)/slope D (κ*h N)))/h N) atTop (𝓝 0):=by
  let A:=fun N:ℕ=>(m N:ℝ)*h N
  let w:=fun N:ℕ=>κ*h N
  let f:=fun N:ℕ=>spiral (ψ N) D (w N)
  let P:=pickPart p
  let F:=fun N:ℕ=>fun x:ℝ=>P (f N x)
  have h0:=(tendsto_nhdsWithin_iff.1 hh).1
  have hw:Tendsto w atTop (𝓝 0):=by simpa [w] using h0.const_mul κ
  obtain ⟨c,hc0,hgap⟩:=spiral_gap hD hc hψ hw
  let C:=(D+1)^2/c^2
  have hC:0≤C:=by unfold C;positivity
  have hgood:∀ᶠ N in atTop,0<h N ∧ h N≤1 ∧ |w N|≤1 ∧ ∀x,0≤x→c≤(1-wave (ψ N) D (w N) x).re:=by
    filter_upwards [(tendsto_nhdsWithin_iff.1 hh).2,h0.eventually (Iio_mem_nhds zero_lt_one),
      hw.abs.eventually (Iio_mem_nhds (by simp:|(0:ℝ)|<1)),hgap] with N hp hs hw' hg
    exact ⟨hp,le_of_lt hs,le_of_lt hw',hg⟩
  have Eq:Tendsto (fun N=>endError (F N) (h N) (m N)/h N) atTop (𝓝 0):=by
    apply squeeze_zero_norm' _ (show Tendsto (fun N=>h N*(C/12*(1+1/D))) atTop (𝓝 0) by simpa using h0.mul_const (C/12*(1+1/D)))
    filter_upwards [hgood] with N H
    have h1 x (hx:0≤x):HasDerivAt (F N) (P (spD (ψ N) D (w N) x)) x:=
      P.hasFDerivAt.comp_hasDerivAt x (deriv_spiral (hc0.trans_le (H.2.2.2 x hx)))
    have h2 x (hx:0≤x):HasDerivAt (fun y=>P (spD (ψ N) D (w N) y)) (P (spDD (ψ N) D (w N) x)) x:=
      P.hasFDerivAt.comp_hasDerivAt x (deriv_spD (hc0.trans_le (H.2.2.2 x hx)))
    have v:=exp_trapezoid hD hC H.1 H.2.1 h1 h2
      (fun x hx=>(part_le p _).trans (curvature_bound hD hc0 H.2.2.1 (H.2.2.2 x hx))) (m N)
    rw [Real.norm_eq_abs,abs_div,abs_of_pos H.1,div_le_iff₀ H.1];exact v.trans_eq (by ring)
  have tailF:Tendsto (fun N=>F N (A N)/2) atTop (𝓝 0):=by
    simpa only [P.map_zero,zero_div,Function.comp_def,F] using ((P.continuous.tendsto 0).comp (tailValue hD ψ w A hm)).div_const 2
  let K:=∑'n:ℕ,1/(n:ℝ)^2
  have tailJ:Tendsto (fun N=>P (liDisk (ψ N) D (w N) (A N)/slope D (w N))/h N) atTop (𝓝 0):=by
    apply squeeze_zero_norm' _ (show Tendsto (fun N=>(Real.exp (-D*A N)/h N)*(K/D)) atTop (𝓝 0) by simpa using ht.mul_const (K/D))
    filter_upwards [hgood] with N H
    have hA:0≤A N:=mul_nonneg (Nat.cast_nonneg _) H.1.le
    rw [Real.norm_eq_abs,abs_div,abs_of_pos H.1]
    calc
      _≤‖liDisk (ψ N) D (w N) (A N)/slope D (w N)‖/h N:=div_le_div_of_nonneg_right (part_le p _) H.1.le
      _≤(Real.exp (-D*A N)*K/D)/h N:=by rw [norm_div];exact div_le_div_of_nonneg_right (div_le_div₀ (mul_nonneg (Real.exp_pos _).le (tsum_nonneg (fun n:ℕ=>by positivity))) (liDisk_bound hD hA) hD (spiral_slope_norm hD _)) H.1.le
      _=_:=by ring
  have E:=(Eq.add tailF).add tailJ;simp only [zero_add] at E
  apply E.congr'
  filter_upwards [hgood] with N H
  have hA:0≤A N:=mul_nonneg (Nat.cast_nonneg _) H.1.le
  have hc':ContinuousOn (f N) (Icc 0 (A N)):=fun x hx=>(deriv_spiral (hc0.trans_le (H.2.2.2 x hx.1))).continuousAt.continuousWithinAt
  have Eint:(∫x:ℝ in (0:ℝ)..A N,F N x)=P ((liDisk (ψ N) D (w N) (A N)-unitLi (ψ N))/slope D (w N)):=by
    rw [←spiral_integral hD _ _ hA,intervalIntegral.integral_of_le hA,intervalIntegral.integral_of_le hA]
    exact P.integral_comp_comm (hc'.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)
  have Erow:rightMass (F N) (h N) (m N)=phaseRow (pickLog p) D κ (ψ N) (h N) (m N):=by
    unfold rightMass phaseRow;congr 1;apply Finset.sum_congr rfl;intro i hi;exact part_spiral p _ _ _ _
  have Ed:F N 0=pickLog p (ψ N) 0:=by simpa only [mul_zero,add_zero] using part_spiral p (ψ N) D (w N) 0
  unfold endError;change (rightMass (F N) (h N) (m N)+h N/2*(F N 0-F N (A N))-(∫x:ℝ in (0:ℝ)..A N,F N x))/h N+
    F N (A N)/2+P (liDisk (ψ N) D (w N) (A N)/slope D (w N))/h N=_
  rw [Eint,Erow,Ed,sub_div (liDisk _ _ _ _) (unitLi _) (slope _ _),P.map_sub];change _=(_+_+P (unitLi (ψ N)/slope D (w N)))/h N;field_simp [H.1.ne'];ring
#print axioms first_row
end AdS4CFT3.Twisted.RadialBethe
