import AdS4CFT3.ThermalHairHomogeneousStaticForcedDifferential
import AdS4CFT3.ThermalHairJostOscillatoryTip

/-!
# The first regular derivative of the true forced static field

The inhomogeneous exterior seed was constructed continuously
with h(R)=a. Its true radial momentum tends to zero and has
derivative U h+Q. Subtract the linear tip comparison
(r−R)(U₀ a+Q₀), use the checked radial remainder theorem,
and divide by the true principal first-order zero. This gives
the genuine indicial response
    h'→(U₀ a+Q₀)/p'_H,
not an externally imposed derivative or a formal series.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Homogeneous
open Set Filter MeasureTheory Jost
open scoped Topology Interval

theorem forcedStaticVolterra_regular_derivative
    {R d:ℝ} {U Q:ℝ→ℂ} {p:ℝ→ℝ} {u₀ q₀ a:ℂ} {h:ℝ→ℂ}
    (A:Jost.Admissible R (fun _=>1) U p) (B:Jost.Admissible R (fun _=>1) Q p)
    (H:ForcedStaticVolterraSeed R U Q p a h)
    (Utip:Tendsto U (𝓝[>]R) (𝓝 u₀)) (Qtip:Tendsto Q (𝓝[>]R) (𝓝 q₀))
    (pTip:Tendsto (fun r=>p r/(r-R)) (𝓝[>]R) (𝓝 d)) (dp:0<d):
    Tendsto (deriv h) (𝓝[>]R) (𝓝 ((u₀*a+q₀)/(d:ℂ))):=by
  let m:=Jost.momentum p h
  let l₀:=u₀*a+q₀
  let E:=fun r=>U r*h r+Q r-l₀
  let F:=fun r=>m r-((r-R:ℝ):ℂ)*l₀
  have h0:Tendsto h (𝓝[>]R) (𝓝 a):=H.horizon ▸ H.continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have t:Tendsto (fun x:ℝ=>x) (𝓝[>]R) (𝓝 R):=nhdsWithin_le_nhds
  have small:Tendsto E (𝓝[>]R) (𝓝 0):=by
    simpa only [E,l₀,sub_self] using ((Utip.mul h0).add Qtip).sub_const l₀
  have m0:=forcedStaticVolterra_momentum_tip_zero A B H
  have F0:Tendsto F (𝓝[>]R) (𝓝 0):=by
    have L:=((Complex.continuous_ofReal.continuousAt.tendsto.comp (t.sub_const R))).mul_const l₀
    simpa only [F,m,Function.comp_def,sub_self,Complex.ofReal_zero,zero_mul,sub_zero] using m0.sub L
  have D:=forcedStaticVolterra_differential A B H
  have j(r:ℝ)(hr:r∈Ioo R (R+1)):HasDerivAt F ((1:ℂ)*E r) r:=by
    have I:HasDerivAt (fun r:ℝ=>((r-R:ℝ):ℂ)) 1 r:=by
      simpa only [Complex.ofReal_one] using ((hasDerivAt_id' r).sub_const R).ofReal_comp
    apply ((D.momentum r hr.1).fun_sub (I.mul_const l₀)).congr_deriv
    unfold E
    ring
  have ratio:=Jost.oscillatory_remainder_limit (w:=fun _=>1) (lt_add_one R)
    monotoneOn_const (fun _ _=>one_ne_zero) j F0 small
  have L:Tendsto (fun r=>m r/((r-R:ℝ):ℂ)) (𝓝[>]R) (𝓝 l₀):=by
    apply (show Tendsto (fun r=>F r/((r-R:ℝ):ℂ)+l₀) (𝓝[>]R) (𝓝 l₀)
      by simpa only [one_mul,zero_add] using ratio.add_const l₀).congr'
    filter_upwards [self_mem_nhdsWithin] with r hr
    have rn:(↑(r-R):ℂ)≠0:=Complex.ofReal_ne_zero.mpr (sub_pos.mpr (show R<r from hr)).ne'
    unfold F
    field_simp [rn] <;> ring
  have Dp:=Complex.continuous_ofReal.continuousAt.tendsto.comp pTip
  have E:=L.div Dp (Complex.ofReal_ne_zero.mpr dp.ne')
  apply E.congr'
  filter_upwards [self_mem_nhdsWithin] with r hr
  have rn:(↑(r-R):ℂ)≠0:=Complex.ofReal_ne_zero.mpr (sub_pos.mpr (show R<r from hr)).ne'
  obtain ⟨c,M,C⟩:=A (r+1) ((show R<r from hr).trans (lt_add_one r))
  have pn:(p r:ℂ)≠0:=Complex.ofReal_ne_zero.mpr (C.positive ⟨show R<r from hr,(lt_add_one r).le⟩).ne'
  change (m r/(↑(r-R):ℂ))/((p r/(r-R):ℝ):ℂ)=deriv h r
  unfold m Jost.momentum
  have rn':(r:ℂ)-(R:ℂ)≠0:=by simpa only [Complex.ofReal_sub] using rn
  push_cast
  field_simp [rn',pn] <;> ring

#print axioms forcedStaticVolterra_regular_derivative
end AdS4CFT3.Scalar.Thermal.Homogeneous
