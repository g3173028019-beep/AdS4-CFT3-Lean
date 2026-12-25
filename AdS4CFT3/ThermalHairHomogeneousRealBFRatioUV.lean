import AdS4CFT3.ThermalHairHomogeneousRealBFRiccatiTip
import AdS4CFT3.ThermalHairHomogeneousBFNormalLimit
import AdS4CFT3.ThermalHairHomogeneousUVOpticalCorrection
import AdS4CFT3.ThermalHairHomogeneousStrongBFSubtraction

/-!
# Physical strong BF limit of the positive real-part susceptibility

The ratio used in the Riccati estimate is x/w, where w is the
correct weighted normal S N/r², not N. The actual metric
correction O(r^-2) and strong BF normal condition together
cancel the logarithmic difference. The UV real slope is
strictly positive, since the weighted normal is positive and
increasing on the actual exterior. Thus

    x/w - log(r/mu) --> Re(beta)/Re(alpha).

In particular a real Robin source zero enforces this ratio
limit to equal kappa even without assuming the whole selected
complex representative is real.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Homogeneous
open Set Filter Complex
open Polar.Flux Polar.Flux.DynamicChart Polar.Flux.DynamicChart.UVScale
open Polar.Frequency
open scoped Topology

theorem actual_homogeneous_weighted_BF_normal_limit {P:PhysicalWeylProblem}
    (B:WeylBackground P) {ψ η:ℝ→ℂ} {α β:ℂ}
    (F:HomogeneousBFTrace P.mu P.s ψ η α β):
    Tendsto (homogeneousBFWeightedNormal P.s ψ η) atTop (𝓝 α):=by
  have m:Tendsto (fun r:ℝ=>(P.s r:ℂ)/(r:ℂ)^2) atTop (𝓝 1):=by
    simpa only [Function.comp_def,radialBFMetricWeight,Complex.ofReal_div,Complex.ofReal_pow,Complex.ofReal_one] using
      (Complex.continuous_ofReal.tendsto 1).comp (actual_BF_metric_weight_converges B)
  change Tendsto (fun r=>(P.s r:ℂ)/(r:ℂ)^2*homogeneousBFNormal P.s ψ η r) _ _
  simpa only [one_mul] using m.mul (actual_homogeneous_BF_normal_limit B.mupos F)

theorem actual_metric_weight_log_correction {P:PhysicalWeylProblem}
    (B:WeylBackground P) {k d₀ p₀ p₁ l₀ B₀ U₀:ℝ}
    (T:HorizonLimits P.R k d₀ p₀ p₁ l₀ B₀ U₀ P.d P.s P.p P.b P.M):
    Tendsto (fun r=>dynBFLog P.mu r*((radialBFMetricWeight P r-1:ℝ):ℂ)) atTop (𝓝 0):=by
  obtain ⟨C,a,Cp,ap,H⟩:=actual_BF_metric_weight_tail_rate B T
  have lim:Tendsto (fun r:ℝ=>C/r) atTop (𝓝 0):=by
    simpa only [div_eq_mul_inv,mul_zero] using (tendsto_inv_atTop_zero (𝕜:=ℝ)).const_mul C
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall (fun _=>norm_nonneg _)) _ lim
  filter_upwards [eventually_ge_atTop a,actual_BF_log_sqrt_bound B.mupos] with r hr Lb
  have rp:1≤r:=((le_max_right P.R 1).trans ap.le).trans hr
  have sq:Real.sqrt r≤r:=Real.sqrt_le_left (zero_le_one.trans rp) |>.mpr (by nlinarith)
  rw [norm_mul,Complex.norm_real]
  calc
    _ ≤ r*(C/r^2):=mul_le_mul (Lb.trans sq) (H r hr).1 (norm_nonneg _) (zero_le_one.trans rp)
    _ = _ :=by field_simp [(zero_lt_one.trans_le rp).ne'] <;> ring

theorem actual_strong_weighted_BF_normal {P:PhysicalWeylProblem}
    (B:WeylBackground P) {k d₀ p₀ p₁ l₀ B₀ U₀:ℝ}
    (T:HorizonLimits P.R k d₀ p₀ p₁ l₀ B₀ U₀ P.d P.s P.p P.b P.M)
    {ψ η:ℝ→ℂ} {α β:ℂ} (F:HomogeneousBFTrace P.mu P.s ψ η α β):
    Tendsto (fun r=>dynBFLog P.mu r*(homogeneousBFWeightedNormal P.s ψ η r-α)) atTop (𝓝 0):=by
  have L:=actual_metric_weight_log_correction B T
  have N:=actual_homogeneous_BF_normal_limit B.mupos F
  have Q:Tendsto (fun r=>dynBFLog P.mu r*(homogeneousBFNormal P.s ψ η r-α)+
        dynBFLog P.mu r*((radialBFMetricWeight P r-1:ℝ):ℂ)*homogeneousBFNormal P.s ψ η r)
      atTop (𝓝 0):=by simpa only [zero_mul,zero_add] using F.normal.add (L.mul N)
  apply Q.congr'
  filter_upwards with r
  unfold homogeneousBFWeightedNormal radialBFMetricWeight
  push_cast
  ring

theorem actual_positive_weighted_normal_alpha {P:PhysicalWeylProblem}
    (B:WeylBackground P) {n:ℝ} {ψ η:ℝ→ℂ} {α β:ℂ}
    (H:RealOpticalMasterRows P.R (n:ℂ) P.s (actualHomogeneousPotential P) ψ η)
    (sp:∀r>P.R,0<P.s r)
    (mass:∀r>P.R,0<n^2+actualHomogeneousDeformedPotential P r)
    (pos:∀r>P.R,0<(homogeneousBFValue ψ r).re∧0<(homogeneousBFWeightedNormal P.s ψ η r).re)
    (F:HomogeneousBFTrace P.mu P.s ψ η α β):
    0<α.re:=by
  let w:=fun r=>(homogeneousBFWeightedNormal P.s ψ η r).re
  let x:=fun r=>(homogeneousBFValue ψ r).re
  have J:=actual_homogeneous_real_parts_BF_pair B H
  have mono:MonotoneOn w (Ioi P.R):=by
    apply monotoneOn_of_deriv_nonneg (convex_Ioi P.R) (fun r hr=>(J.normal r hr).continuousAt.continuousWithinAt)
    · intro r hr
      rw [interior_Ioi] at hr
      exact (J.normal r hr).differentiableAt.differentiableWithinAt
    · intro r hr
      rw [interior_Ioi] at hr
      rw [(J.normal r hr).deriv]
      exact mul_nonneg (div_nonneg (mass r hr).le
        (mul_nonneg (B.exterior.radius.trans hr).le (sp r hr).le)) (pos r hr).1.le
  have W:Tendsto w atTop (𝓝 α.re):=
    Complex.continuous_re.continuousAt.tendsto.comp (actual_homogeneous_weighted_BF_normal_limit B F)
  have hr:P.R<P.R+1:=lt_add_one _
  have L:w (P.R+1)≤α.re:=by
    apply ge_of_tendsto W
    filter_upwards [eventually_gt_atTop (P.R+1)] with r h
    exact mono hr (hr.trans h) h.le
  exact (pos _ hr).2.trans_le L

theorem actual_homogeneous_real_BF_ratio_limit {P:PhysicalWeylProblem}
    (B:WeylBackground P) {k d₀ p₀ p₁ l₀ B₀ U₀:ℝ}
    (T:HorizonLimits P.R k d₀ p₀ p₁ l₀ B₀ U₀ P.d P.s P.p P.b P.M)
    {ψ η:ℝ→ℂ} {α β:ℂ} (F:HomogeneousBFTrace P.mu P.s ψ η α β)
    (ap:0<α.re):
    Tendsto (fun r=>homogeneousRealBFRatio (fun r=>(homogeneousBFValue ψ r).re)
      (fun r=>(homogeneousBFWeightedNormal P.s ψ η r).re) r-Real.log (r/P.mu))
      atTop (𝓝 (β.re/α.re)):=by
  let X:=homogeneousBFValue ψ
  let W:=homogeneousBFWeightedNormal P.s ψ η
  have Wlim:=actual_homogeneous_weighted_BF_normal_limit B F
  have logW:=actual_strong_weighted_BF_normal B T F
  have Xsub:Tendsto (fun r=>X r-dynBFLog P.mu r*W r) atTop (𝓝 β):=by
    apply (show Tendsto (fun r=>X r-dynBFLog P.mu r*α-dynBFLog P.mu r*(W r-α)) atTop (𝓝 β)
      by simpa only [sub_zero] using F.response.sub logW).congr'
    filter_upwards with r
    ring
  have V:Tendsto (fun r=>(X r).re-Real.log (r/P.mu)*(W r).re) atTop (𝓝 β.re):=by
    apply (Complex.continuous_re.continuousAt.tendsto.comp Xsub).congr'
    filter_upwards with r
    change (X r-dynBFLog P.mu r*W r).re=_
    simp [dynBFLog,Complex.mul_re,Complex.sub_re,Complex.ofReal_re,Complex.ofReal_im]
  have N:Tendsto (fun r=>(W r).re) atTop (𝓝 α.re):=
    Complex.continuous_re.continuousAt.tendsto.comp Wlim
  apply (V.div N ap.ne').congr'
  filter_upwards [N.eventually (Ioi_mem_nhds ap)] with r wp
  unfold homogeneousRealBFRatio
  change ((X r).re-Real.log (r/P.mu)*(W r).re)/(W r).re=(X r).re/(W r).re-Real.log (r/P.mu)
  field_simp [wp.ne'] <;> ring

#print axioms actual_strong_weighted_BF_normal
#print axioms actual_positive_weighted_normal_alpha
#print axioms actual_homogeneous_real_BF_ratio_limit
end AdS4CFT3.Scalar.Thermal.Homogeneous
