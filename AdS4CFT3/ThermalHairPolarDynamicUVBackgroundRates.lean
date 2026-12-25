import Mathlib

/-!
# Sharp UV background rates for BF finite hair

The normalized lapse and speed both tend to 1. Their difference
is not an arbitrary little-o(1): the compact horizon curvature
and the physical radial Einstein jets give precisely
r²(d−F)→1. The BF logarithmic data also imply r P³→0 and
r P² Q→0, including nonzero logarithmic source. These are the
rates needed to divide the exactly corrected mixed/scalar
master potential by the inverse radius and its square.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart.UVScale
open Set Filter Real
open scoped Topology

theorem physical_curvature_difference {d F P E:ℝ→ℝ} {g:ℝ}
    (dl:Tendsto d atTop (𝓝 1)) (fl:Tendsto F atTop (𝓝 1))
    (pl:Tendsto P atTop (𝓝 0)) (el:Tendsto E atTop (𝓝 2))
    (dj:∀ᶠ r in atTop,HasDerivAt d (g*d r*(P r)^2/r^3) r)
    (fj:∀ᶠ r in atTop,HasDerivAt F ((E r-g*F r*(P r)^2)/r^3) r):
    Tendsto (fun r=>r^2*(d r-F r)) atTop (𝓝 1):=by
  have f0:Tendsto (fun r=>d r-F r) atTop (𝓝 0):=by simpa using dl.sub fl
  have a:∀ᶠ r in atTop,HasDerivAt (fun r=>d r-F r)
      ((g*(d r+F r)*(P r)^2-E r)/r^3) r:=by
    filter_upwards [dj,fj] with r D F'
    apply (D.fun_sub F').congr_deriv
    ring
  have b:∀ᶠ r:ℝ in atTop,HasDerivAt (fun r=>(r⁻¹)^2) (-2/r^3) r:=by
    filter_upwards [eventually_ne_atTop (0:ℝ)] with r n
    apply ((hasDerivAt_inv n).fun_pow 2).congr_deriv
    field_simp [n] <;> ring_nf <;> simp [n]
  have bn:∀ᶠ r:ℝ in atTop,-2/r^3≠0:=
    (eventually_ne_atTop (0:ℝ)).mono fun r n=>div_ne_zero (by norm_num) (pow_ne_zero 3 n)
  have b0:Tendsto (fun r:ℝ=>(r⁻¹)^2) atTop (𝓝 0):=by
    simpa using (tendsto_inv_atTop_zero (𝕜:=ℝ)).pow 2
  have ratio:Tendsto (fun r=>
    ((g*(d r+F r)*(P r)^2-E r)/r^3)/(-2/r^3)) atTop (𝓝 1):=by
    have h:=(((dl.add fl).const_mul g).mul (pl.pow 2)).sub el
    apply (show Tendsto (fun r=>(g*(d r+F r)*(P r)^2-E r)/(-2)) atTop (𝓝 1) by
      convert h.div_const (-2) using 1 <;> norm_num).congr'
    filter_upwards [eventually_ne_atTop (0:ℝ)] with r n
    field_simp [n] <;> ring
  apply (HasDerivAt.lhopital_zero_atTop a b bn f0 b0 ratio).congr'
  filter_upwards [eventually_ne_atTop (0:ℝ)] with r n
  field_simp [n] <;> ring

theorem shifted_log_small_power {μ t:ℝ} (mp:0<μ) (tp:0<t):
    Tendsto (fun r:ℝ=>Real.log (r/μ)/r^t) atTop (𝓝 0):=by
  have a:=(isLittleO_log_rpow_atTop tp).tendsto_div_nhds_zero
  have b:=(tendsto_inv_atTop_zero.comp (tendsto_rpow_atTop tp)).const_mul (Real.log μ)
  apply (show Tendsto (fun r:ℝ=>Real.log r/r^t-Real.log μ*(r^t)⁻¹) atTop (𝓝 0) by
    simpa only [Function.comp_def,mul_zero,sub_zero] using a.sub b).congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with r R
  rw [Real.log_div R.ne' mp.ne']
  ring

/-- A finite coefficient after subtraction of the BF logarithm
grows slower than any positive power; its radial companion can
have a different finite coefficient. -/
theorem finite_log_trace_small_power {μ t α β:ℝ} {X:ℝ→ℝ}
    (mp:0<μ) (tp:0<t)
    (x:Tendsto (fun r=>X r-α*Real.log (r/μ)) atTop (𝓝 β)):
    Tendsto (fun r=>X r/r^t) atTop (𝓝 0):=by
  have k:=tendsto_inv_atTop_zero.comp (tendsto_rpow_atTop tp)
  have h:=(x.mul k).add ((shifted_log_small_power mp tp).const_mul α)
  apply (show Tendsto (fun r=>(X r-α*Real.log (r/μ))*(r^t)⁻¹+α*(Real.log (r/μ)/r^t))
    atTop (𝓝 0) by simpa [Function.comp_def] using h).congr'
  filter_upwards with r;ring

def scaledValue (φ:ℝ→ℝ) (r:ℝ):ℝ:=r^(3/2:ℝ)*φ r
def scaledNormal (φ p:ℝ→ℝ) (r:ℝ):ℝ:=(3/2)*scaledValue φ r+r*r^(3/2:ℝ)*p r

/-- The background BF trace gives the stronger bound required by
the mixed UV cancellation, not just P,Q→0. -/
theorem strong_BF_amplitude_rates {μ α β:ℝ} {φ p:ℝ→ℝ}
    (mp:0<μ)
    (X:Tendsto (fun r=>scaledValue φ r-α*Real.log (r/μ)) atTop (𝓝 β))
    (Y:Tendsto (scaledNormal φ p) atTop (𝓝 α)):
    Tendsto (fun r=>r^(3/8:ℝ)*(r*φ r)) atTop (𝓝 0) ∧
    Tendsto (fun r=>r^(3/8:ℝ)*(r^2*p r)) atTop (𝓝 0):=by
  have x:=finite_log_trace_small_power mp (show (0:ℝ)<1/8 by norm_num) X
  have k:=tendsto_inv_atTop_zero.comp (tendsto_rpow_atTop (show (0:ℝ)<1/8 by norm_num))
  have y:Tendsto (fun r=>scaledNormal φ p r/r^(1/8:ℝ)) atTop (𝓝 0):=by
    simpa only [Function.comp_def,div_eq_mul_inv,mul_zero] using Y.mul k
  have eq(r:ℝ)(hr:0<r):r^(3/2:ℝ)/r^(1/8:ℝ)=r*r^(3/8:ℝ):=by
    calc
      _=r^(11/8:ℝ):=by rw [←Real.rpow_sub hr]; norm_num
      _=r*r^(3/8:ℝ):=by rw [show (11/8:ℝ)=1+3/8 by norm_num,Real.rpow_add hr,Real.rpow_one]
  have v:Tendsto (fun r=>r^(3/8:ℝ)*(r*φ r)) atTop (𝓝 0):=by
    apply x.congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with r rp
    unfold scaledValue
    rw [show r^(3/2:ℝ)*φ r/r^(1/8:ℝ)=
      (r^(3/2:ℝ)/r^(1/8:ℝ))*φ r by ring,eq r rp]
    ring
  refine ⟨v,?_⟩
  apply (show Tendsto (fun r=>scaledNormal φ p r/r^(1/8:ℝ)-
      (3/2)*(scaledValue φ r/r^(1/8:ℝ))) atTop (𝓝 0) by
    simpa only [mul_zero,sub_zero] using y.sub (x.const_mul (3/2:ℝ))).congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with r rp
  unfold scaledNormal
  rw [add_div]
  have e:r*r^(3/2:ℝ)*p r/r^(1/8:ℝ)=r^(3/8:ℝ)*(r^2*p r):=by
    rw [show r*r^(3/2:ℝ)*p r/r^(1/8:ℝ)=r*p r*(r^(3/2:ℝ)/r^(1/8:ℝ)) by ring,eq r rp]
    ring
  rw [e]
  ring

theorem scaled_decay_unweighted {X:ℝ→ℝ}
    (H:Tendsto (fun r=>r^(3/8:ℝ)*X r) atTop (𝓝 0)):
    Tendsto X atTop (𝓝 0):=by
  have j:=H.mul (tendsto_inv_atTop_zero.comp (tendsto_rpow_atTop
    (show (0:ℝ)<3/8 by norm_num)))
  apply (show Tendsto (fun r=>r^(3/8:ℝ)*X r*(r^(3/8:ℝ))⁻¹)
      atTop (𝓝 0) by simpa [Function.comp_def] using j).congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with r rp
  field_simp [(Real.rpow_pos_of_pos rp (3/8:ℝ)).ne']

theorem scaled_cubic_decay {P Q:ℝ→ℝ}
    (H:Tendsto (fun r=>r^(3/8:ℝ)*P r) atTop (𝓝 0))
    (J:Tendsto (fun r=>r^(3/8:ℝ)*Q r) atTop (𝓝 0)):
    Tendsto (fun r=>r*P r^3) atTop (𝓝 0) ∧
    Tendsto (fun r=>r*(P r)^2*Q r) atTop (𝓝 0):=by
  have k:=tendsto_rpow_neg_atTop (show (0:ℝ)<1/8 by norm_num)
  have factor(r:ℝ)(rp:0<r): (r^(3/8:ℝ))^2*r^(3/8:ℝ)*r^(-(1/8:ℝ))=r:=by
    rw [←Real.rpow_mul_natCast rp.le,←Real.rpow_add rp,←Real.rpow_add rp]
    norm_num
  constructor
  · apply (show Tendsto (fun r=>(r^(3/8:ℝ)*P r)^2*(r^(3/8:ℝ)*P r)*r^(-(1/8:ℝ)))
      atTop (𝓝 0) by simpa using ((H.pow 2).mul H).mul k).congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with r rp
    linear_combination (P r)^3*factor r rp
  · apply (show Tendsto (fun r=>(r^(3/8:ℝ)*P r)^2*(r^(3/8:ℝ)*Q r)*r^(-(1/8:ℝ)))
      atTop (𝓝 0) by simpa using ((H.pow 2).mul J).mul k).congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with r rp
    linear_combination ((P r)^2*Q r)*factor r rp

theorem quartic_mass_rate {φ:ℝ→ℝ} (g:ℝ)
    (H:Tendsto (fun r=>r*φ r) atTop (𝓝 0)):
    Tendsto (fun r=>r^2*((-(9/4):ℝ)+3*g*(φ r)^2+9/4)) atTop (𝓝 0):=by
  apply (show Tendsto (fun r=>3*g*(r*φ r)^2) atTop (𝓝 0) by
    simpa using (H.pow 2).const_mul (3*g)).congr'
  filter_upwards with r;ring

#print axioms physical_curvature_difference
#print axioms strong_BF_amplitude_rates
#print axioms scaled_cubic_decay
#print axioms quartic_mass_rate
end AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart.UVScale
