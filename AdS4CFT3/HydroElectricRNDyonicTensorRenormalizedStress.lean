import AdS4CFT3.HydroElectricRNDyonicTensorForcedDecay
import AdS4CFT3.HydroElectricRNDyonicTensorStressCoefficient
/-!
# Actual tensor source, cubic strain and finite dyonic CFT₃ stress

For the solution whose laboratory strain is S, the cutoff momentum
is z² S r plus a finite stress. The subtraction is fixed by the
EF field equation and the true black-brane lapse; no boundary
counterterm function, finite-momentum condition or assumed asymptotic
series occurs in the theorem. A finite contact choice shifts the
measured stress as usual. Here z=iω, and the horizon normalization
used throughout the dyonic lane has 16πG=1 and AdS radius one.
-/
noncomputable section
open Set Filter Real Complex
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FluidGravity.DyonicEquilibrium.MagneticShear.TensorEnergy.UV
open Flow

lemma metric_contact (h n b:ℝ):Tendsto (fun r:ℝ=>black h n b r-r^2) atTop (𝓝 0):=by
  have i:Tendsto (fun r:ℝ=>r⁻¹) atTop (𝓝 0):=tendsto_inv_atTop_zero
  have m:=(i.const_mul (-(mass h n b))).add ((i.pow 2).const_mul ((n^2+b^2)/4))
  simp only [mul_zero,zero_pow (by decide : 2≠0),add_zero] at m
  apply m.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with r pos
  unfold black;field_simp [pos.ne'] <;>ring

theorem canonical_split {h n b r:ℝ} {z source:ℂ} {H:ℝ→ℂ} (hp:0<h) (S:shell h n b z H) (hr:h<r):
    flux h n b z H r-z^2*source*r =
      J h n b z (subtracted z source H) r/weight h n b z r-
      z*((r:ℂ)^2*subtracted z source H r)+z*source*((black h n b r:ℂ)-(r:ℂ)^2):=by
  unfold flux J;rw [(subtractedD source hp S hr).deriv]
  unfold subtracted carrier;push_cast
  field_simp [Complex.ofReal_ne_zero.mpr (hp.trans hr).ne',show weight h n b z r≠0 from Complex.exp_ne_zero _] <;>ring

theorem renormalized_stress {h n b:ℝ} {z source:ℂ} {H:ℝ→ℂ} (hp:0<h) (S:shell h n b z H)
    (uv:Tendsto H atTop (𝓝 source)):
    ∃A:ℂ,Tendsto (fun r:ℝ=>flux h n b z H r-z^2*source*r) atTop (𝓝 A) ∧
      Tendsto (fun r:ℝ=>(r:ℂ)^4*deriv (subtracted z source H) r) atTop (𝓝 A) ∧
      Tendsto (fun r:ℝ=>(r:ℂ)^3*(H r-source*(1-z*(r⁻¹:ℝ)))) atTop (𝓝 (-A/3)):=by
  obtain ⟨A,j,_⟩:=driven_limit hp S uv
  let X:=subtracted z source H
  have p:=slope_limit j
  have d:∀ᶠr:ℝ in atTop,HasDerivAt X (deriv X r) r:=
    (eventually_gt_atTop h).mono (fun r hr=>(subtractedD source hp S hr).differentiableAt.hasDerivAt)
  have cubic:=cubic_from_slope (subtractedUV uv) d p
  have i:Tendsto (fun r:ℝ=>((r⁻¹:ℝ):ℂ)) atTop (𝓝 (0:ℂ)):=by
    simpa only [Function.comp_def,Complex.ofReal_zero] using (Complex.continuous_ofReal.continuousAt.tendsto.comp
      (tendsto_inv_atTop_zero : Tendsto (fun r:ℝ=>r⁻¹) atTop (𝓝 0)))
  have small:Tendsto (fun r:ℝ=>(r:ℂ)^2*X r) atTop (𝓝 0):=by
    have g:=cubic.mul i;rw [mul_zero] at g;apply g.congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with r rp
    change (r:ℂ)^3*X r*(r⁻¹:ℝ)=(r:ℂ)^2*X r
    push_cast;field_simp [Complex.ofReal_ne_zero.mpr rp.ne'] <;>ring
  have corr:Tendsto (fun r:ℝ=>(black h n b r:ℂ)-(r:ℂ)^2) atTop (𝓝 0):=by
    have K:=Complex.continuous_ofReal.continuousAt.tendsto.comp (metric_contact h n b)
    simpa only [Function.comp_def,Complex.ofReal_zero,Complex.ofReal_sub,Complex.ofReal_pow] using K
  have core:=((j.div (weight_one h n b z) one_ne_zero).sub (small.const_mul z)).add (corr.const_mul (z*source))
  simp only [Pi.div_apply,div_one,mul_zero,sub_zero,add_zero] at core
  refine ⟨A,?_,p,cubic⟩
  apply core.congr'
  filter_upwards [eventually_gt_atTop h] with r hr using (canonical_split (source:=source) hp S hr).symm

theorem finite_scheme {h n b:ℝ} {z source C:ℂ} {H:ℝ→ℂ} (hp:0<h) (S:shell h n b z H)
    (I:ingoing h H) (uv:Tendsto H atTop (𝓝 source)):
    ∃A:ℂ,trace h n b z source (fun r:ℝ=>z^2*source*r+C*source) (A-C*source) ∧
      Tendsto (fun r:ℝ=>(r:ℂ)^3*(H r-source*(1-z*(r⁻¹:ℝ)))) atTop (𝓝 (-A/3)):=by
  obtain ⟨A,L,_,cubic⟩:=renormalized_stress hp S uv
  refine ⟨A,⟨H,I,S,uv,?_⟩,cubic⟩
  exact (L.sub_const (C*source)).congr' (Eventually.of_forall (fun r=>by ring))

end AdS4CFT3.Planar.Hydro.FluidGravity.DyonicEquilibrium.MagneticShear.TensorEnergy.UV
