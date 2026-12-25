import AdS4CFT3.HydroElectricRNDyonicTensorUniqueInfall
import Mathlib.Analysis.Calculus.FDeriv.Extend
import Mathlib.Analysis.Calculus.Deriv.Slope
/-!
# The hot dyonic tensor boundary condition without assuming a Taylor series

For an actual C¹ ingoing solution, the EF equation forces
(q_h−2zr_h²) H'_h = 2zr_h H_h. The point is to eliminate the familiar
but unjustified assumption (r−r_h)H''→0. Instead use the limit of a
regular weighted derivative and extract its boundary derivative twice.
At the first lower imaginary Matsubara frequency z=iω=+2πT it forces
the *value* to vanish; this does not by itself imply a UV pole-skipping
point. At every causal frequency that derivative is uniquely fixed.
-/
noncomputable section
open Set Complex Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FluidGravity.DyonicEquilibrium.MagneticShear.TensorEnergy

def weightFlux (h n b:ℝ) (H:ℝ→ℂ) (r:ℝ):ℂ:=((r-h:ℝ):ℂ)*weightSlope h n b H r

lemma regular_weight {h n b r:ℝ} {z:ℂ} {H:ℝ→ℂ} (hp:0<h) (hot:0<temperature h n b)
    (hr:h<r) (S:shell h n b z H):
    HasDerivAt (weightFlux h n b H) (2*z*(r:ℂ)^2*deriv H r+2*z*r*H r) r:=by
  obtain ⟨D,W,E⟩:=slope_equation hp hot hr S
  have du:HasDerivAt (fun r:ℝ=>((r-h:ℝ):ℂ)) 1 r:=by
    simpa only [Complex.ofReal_one] using ((hasDerivAt_id' r).sub_const h).ofReal_comp
  apply (du.fun_mul W).congr_deriv
  rw [E];unfold weightSlope
  have nz:=Complex.ofReal_ne_zero.mpr (q_positive hp hot hr.le).ne'
  field_simp [nz];ring

theorem horizon_constraint {h n b:ℝ} {z d:ℂ} {H:ℝ→ℂ} (hp:0<h) (hot:0<temperature h n b)
    (S:shell h n b z H) (C:ContinuousWithinAt H (Ici h) h)
    (D:Tendsto (deriv H) (𝓝[>]h) (𝓝 d)):
    ((q h n b h:ℂ)-2*z*(h:ℂ)^2)*d=2*z*h*H h:=by
  let G:=weightFlux h n b H
  have G0:G h=0:=by simp [G,weightFlux]
  have r0:Tendsto (fun r:ℝ=>(r:ℂ)) (𝓝[>]h) (𝓝 (h:ℂ)):=
    Complex.continuous_ofReal.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have Y:=C.tendsto.mono_left (nhdsWithin_mono h Ioi_subset_Ici_self)
  have Q:Tendsto (fun r:ℝ=>(q h n b r:ℂ)) (𝓝[>]h) (𝓝 (q h n b h:ℂ)):=
    Complex.continuous_ofReal.continuousAt.tendsto.comp ((qD h n b h).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
  have Dg:∀r∈Ioi h,HasDerivAt G (2*z*(r:ℂ)^2*deriv H r+2*z*r*H r) r:=
    fun _ hr=>regular_weight hp hot hr S
  have L:Tendsto (deriv G) (𝓝[>]h) (𝓝 (2*z*(h:ℂ)^2*d+2*z*h*H h)):=by
    have e:∀ᶠr:ℝ in 𝓝[>]h,2*z*(r:ℂ)^2*deriv H r+2*z*r*H r=deriv G r:=by
      filter_upwards [self_mem_nhdsWithin] with r hr using (Dg r hr).deriv.symm
    exact ((((r0.pow 2).const_mul (2*z)).mul D).add ((r0.const_mul (2*z)).mul Y)).congr' e
  have cg:ContinuousWithinAt G (Ioi h) h:=by
    change Tendsto G _ (𝓝 (G h));rw [G0]
    have Z:((h:ℂ)-h)*((q h n b h:ℂ)*d)=0:=by ring
    rw [←Z]
    change Tendsto (fun r:ℝ=>((r-h:ℝ):ℂ)*((q h n b r:ℂ)*deriv H r)) _ _
    simpa only [Complex.ofReal_sub] using ((r0.sub_const h).mul (Q.mul D))
  have boundary:=hasDerivWithinAt_Ici_of_tendsto_deriv (fun r hr=>(Dg r hr).differentiableAt.differentiableWithinAt)
    cg self_mem_nhdsWithin L
  have secant:Tendsto (_root_.slope G h) (𝓝[>]h) (𝓝 ((q h n b h:ℂ)*d)):=by
    have e:∀ᶠr:ℝ in 𝓝[>]h,(q h n b r:ℂ)*deriv H r=_root_.slope G h r:=by
      filter_upwards [self_mem_nhdsWithin] with r hr
      rw [slope_def_module,G0,sub_zero,Complex.real_smul]
      change (q h n b r:ℂ)*deriv H r=(((r-h)⁻¹:ℝ):ℂ)*(((r-h:ℝ):ℂ)*((q h n b r:ℂ)*deriv H r))
      rw [Complex.ofReal_inv,←mul_assoc,inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr (ne_of_gt hr))),one_mul]
    exact (Q.mul D).congr' e
  have out:=(hasDerivWithinAt_iff_tendsto_slope' (show h∉Ioi h by simp)).mp boundary.Ioi_of_Ici
  have eq:=tendsto_nhds_unique secant out
  linear_combination (norm:=ring) eq

theorem first_matsubara_node {h n b:ℝ} {H:ℝ→ℂ} (hp:0<h) (hot:0<temperature h n b)
    (S:shell h n b (2*Real.pi*temperature h n b) H) (I:ingoing h H):H h=0:=by
  obtain ⟨C,d,_,D⟩:=I
  have E:=horizon_constraint hp hot S C D
  have q0:=congrArg (fun x:ℝ=>(x:ℂ)) (horizon_q hp.ne' n b);push_cast at q0
  rw [q0] at E
  have G:(h:ℂ)^2*(4*Real.pi*(temperature h n b:ℂ))-2*(2*Real.pi*(temperature h n b:ℂ))*(h:ℂ)^2=0:=by ring
  rw [G,zero_mul] at E
  have nz:2*(2*(Real.pi:ℂ)*(temperature h n b:ℂ))*(h:ℂ)≠0:=by
    exact mul_ne_zero (mul_ne_zero (by norm_num) (mul_ne_zero (mul_ne_zero (by norm_num)
      (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) (Complex.ofReal_ne_zero.mpr hot.ne'))) (Complex.ofReal_ne_zero.mpr hp.ne')
  exact (mul_eq_zero.mp E.symm).resolve_left nz

end AdS4CFT3.Planar.Hydro.FluidGravity.DyonicEquilibrium.MagneticShear.TensorEnergy
