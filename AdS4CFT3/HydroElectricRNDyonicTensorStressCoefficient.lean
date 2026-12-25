import AdS4CFT3.HydroElectricRNDyonicTensorUVFluxLimit
import Mathlib.Analysis.Calculus.LHopital
/-!
# Identify the normalizable r⁻³ stress coefficient itself

Finiteness of the shear canonical momentum determines the cubic
Fefferman–Graham coefficient for a zero source. Indeed r⁴H′→J
from the true lapse, so l'Hôpital applied to H/(1/r³) gives
r³H→−J/3. The complex theorem is obtained from separate real-linear
measurements, not from an invalid complex mean value theorem.
-/
noncomputable section
open Set Filter Complex Real
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FluidGravity.DyonicEquilibrium.MagneticShear.TensorEnergy.UV
open Flow

lemma slope_limit {h n b:ℝ} {z A:ℂ} {H:ℝ→ℂ}
    (J0:Tendsto (J h n b z H) atTop (𝓝 A)):
    Tendsto (fun r:ℝ=>(r:ℂ)^4*deriv H r) atTop (𝓝 A):=by
  have q0:lapsePoly h n b 0=1:=by norm_num [lapsePoly]
  have L:Tendsto (fun r:ℝ=>(lapsePoly h n b r⁻¹:ℂ)) atTop (𝓝 1):=by
    have p:=(lapseUV h n b).continuousAt.tendsto.comp tendsto_inv_atTop_zero
    have q:Tendsto (fun r:ℝ=>lapsePoly h n b r⁻¹) atTop (𝓝 1):=by rw [←q0];exact p
    simpa only [Function.comp_def,Complex.ofReal_one] using Complex.continuous_ofReal.continuousAt.tendsto.comp q
  have S1:=J0.div ((weight_one h n b z).mul L) (by norm_num : (1:ℂ)*1≠0)
  have E:∀ᶠr:ℝ in atTop,J h n b z H r/(weight h n b z r*(lapsePoly h n b r⁻¹:ℂ))=(r:ℂ)^4*deriv H r:=by
    filter_upwards [eventually_regular h n b] with r R
    have ng:lapsePoly h n b r⁻¹≠0:=(lt_trans (by norm_num) R.2.1).ne'
    unfold J;rw [polynomial _ _ _ R.1.ne'];push_cast
    field_simp [Complex.ofReal_ne_zero.mpr ng,show weight h n b z r≠0 from Complex.exp_ne_zero _] <;>ring
  simpa only [one_mul,div_one] using S1.congr' E

lemma real_probe {F d:ℝ→ℝ} {A:ℝ} (zero:Tendsto F atTop (𝓝 0))
    (D:∀ᶠr in (atTop:Filter ℝ),HasDerivAt F (d r) r)
    (flux:Tendsto (fun r:ℝ=>r^4*d r) atTop (𝓝 A)):
    Tendsto (fun r:ℝ=>r^3*F r) atTop (𝓝 (-A/3)):=by
  have inv:Tendsto (fun r:ℝ=>(r^3)⁻¹) atTop (𝓝 0):=by
    simpa only [inv_pow,show (0:ℝ)^3=0 by norm_num] using (tendsto_inv_atTop_zero (𝕜:=ℝ)).pow 3
  have dg:∀ᶠr in (atTop:Filter ℝ),HasDerivAt (fun x:ℝ=>(x^3)⁻¹) (-3/r^4) r:=by
    filter_upwards [eventually_gt_atTop (0:ℝ)] with r hr
    apply ((hasDerivAt_pow 3 r).inv (pow_ne_zero 3 hr.ne')).congr_deriv
    field_simp [hr.ne'] <;>ring
  have nz:∀ᶠr in (atTop:Filter ℝ),(-3:ℝ)/r^4≠0:=by
    filter_upwards [eventually_gt_atTop (0:ℝ)] with r hr using div_ne_zero (by norm_num) (pow_ne_zero 4 hr.ne')
  have q:Tendsto (fun r:ℝ=>d r/(-3/r^4)) atTop (𝓝 (-A/3)):=by
    have e:∀ᶠr in (atTop:Filter ℝ),-(r^4*d r)/3=d r/(-3/r^4):=by
      filter_upwards [eventually_gt_atTop (0:ℝ)] with r hr;field_simp [hr.ne'] <;>ring
    exact (flux.neg.div_const 3).congr' e
  have lim:=HasDerivAt.lhopital_zero_atTop D dg nz zero inv q
  exact lim.congr' (Eventually.of_forall (fun r=>by simp only [div_eq_mul_inv,inv_inv];ring))

lemma cubic_from_slope {H:ℝ→ℂ} {A:ℂ} (zero:Tendsto H atTop (𝓝 0))
    (D:∀ᶠr:ℝ in atTop,HasDerivAt H (deriv H r) r)
    (V:Tendsto (fun r:ℝ=>(r:ℂ)^4*deriv H r) atTop (𝓝 A)):
    Tendsto (fun r:ℝ=>(r:ℂ)^3*H r) atTop (𝓝 (-A/3)):=by
  have proj (P:ℂ→L[ℝ]ℝ):Tendsto (fun r:ℝ=>r^3*P (H r)) atTop (𝓝 (-P A/3)):=by
    apply real_probe (d:=fun r=>P (deriv H r))
    · simpa only [Function.comp_def,map_zero] using P.continuous.continuousAt.tendsto.comp zero
    · filter_upwards [D] with r R;exact P.hasFDerivAt.comp_hasDerivAt r R
    · have p:=P.continuous.continuousAt.tendsto.comp V
      have E:∀r:ℝ,P ((r:ℂ)^4*deriv H r)=r^4*P (deriv H r):=by
        intro r;rw [←Complex.ofReal_pow,←Complex.real_smul,map_smul,smul_eq_mul]
      exact p.congr' (Eventually.of_forall E)
  have R:=Complex.continuous_ofReal.continuousAt.tendsto.comp (proj reCLM)
  have I:=Complex.continuous_ofReal.continuousAt.tendsto.comp (proj imCLM)
  have U:=R.add (I.mul_const Complex.I)
  have E:∀r:ℝ,((r^3*reCLM (H r):ℝ):ℂ)+((r^3*imCLM (H r):ℝ):ℂ)*Complex.I=(r:ℂ)^3*H r:=by
    intro r;push_cast
    change (r:ℂ)^3*((H r).re:ℂ)+(r:ℂ)^3*((H r).im:ℂ)*Complex.I=_
    calc
      _ = (r:ℂ)^3*(((H r).re:ℂ)+((H r).im:ℂ)*Complex.I) := by ring
      _ = _ := by rw [Complex.re_add_im]
  have res:((-reCLM A/3:ℝ):ℂ)+((-imCLM A/3:ℝ):ℂ)*Complex.I= -A/3:=by
    push_cast;apply Complex.ext <;>simp [Complex.div_re,Complex.div_im,Complex.mul_re,Complex.mul_im] <;>ring
  exact res ▸ U.congr' (Eventually.of_forall E)

theorem normalizable_coefficient {h n b:ℝ} {z:ℂ} {H:ℝ→ℂ} (hp:0<h) (S:shell h n b z H)
    (zero:Tendsto H atTop (𝓝 0)):
    ∃A:ℂ,Tendsto (flux h n b z H) atTop (𝓝 A) ∧
      Tendsto (fun r:ℝ=>(r:ℂ)^4*deriv H r) atTop (𝓝 A) ∧
      Tendsto (fun r:ℝ=>(r:ℂ)^3*H r) atTop (𝓝 (-A/3)):=by
  obtain ⟨A,J0,bare,_⟩:=bare_limit hp S zero
  have V:=slope_limit J0
  apply Exists.intro A;refine ⟨bare,V,cubic_from_slope zero ?_ V⟩
  exact (eventually_gt_atTop h).mono (fun r hr=>(S r hr).1.hasDerivAt)
end AdS4CFT3.Planar.Hydro.FluidGravity.DyonicEquilibrium.MagneticShear.TensorEnergy.UV
