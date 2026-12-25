import AdS4CFT3.HydroElectricRNDyonicTensorVolterraTail
import AdS4CFT3.HydroElectricRNDyonicTensorUVFluxLimit
/-!
# Every strong exterior shear solution has a genuine boundary strain

Use the actual dyonic geometry to obtain uniform pointwise feedback
constants. The compact-interval maximum estimate bounds H without
postulating a UV boundary value, and then H' is integrable at infinity.
Thus the Dirichlet map of the true homogeneous radial equation is defined
on all strong solutions, for arbitrary complex frequency. No claim of
global horizon-to-boundary *existence* follows until the separate
future-horizon initial-value problem is solved.
-/
noncomputable section
open Set Filter Real Complex
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FluidGravity.DyonicEquilibrium.MagneticShear.TensorEnergy.UV

theorem reciprocal_lapse (h n b:ℝ) (z:ℂ):
    Tendsto (fun r:ℝ=>(weight h n b z r*(lapsePoly h n b r⁻¹:ℂ))⁻¹) atTop (𝓝 1):=by
  have base:lapsePoly h n b 0=1:=by norm_num [lapsePoly]
  have ell:Tendsto (fun r:ℝ=>lapsePoly h n b r⁻¹) atTop (𝓝 1):=by
    rw [←base];exact (lapseUV h n b).continuousAt.tendsto.comp tendsto_inv_atTop_zero
  have L:=Complex.continuous_ofReal.continuousAt.tendsto.comp ell
  simpa only [Function.comp_def,Complex.ofReal_one,mul_one,inv_one] using
    (((weight_one h n b z).mul L).inv₀ (by simp : (1:ℂ)*(1:ℝ)≠0))

theorem pointwise_feedback (h n b:ℝ) (z:ℂ) (H:ℝ→ℂ):
    ∃C:ℝ,0<C ∧∀ᶠr:ℝ in atTop,
      ‖Jprime h n b z H r‖≤C*r*‖H r‖∧‖deriv H r‖≤C/r^4*‖J h n b z H r‖:=by
  let C:=4*‖z‖+2
  have c:0<C:=by dsimp [C];positivity
  refine ⟨C,c,?_⟩
  have w:Tendsto (fun r=>‖weight h n b z r‖) atTop (𝓝 (1:ℝ)):=by simpa using (weight_one h n b z).norm
  have e:Tendsto (fun r:ℝ=>‖(weight h n b z r*(lapsePoly h n b r⁻¹:ℂ))⁻¹‖) atTop (𝓝 (1:ℝ)):=by
    simpa only [norm_one] using (reciprocal_lapse h n b z).norm
  filter_upwards [eventually_regular h n b,w.eventually_lt_const (by norm_num : (1:ℝ)<2),
    e.eventually_lt_const (by norm_num : (1:ℝ)<2)] with r R W E
  have rp:=R.1;constructor
  · unfold Jprime;simp only [norm_mul,Complex.norm_ofNat,Complex.norm_real,Real.norm_eq_abs,abs_of_pos rp]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    dsimp only [C];nlinarith only [mul_nonneg (mul_nonneg (norm_nonneg z) rp.le) (sub_nonneg.mpr W.le),rp.le]
  · have positive:0<lapsePoly h n b r⁻¹:=lt_trans (by norm_num) R.2.1
    have eq:((r:ℂ)^4*deriv H r)=
        (weight h n b z r*(lapsePoly h n b r⁻¹:ℂ))⁻¹*J h n b z H r:=by
      unfold J;rw [polynomial _ _ _ rp.ne'];push_cast
      field_simp [Complex.ofReal_ne_zero.mpr positive.ne',show weight h n b z r≠0 from Complex.exp_ne_zero _] <;>ring
    have norm:=congrArg (fun w:ℂ=>‖w‖) eq
    simp only [norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos rp] at norm
    have eC:‖(weight h n b z r*(lapsePoly h n b r⁻¹:ℂ))⁻¹‖≤C:=by dsimp [C];linarith [norm_nonneg z]
    rw [div_mul_eq_mul_div];apply (le_div_iff₀ (pow_pos rp 4)).mpr
    calc ‖deriv H r‖*r^4 = r^4*‖deriv H r‖ :=mul_comm _ _
         _ = _ := norm
         _ ≤ C*‖J h n b z H r‖ :=mul_le_mul_of_nonneg_right eC (norm_nonneg _)

theorem source_exists {h n b:ℝ} {z:ℂ} {H:ℝ→ℂ} (hp:0<h) (S:shell h n b z H):
    ∃source:ℂ,Tendsto H atTop (𝓝 source):=by
  obtain ⟨C,cp,B⟩:=pointwise_feedback h n b z H
  have Jd:∀ᶠr:ℝ in atTop,HasDerivAt (J h n b z H) (Jprime h n b z H r) r:=
    (flux_system hp S).mono (fun _ t=>t.1)
  have Hd:∀ᶠr:ℝ in atTop,HasDerivAt H (deriv H r) r ∧ContinuousAt (deriv H) r:=
    (eventually_gt_atTop h).mono (fun r hr=>⟨(S r hr).1.hasDerivAt,(S r hr).2.1.continuousAt⟩)
  have bound:Envelope H 0:=feedback_bound cp ((Hd.mono (fun _ a=>a.1)).and (Jd.and B))
  obtain ⟨dJ,dH⟩:=geometric_controls h n b z H
  have P:=primitive_growth Jd (dJ 0 bound) (by norm_num)
  have D:=dH _ P
  exact finite_primitive (by norm_num : -4+((1+0)+1:ℝ)< -1) D Hd

end AdS4CFT3.Planar.Hydro.FluidGravity.DyonicEquilibrium.MagneticShear.TensorEnergy.UV
