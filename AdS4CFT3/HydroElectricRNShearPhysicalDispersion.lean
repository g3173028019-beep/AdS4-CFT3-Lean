import AdS4CFT3.HydroElectricRNShearFiniteContour
import AdS4CFT3.HydroElectricRNShearUnconditionalSum
/-!
# Exact once-subtracted RN shear dispersion at every positive Euclidean frequency

The finite anchor kernel is constructed from the same analytic tensor
that supplies both the Euclidean action and Lorentzian flux. The
Kramers–Kronig equation itself is a consequence of the bulk ODE, the
standard complex Cauchy theorem and the explicit pure-AdS subtraction.
-/
noncomputable section
set_option maxHeartbeats 375000
open Real Set Filter MeasureTheory
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FluidGravity.ShearUV
open AdS4CFT3.Planar.Hydro.Spectral

theorem poisson_half {k:ℝ} (kp:0<k):
    IntegrableOn (abelKernel k) (Ioi 0) ∧ (∫ω in Ioi (0:ℝ),abelKernel k ω)=k*Real.pi/2:=by
  let f:=fun t:ℝ=>(1+t^2)⁻¹
  have eq (ω:ℝ):abelKernel k ω=f (k⁻¹*ω):=by
    have p:0<k^2+ω^2:=add_pos_of_pos_of_nonneg (sq_pos_of_pos kp) (sq_nonneg _)
    have n:1+(k⁻¹*ω)^2≠0:=by positivity
    unfold abelKernel f;field_simp [p.ne',kp.ne',n] <;>ring
  have I:=integrable_inv_one_add_mul_sq (inv_ne_zero kp.ne')
  refine ⟨I.integrableOn.congr_fun (fun ω _=>(eq ω).symm) measurableSet_Ioi,?_⟩
  simp_rw [eq];rw [integral_comp_mul_left_Ioi f 0 (inv_pos.mpr kp),inv_inv,mul_zero]
  unfold f;rw [integral_Ioi_inv_one_add_sq,Real.arctan_zero,sub_zero,smul_eq_mul];ring

theorem finite_measured_edge {a k ω:ℝ} (an:0≤a) (hot:a<3) (kp:0<k) (wp:0<ω):
    (finiteKernel hot k (Rectangle.point 0 ω)).re=
      abelKernel k ω*(spectralWeight hot ω-boundaryValue a k/k):=by
  have n:edge ω≠0:=mul_ne_zero (Complex.ofReal_ne_zero.mpr wp.ne') Complex.I_ne_zero
  have ne:edge ω≠(k:ℂ):=by intro e;have d:=congrArg Complex.re e;simp only [edge,Complex.mul_re,Complex.I_re,Complex.ofReal_im,
    Complex.I_im,Complex.ofReal_re,zero_mul,mul_zero,sub_zero] at d;linarith
  have d:(k:ℂ)^2-(edge ω)^2=((k^2+ω^2:ℝ):ℂ):=by unfold edge;push_cast;rw [mul_pow,Complex.I_sq];ring
  have e:Rectangle.point 0 ω=edge ω:=by simp [Rectangle.point,edge]
  have v:(viscosityAmplitude hot (edge ω)).re=spectralWeight hot ω:=by
    rw [viscosityAmplitude,if_neg n,physical_spectral_weight hot wp]
    simp [edge,Complex.div_re,Complex.normSq_apply];field_simp [wp.ne'] <;>ring
  have r:viscosityAmplitude hot (k:ℂ)=(boundaryValue a k/k:ℝ):=by
    rw [viscosityAmplitude,if_neg (Complex.ofReal_ne_zero.mpr kp.ne'),analytic_equals_euclidean an hot kp,Complex.ofReal_div]
  rw [e,finite_quotient hot ne,d,←Complex.ofReal_pow,Complex.div_ofReal_re,Complex.re_ofReal_mul,Complex.sub_re,v,r,Complex.ofReal_re]
  unfold abelKernel;ring

theorem measured_once_subtracted {a:ℝ} (an:0≤a) (hot:a<3):
    OnceSubtracted (vacuumSubtracted hot) (spectralWeight hot):=by
  have budget (k:ℝ) (kp:0<k):
      IntegrableOn (fun ω=>abelKernel k ω*spectralWeight hot ω) (Ioi 0) ∧
      (∫ω in Ioi (0:ℝ),abelKernel k ω*spectralWeight hot ω)=Real.pi/2*boundaryValue a k:=by
    obtain ⟨C,cn,B,tail⟩:=finite_tail an hot kp
    obtain ⟨co,di⟩:=finite_geometry hot kp
    obtain ⟨I,Z⟩:=Quarter.vanishing cn tail co di (real_anchor an hot kp)
    let q:=fun ω:ℝ=>(finiteKernel hot k (Rectangle.point 0 ω)).re
    let h:=fun ω:ℝ=>abelKernel k ω*(boundaryValue a k/k)
    have qi:IntegrableOn q (Ioi 0):=I.re
    have hi:IntegrableOn h (Ioi 0):=(poisson_half kp).1.mul_const _
    have qz:(∫ω in Ioi (0:ℝ),q ω)=0:=(show _=(∫ω in Ioi (0:ℝ),finiteKernel hot k (Rectangle.point 0 ω)).re from integral_re I).trans Z
    have eq:EqOn (fun ω=>q ω+h ω) (fun ω=>abelKernel k ω*spectralWeight hot ω) (Ioi 0):=by
      intro ω hp;dsimp only [q,h];rw [finite_measured_edge an hot kp hp];ring
    refine ⟨(qi.add hi).congr_fun eq measurableSet_Ioi,?_⟩
    rw [←setIntegral_congr_fun measurableSet_Ioi eq,integral_add qi hi,qz,zero_add]
    unfold h;rw [integral_mul_const,(poisson_half kp).2];field_simp [kp.ne'] <;>ring
  refine ⟨fun k kp=>(budget k kp).1,?_⟩
  intro k kp;rw [static_contact_removed hot,analytic_equals_euclidean an hot kp,Complex.ofReal_re,Complex.zero_re,sub_zero,(budget k kp).2]
  field_simp [Real.pi_ne_zero]

theorem measured_abel_dispersion {a:ℝ} (an:0≤a) (hot:a<3):
    (∀k:ℝ,0<k→abelIntegral hot k=boundaryValue a k) ∧
    Tendsto (abelIntegral hot) atTop (𝓝 (3*DC.energy a/8)) ∧
    Tendsto (fun k=>k*(3*DC.energy a/8-abelIntegral hot k)) atTop (𝓝 a):=by
  let S:=measured_once_subtracted an hot
  have limits:=abel_shear_sum an hot S
  exact ⟨fun _ h=>abel_value an hot h S,limits.1,limits.2.1⟩

end AdS4CFT3.Planar.Hydro.FluidGravity.ShearUV
