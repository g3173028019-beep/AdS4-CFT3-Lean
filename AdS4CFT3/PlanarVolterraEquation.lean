import AdS4CFT3.PlanarVolterraFixed
import AdS4CFT3.PlanarChargeMixing
/-! # The constructed Volterra mode solves the *differential* Einstein–Maxwell system
The fixed point is in C⁰ on the closed exterior, then upgraded to C¹ and to the
second-order equation in flux form on the open exterior. No small-frequency
series or interior wave equation was built into the function space. -/
noncomputable section
namespace AdS4CFT3.Planar.DC
open Real Complex Filter Set MeasureTheory
open scoped Topology
lemma phase_ne(a ω u:ℝ):phase a ω u≠0:=by intro h;have e:=phase_norm a ω u;rw [h,norm_zero] at e;norm_num at e
lemma innerC{a u:ℝ}(ha:a<3)(ω:ℝ)(Y:Space)(hu:u∈Ioo (0:ℝ) 1):ContinuousAt (integrand a ω Y) u:=
  (((phaseD ha hu ω).continuousAt.mul (cropC a).ofReal.continuousAt).mul continuousAt_const).mul (liftC Y).continuousAt
lemma tailD{a u:ℝ}(ha:0≤a)(ht:a<3)(ω:ℝ)(Y:Space)(hu:u∈Ioo (0:ℝ) 1):
    HasDerivAt (tail a ω Y) (-(phase a ω u*(zeroMode a u:ℂ)*(-(b a:ℂ))*lift Y u)) u:=by
  have q:=intervalIntegral.integral_hasDerivAt_left (int_int ha ht ω Y u 1) (integrand_m ht ω Y).stronglyMeasurable.stronglyMeasurableAtFilter (innerC ht ω Y hu)
  unfold tail;apply q.congr_deriv;simp only [integrand,cropZ,clip_val ⟨hu.1.le,hu.2.le⟩]
lemma source_formula{a ω u:ℝ}(Y:Space)(hu:u∈Ico (0:ℝ) 1):
    Vsource a ω Y u=(phase a ω u)⁻¹*tail a ω Y u/((zeroMode a u^2*f a u:ℝ):ℂ):=if_pos hu
lemma sourceC{a u:ℝ}(ha:0≤a)(ht:a<3)(ω:ℝ)(Y:Space)(hu:u∈Ioo (0:ℝ) 1):ContinuousAt (Vsource a ω Y) u:=by
  have g:Continuous (fun t:ℝ=>((zeroMode a t^2*f a t:ℝ):ℂ)):=by unfold zeroMode f;fun_prop
  have n:((zeroMode a u^2*f a u:ℝ):ℂ)≠0:=by exact_mod_cast (mul_pos (sq_pos_of_pos ((hp ha ht).trans_le (bound ha hu.2.le))) (positive ht hu.1.le hu.2)).ne'
  apply ((((phaseD ht hu ω).continuousAt.inv₀ (phase_ne a ω u)).mul (tail_cont ha ht ω Y).continuousAt).div g.continuousAt n |>.congr_of_eventuallyEq)
  filter_upwards [isOpen_Ioo.mem_nhds hu] with t hh using source_formula Y ⟨hh.1.le,hh.2⟩
lemma VD{a u:ℝ}(ha:0≤a)(ht:a<3)(ω:ℝ)(Y:Space)(hu:u∈Ioo (0:ℝ) 1):
    HasDerivAt (V a ω Y) (-Vsource a ω Y u) u:=
  intervalIntegral.integral_hasDerivAt_left (src_int ha ht ω Y u 1) (source_m ha ht ω Y).stronglyMeasurable.stronglyMeasurableAtFilter (sourceC ha ht ω Y hu)
def reducedMode{a:ℝ}(ha:0≤a)(ht:a<3)(ω:ℝ):ℝ→ℂ:=lift (mode ha ht ω)
lemma modeD{a ω u:ℝ}(ha:0≤a)(ht:a<3)(hw:abs ω<radius a)(hu:u∈Ioo (0:ℝ) 1):
    HasDerivAt (reducedMode ha ht ω) (2*I*ω*Vsource a ω (mode ha ht ω) u) u:=by
  have base:=((hasDerivAt_const u (1:ℂ)).fun_sub ((VD ha ht ω (mode ha ht ω) hu).const_mul (2*I*ω)))
  apply (base.congr_of_eventuallyEq ?_).congr_deriv
  · ring
  · filter_upwards [isOpen_Ioo.mem_nhds hu] with t hh using mode_formula ha ht hw ⟨hh.1.le,hh.2.le⟩
def Yflux(a:ℝ)(Y:ℝ→ℂ)(u:ℝ):=((zeroMode a u^2*f a u:ℝ):ℂ)*deriv Y u
lemma flux_value{a ω u:ℝ}(ha:0≤a)(ht:a<3)(hw:abs ω<radius a)(hu:u∈Ioo (0:ℝ) 1):
    Yflux a (reducedMode ha ht ω) u=2*I*ω*tail a ω (mode ha ht ω) u/phase a ω u:=by
  unfold Yflux;rw [(modeD ha ht hw hu).deriv,source_formula _ ⟨hu.1.le,hu.2⟩]
  have n:((zeroMode a u^2*f a u:ℝ):ℂ)≠0:=by exact_mod_cast (mul_pos (sq_pos_of_pos ((hp ha ht).trans_le (bound ha hu.2.le))) (positive ht hu.1.le hu.2)).ne'
  field_simp [n,phase_ne a ω u] <;> ring
lemma fluxD{a ω u:ℝ}(ha:0≤a)(ht:a<3)(hw:abs ω<radius a)(hu:u∈Ioo (0:ℝ) 1):
    HasDerivAt (Yflux a (reducedMode ha ht ω))
      (-2*I*ω*((zeroMode a u:ℂ)^2*deriv (reducedMode ha ht ω) u+(zeroMode a u:ℂ)*(-(b a:ℂ))*reducedMode ha ht ω u)) u:=by
  let Y:=mode ha ht ω
  have d:=((tailD ha ht ω Y hu).const_mul (2*I*ω)).fun_div (phaseD ht hu ω) (phase_ne a ω u)
  apply (d.congr_of_eventuallyEq ?_).congr_deriv
  · rw [(modeD ha ht hw hu).deriv,source_formula _ ⟨hu.1.le,hu.2⟩]
    have n:(f a u:ℂ)≠0:=by exact_mod_cast (positive ht hu.1.le hu.2).ne'
    have q:(zeroMode a u:ℂ)≠0:=by exact_mod_cast ((hp ha ht).trans_le (bound ha hu.2.le)).ne'
    unfold reducedMode;dsimp only [Y];push_cast;field_simp [q,n,phase_ne a ω u] <;> ring
  · filter_upwards [isOpen_Ioo.mem_nhds hu] with t hh using flux_value ha ht hw hh
def psi {a:ℝ}(ha:0≤a)(ht:a<3)(ω u:ℝ):ℂ:=(zeroMode a u:ℂ)*reducedMode ha ht ω u
lemma psiD{a ω u:ℝ}(ha:0≤a)(ht:a<3)(hw:abs ω<radius a)(hu:u∈Ioo (0:ℝ) 1):
    HasDerivAt (psi ha ht ω) ((-(b a:ℂ))*reducedMode ha ht ω u+(zeroMode a u:ℂ)*deriv (reducedMode ha ht ω) u) u:=by
  unfold psi;simpa only [Function.comp_def,Complex.ofReal_neg] using (zD a u).ofReal_comp.fun_mul (modeD ha ht hw hu).differentiableAt.hasDerivAt
lemma psi_flux{a ω u:ℝ}(ha:0≤a)(ht:a<3)(hw:abs ω<radius a)(hu:u∈Ioo (0:ℝ) 1):
   (f a u:ℂ)*deriv (psi ha ht ω) u= (f a u:ℂ)*(-(b a:ℂ))*reducedMode ha ht ω u+Yflux a (reducedMode ha ht ω) u/(zeroMode a u:ℂ):=by
  rw [(psiD ha ht hw hu).deriv];unfold Yflux;push_cast
  have q:(zeroMode a u:ℂ)≠0:=by exact_mod_cast ((hp ha ht).trans_le (bound ha hu.2.le)).ne'
  field_simp [q] <;> ring
theorem solves{a ω u:ℝ}(ha:0≤a)(ht:a<3)(hw:abs ω<radius a)(hu:u∈Ioo (0:ℝ) 1):
    HasDerivAt (fun t=>(f a t:ℂ)*deriv (psi ha ht ω) t)
      (((4*a*u^2:ℝ):ℂ)*psi ha ht ω u-2*I*ω*deriv (psi ha ht ω) u) u:=by
  let Y:=reducedMode ha ht ω
  have q:(zeroMode a u:ℂ)≠0:=by exact_mod_cast ((hp ha ht).trans_le (bound ha hu.2.le)).ne'
  have d:=((((fD a u).ofReal_comp.mul_const (-(b a:ℂ))).fun_mul (modeD ha ht hw hu).differentiableAt.hasDerivAt).fun_add
    ((fluxD ha ht hw hu).fun_div (zD a u).ofReal_comp q))
  apply (d.congr_of_eventuallyEq ?_).congr_deriv
  · rw [(psiD ha ht hw hu).deriv];unfold Yflux psi
    have su:fp a u*(-b a)=4*a*u^2*zeroMode a u:=by
      have h:=((fD a u).mul_const (-b a)).unique (show HasDerivAt (fun t=>f a t*(-b a)) _ u by simpa only [(zD a _).deriv] using static ha u)
      exact h
    have ss:(fp a u:ℂ)*(-(b a:ℂ))=((4*a*u^2:ℝ):ℂ)*(zeroMode a u:ℂ):=by exact_mod_cast su
    push_cast at ss ⊢;linear_combination (norm:= (field_simp [q] <;> ring)) (reducedMode ha ht ω u)*ss
  · filter_upwards [isOpen_Ioo.mem_nhds hu] with t hh using psi_flux ha ht hw hh
end AdS4CFT3.Planar.DC
