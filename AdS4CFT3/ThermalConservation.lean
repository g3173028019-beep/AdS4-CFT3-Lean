import AdS4CFT3.ThermalFieldRegular
import Mathlib.Analysis.Calculus.MeanValue

/-! The Lorentzian radial Klein–Gordon current, positive inward. Its
conservation follows from the real-frequency equation, not from an assumed
unitarity or positivity axiom for the boundary thermal theory. -/
namespace AdS4CFT3.Scalar.Thermal
open Complex Real Filter Set
open scoped Topology
noncomputable section

def symArea (z w:ℂ):ℝ:=z.re*w.im-z.im*w.re
lemma area_self (z:ℂ):symArea z z=0:=by unfold symArea;ring
lemma area_right_add (z v w:ℂ):symArea z (v+w)=symArea z v+symArea z w:=by simp[symArea];ring
lemma area_right_sub (z v w:ℂ):symArea z (v-w)=symArea z v-symArea z w:=by simp[symArea];ring
lemma area_right_real (z v:ℂ)(a:ℝ):symArea z ((a:ℂ)*v)=a*symArea z v:=by simp[symArea,Complex.mul_re,Complex.mul_im];ring
lemma area_zero (z:ℂ):symArea z 0=0:=by simp[symArea]
lemma area_product (v w dv dw:ℂ):
    symArea (v*w) (dv*w+v*dw)=Complex.normSq w*symArea v dv+Complex.normSq v*symArea w dw:=by
  simp [symArea,Complex.mul_re,Complex.mul_im,Complex.normSq_apply];ring

lemma area_deriv {F G:ℝ→ℂ}{v w:ℂ}{u:ℝ}(hf:HasDerivAt F v u)(hg:HasDerivAt G w u):
    HasDerivAt (fun t=>symArea (F t) (G t)) (symArea v (G u)+symArea (F u) w) u:=by
  have fr:=Complex.reCLM.hasFDerivAt.comp_hasDerivAt u hf;have fi:=Complex.imCLM.hasFDerivAt.comp_hasDerivAt u hf
  have gr:=Complex.reCLM.hasFDerivAt.comp_hasDerivAt u hg;have gi:=Complex.imCLM.hasFDerivAt.comp_hasDerivAt u hg
  apply ((fr.fun_mul gi).sub (fi.fun_mul gr)).congr_deriv
  simp only[Function.comp_apply,Complex.reCLM_apply,Complex.imCLM_apply,symArea];ring

/-- 2(1−u)u^(−1/2) is −r²(r²−1)du/dr in the exterior. -/
def fluxWeight (u:ℝ):ℝ:=2*(1-u)*u^(-1/2:ℝ)
def inwardFlux (F:ℝ→ℂ)(u:ℝ):ℝ:=fluxWeight u*symArea (F u) (deriv F u)

lemma fluxWeight_deriv {u:ℝ}(hu:0<u):HasDerivAt fluxWeight (-(1+u)/u*u^(-1/2:ℝ)) u:=by
  have H:HasDerivAt (fun t:ℝ=>1-t) (-1) u:=by convert (hasDerivAt_const u (1:ℝ)).sub (hasDerivAt_id u) using 1 <;> first|rfl|norm_num
  apply ((H.const_mul 2).fun_mul (Real.hasDerivAt_rpow_const (p:=(-1/2:ℝ)) (Or.inl hu.ne'))).congr_deriv
  rw[Real.rpow_sub hu,Real.rpow_one];field_simp[hu.ne'] <;> ring

lemma real_ode_area {F:ℝ→ℂ}{u ω mu lam:ℝ}(H:compactKG (ω:ℂ) mu lam F u=0):
    u*(1-u)*symArea (F u) (deriv (deriv F) u)=(1+u)/2*symArea (F u) (deriv F u):=by
  let V:=ω^2/(4*(1-u))-lam/4-mu/(4*u)
  have W:((u*(1-u):ℝ):ℂ)*deriv (deriv F) u-(((1+u)/2:ℝ):ℂ)*deriv F u+(V:ℂ)*F u=0:=by unfold V;push_cast;exact H
  have Y:=congrArg (symArea (F u)) W
  rw[area_right_add,area_right_sub,area_right_real,area_right_real,area_right_real,area_self,area_zero] at Y
  linarith

theorem conserved_at {F:ℝ→ℂ}{u ω mu lam:ℝ}(hu:u∈Ioo 0 1)(hF:DifferentiableAt ℝ F u)(h2:DifferentiableAt ℝ (deriv F) u)
    (H:compactKG (ω:ℂ) mu lam F u=0):HasDerivAt (inwardFlux F) 0 u:=by
  have A:=area_deriv hF.hasDerivAt h2.hasDerivAt;rw[area_self,zero_add] at A
  apply ((fluxWeight_deriv hu.1).fun_mul A).congr_deriv
  have Y:=real_ode_area H;unfold fluxWeight;field_simp [hu.1.ne'];linear_combination (2*u^(-(1/2):ℝ))*Y

theorem conserved_on {F:ℝ→ℂ}(ω mu lam:ℝ)(hF:∀u∈Ioo 0 1,DifferentiableAt ℝ F u ∧ DifferentiableAt ℝ (deriv F) u)
    (H:∀u∈Ioo 0 1,compactKG (ω:ℂ) mu lam F u=0):∃J:ℝ,∀u∈Ioo 0 1,inwardFlux F u=J:=by
  have T(u:ℝ)(hu:u∈Ioo 0 1):=conserved_at hu (hF u hu).1 (hF u hu).2 (H u hu)
  exact isOpen_Ioo.exists_is_const_of_deriv_eq_zero isPreconnected_Ioo (fun u hu=>(T u hu).differentiableAt.differentiableWithinAt) (fun u hu=>(T u hu).deriv)

/-- The same incoming construction extends to every real frequency in the
window; both radial jets exist there. -/
theorem real_axis_field {s:ℝ}(xi ω:ℝ)(hs:0<s)(hS:s<1):
    (∀u∈Ioo 0 1,DifferentiableAt ℝ (thermalField s xi (ω:ℂ)) u ∧ DifferentiableAt ℝ (deriv (thermalField s xi (ω:ℂ))) u) ∧
    (∀u∈Ioo 0 1,compactKG (ω:ℂ) (thermalMass s) (angularSpec xi) (thermalField s xi (ω:ℂ)) u=0):=by
  obtain ⟨A,B⟩:=upper_real_parts s xi (ω:ℂ)
  have ha:0≤(aMode s xi (ω:ℂ)).re:=by rw[A];simp;linarith
  have hb:0<(bMode s xi (ω:ℂ)).re:=by rw[B];simp;linarith
  let E:=eulerMode (aMode s xi (ω:ℂ)) (bMode s xi (ω:ℂ)) s
  have h(v:ℝ)(hv:0<v):DifferentiableAt ℝ E v ∧ DifferentiableAt ℝ (deriv E) v:=⟨(euler_jets ha hb hs hv).1.differentiableAt,(euler_jets ha hb hs hv).2.differentiableAt⟩
  constructor
  · intro u hu;exact weighted_regular _ _ E (fun v hv=>(h v hv.1).1) hu (h u hu.1).2
  · intro u hu;have D:=compact_gauss (ω:ℂ) s xi E hu (fun v hv=>(h v hv.1).1) (h u hu.1).2
    unfold thermalField;change compactKG _ _ _ (fun v=>radialWeight _ _ v*E v) u=0;rw[D];change _*forwardGauss (aMode s xi (ω:ℂ)) (bMode s xi (ω:ℂ)) _ _ _=0;rw[euler_gauss ha hb hs hu.1,mul_zero]

#print axioms conserved_on
#print axioms real_axis_field
end
end AdS4CFT3.Scalar.Thermal
