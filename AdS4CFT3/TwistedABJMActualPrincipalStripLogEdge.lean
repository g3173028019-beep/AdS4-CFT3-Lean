import AdS4CFT3.TwistedABJMActualPairedProfileLinkMargin
import AdS4CFT3.TwistedABJMActualBalancedChemicalEdgeResponse
import Mathlib.Analysis.Complex.RealDeriv
/-! # Genuine four-chemical log edge on the convex principal strip

Take chemical angles in radians and use the literal normalized
factors of the original ABJM rational score. The lower oriented
phases are s.im−Δ₀,s.im−Δ₁ in (−π,0), upper phases s.im+Δ₂,
s.im+Δ₃ in (0,π). These four strict linear inequalities give an
open convex unwrapped strip. Each factor 1−letter has nonzero
imaginary part and avoids the actual principal logarithm cut.
Exponential of the resulting log edge equals the genuine matter
factor; its complex derivative is exactly the original tangent
edge, strictly dissipative. No replacement model or equal-angle
specialization is used.
-/
noncomputable section
open scoped Classical Topology
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex

def actualPrincipalEdgeStrip(θ:Fin 4→ℝ)(s:ℂ):Prop:=
  (0<θ 0-s.im∧θ 0-s.im<Real.pi)∧(0<θ 1-s.im∧θ 1-s.im<Real.pi)∧
  (0<s.im+θ 2∧s.im+θ 2<Real.pi)∧(0<s.im+θ 3∧s.im+θ 3<Real.pi)

def actualPrincipalLogLetter(θ:Fin 4→ℝ)(s:ℂ)(a:Fin 4):ℂ:=
  if a.val<2 then Complex.exp (s-I*(θ a:ℂ)) else Complex.exp (s+I*(θ a:ℂ))

def actualPrincipalLogEdge(θ:Fin 4→ℝ)(s:ℂ):ℂ:=
  Complex.log (1-actualPrincipalLogLetter θ s 2)+Complex.log (1-actualPrincipalLogLetter θ s 3)-
    Complex.log (1-actualPrincipalLogLetter θ s 0)-Complex.log (1-actualPrincipalLogLetter θ s 1)

theorem actual_principal_log_letter_normalized(θ:Fin 4→ℝ)(s:ℂ)(a:Fin 4):
    actualPrincipalLogLetter θ s a=normalizedLetter (actualPhysicalAngleFugacity θ) (Complex.exp s) a:=by
  fin_cases a <;>
    simp [actualPrincipalLogLetter,actualPhysicalAngleFugacity,normalizedLetter,Complex.exp_sub,Complex.exp_add,mul_comm]

theorem actual_principal_log_letter_imaginary(θ:Fin 4→ℝ)(s:ℂ)(a:Fin 4):
    (actualPrincipalLogLetter θ s a).im=
      Real.exp s.re*Real.sin (if a.val<2 then s.im-θ a else s.im+θ a):=by
  fin_cases a <;>simp [actualPrincipalLogLetter,Complex.exp_im,Complex.mul_re,Complex.mul_im]

theorem actual_principal_edge_sign_strict(θ:Fin 4→ℝ)(s:ℂ)(H:actualPrincipalEdgeStrip θ s):
    (actualPrincipalLogLetter θ s 0).im<0∧(actualPrincipalLogLetter θ s 1).im<0∧
      0<(actualPrincipalLogLetter θ s 2).im∧0<(actualPrincipalLogLetter θ s 3).im:=by
  have en:0<Real.exp s.re:=Real.exp_pos _
  have S0:=Real.sin_pos_of_pos_of_lt_pi H.1.1 H.1.2
  have S1:=Real.sin_pos_of_pos_of_lt_pi H.2.1.1 H.2.1.2
  have S2:=Real.sin_pos_of_pos_of_lt_pi H.2.2.1.1 H.2.2.1.2
  have S3:=Real.sin_pos_of_pos_of_lt_pi H.2.2.2.1 H.2.2.2.2
  simp only [actual_principal_log_letter_imaginary]
  change Real.exp s.re*Real.sin (s.im-θ 0)<0∧Real.exp s.re*Real.sin (s.im-θ 1)<0∧
    0<Real.exp s.re*Real.sin (s.im+θ 2)∧0<Real.exp s.re*Real.sin (s.im+θ 3)
  rw [show s.im-θ 0= -(θ 0-s.im) by ring,show s.im-θ 1= -(θ 1-s.im) by ring,
    Real.sin_neg,Real.sin_neg]
  exact ⟨mul_neg_of_pos_of_neg en (neg_neg_of_pos S0),mul_neg_of_pos_of_neg en (neg_neg_of_pos S1),
    mul_pos en S2,mul_pos en S3⟩

theorem actual_principal_log_letter_not_real(θ:Fin 4→ℝ)(s:ℂ)(H:actualPrincipalEdgeStrip θ s)(a:Fin 4):
    (actualPrincipalLogLetter θ s a).im≠0:=by
  have P:=actual_principal_edge_sign_strict θ s H
  fin_cases a
  · exact P.1.ne
  · exact P.2.1.ne
  · exact P.2.2.1.ne'
  · exact P.2.2.2.ne'

theorem actual_principal_log_letter_cut(θ:Fin 4→ℝ)(s:ℂ)(H:actualPrincipalEdgeStrip θ s)(a:Fin 4):
    1-actualPrincipalLogLetter θ s a∈Complex.slitPlane:=by
  rw [Complex.mem_slitPlane_iff]
  right
  simpa only [Complex.sub_im,Complex.one_im,zero_sub,neg_ne_zero] using
    actual_principal_log_letter_not_real θ s H a

theorem actual_principal_log_letter_nonzero_factor(θ:Fin 4→ℝ)(s:ℂ)(H:actualPrincipalEdgeStrip θ s)(a:Fin 4):
    1-actualPrincipalLogLetter θ s a≠0:=by
  intro e
  have h:=congrArg Complex.im e
  simp at h
  exact actual_principal_log_letter_not_real θ s H a h

theorem actual_principal_log_edge_regular(θ:Fin 4→ℝ)(s:ℂ)(H:actualPrincipalEdgeStrip θ s):
    regular (actualPhysicalAngleFugacity θ) (Complex.exp s):=by
  let Y:=actualPhysicalAngleFugacity θ
  let r:=Complex.exp s
  have ny(a:Fin 4):Y a≠0:=Complex.exp_ne_zero _
  have A(a:Fin 4):1-normalizedLetter Y r a≠0:=by
    rw [←actual_principal_log_letter_normalized]
    exact actual_principal_log_letter_nonzero_factor θ s H a
  have d0:Y 0-r≠0:=by
    intro h;apply A 0
    change 1-r/Y 0=0
    rw [←sub_eq_zero.mp h,div_self (ny _),sub_self]
  have d1:Y 1-r≠0:=by
    intro h;apply A 1
    change 1-r/Y 1=0
    rw [←sub_eq_zero.mp h,div_self (ny _),sub_self]
  exact ⟨mul_ne_zero (A 2) (A 3),mul_ne_zero d0 d1⟩

theorem actual_principal_log_edge_exp(θ:Fin 4→ℝ)(s:ℂ)(H:actualPrincipalEdgeStrip θ s):
    Complex.exp (actualPrincipalLogEdge θ s)=matter (actualPhysicalAngleFugacity θ) (Complex.exp s):=by
  have F(a:Fin 4):1-actualPrincipalLogLetter θ s a≠0:=actual_principal_log_letter_nonzero_factor θ s H a
  unfold actualPrincipalLogEdge
  rw [Complex.exp_sub,Complex.exp_sub,Complex.exp_add,Complex.exp_log (F 2),Complex.exp_log (F 3),
    Complex.exp_log (F 0),Complex.exp_log (F 1)]
  simp only [actual_principal_log_letter_normalized]
  rw [actual_normalized_matter_factorization (actualPhysicalAngleFugacity θ) (Complex.exp s) (fun a=>Complex.exp_ne_zero (I*(θ a:ℂ)))]
  unfold normalizedMatterFactor
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

theorem actual_principal_log_factor_deriv(c s:ℂ)(H:1-Complex.exp (s+c)∈Complex.slitPlane):
    HasDerivAt (fun w:ℂ=>Complex.log (1-Complex.exp (w+c))) (-(chiralSlope (Complex.exp (s+c)))) s:=by
  have D:HasDerivAt (fun w:ℂ=>Complex.exp (w+c)) (Complex.exp (s+c)) s:=by
    simpa only [Function.comp_def,mul_one,id_eq] using (Complex.hasDerivAt_exp (s+c)).comp s ((hasDerivAt_id' s).add_const c)
  simpa only [chiralSlope,neg_div] using (D.const_sub 1).clog H

theorem actual_principal_log_edge_deriv(θ:Fin 4→ℝ)(s:ℂ)(H:actualPrincipalEdgeStrip θ s):
    HasDerivAt (actualPrincipalLogEdge θ) (tangentEdge (actualPhysicalAngleFugacity θ) (Complex.exp s)) s:=by
  have A0:1-Complex.exp (s+-(I*(θ 0:ℂ)))∈Complex.slitPlane:=by
    simpa [actualPrincipalLogLetter,sub_eq_add_neg] using actual_principal_log_letter_cut θ s H 0
  have A1:1-Complex.exp (s+-(I*(θ 1:ℂ)))∈Complex.slitPlane:=by
    simpa [actualPrincipalLogLetter,sub_eq_add_neg] using actual_principal_log_letter_cut θ s H 1
  have A2:1-Complex.exp (s+I*(θ 2:ℂ))∈Complex.slitPlane:=by
    exact actual_principal_log_letter_cut θ s H 2
  have A3:1-Complex.exp (s+I*(θ 3:ℂ))∈Complex.slitPlane:=by
    exact actual_principal_log_letter_cut θ s H 3
  have D0:=actual_principal_log_factor_deriv _ _ A0
  have D1:=actual_principal_log_factor_deriv _ _ A1
  have D2:=actual_principal_log_factor_deriv _ _ A2
  have D3:=actual_principal_log_factor_deriv _ _ A3
  have Der:=((D2.add D3).sub D0).sub D1
  have E:-(chiralSlope (Complex.exp (s+I*(θ 2:ℂ))))+ -(chiralSlope (Complex.exp (s+I*(θ 3:ℂ))))-
      -(chiralSlope (Complex.exp (s+-(I*(θ 0:ℂ)))))-
      -(chiralSlope (Complex.exp (s+-(I*(θ 1:ℂ)))))=
      tangentEdge (actualPhysicalAngleFugacity θ) (Complex.exp s):=by
    rw [actual_slope_orientations _ _ (actual_principal_log_edge_regular θ s H) (fun _=>Complex.exp_ne_zero _)]
    unfold fourSlope orientationDifference
    simp_rw [←actual_principal_log_letter_normalized]
    simp [actualPrincipalLogLetter,sub_eq_add_neg]
    ring
  rw [←E]
  convert Der using 1
  funext w
  simp [actualPrincipalLogEdge,actualPrincipalLogLetter,sub_eq_add_neg]

theorem actual_principal_log_edge_strict_dissipation(θ:Fin 4→ℝ)(s:ℂ)(H:actualPrincipalEdgeStrip θ s):
    0< -(tangentEdge (actualPhysicalAngleFugacity θ) (Complex.exp s)).im:=by
  have ny:∀a,actualPhysicalAngleFugacity θ a≠0:=fun _=>Complex.exp_ne_zero _
  have P:=actual_principal_edge_sign_strict θ s H
  rw [actual_oriented_slope_dissipation _ _ (actual_principal_log_edge_regular θ s H) ny]
  simp_rw [←actual_principal_log_letter_normalized]
  have dp(a:Fin 4):0<Complex.normSq (1-actualPrincipalLogLetter θ s a):=
    Complex.normSq_pos.mpr (actual_principal_log_letter_nonzero_factor θ s H a)
  exact add_pos (add_pos (add_pos (div_pos (neg_pos.mpr P.1) (dp 0))
    (div_pos (neg_pos.mpr P.2.1) (dp 1))) (div_pos P.2.2.1 (dp 2)))
    (div_pos P.2.2.2 (dp 3))

#print axioms actual_principal_log_edge_exp
#print axioms actual_principal_log_edge_deriv
#print axioms actual_principal_log_edge_strict_dissipation
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
