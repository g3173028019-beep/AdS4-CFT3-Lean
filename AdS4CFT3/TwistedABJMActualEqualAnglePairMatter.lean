import AdS4CFT3.TwistedABJMActualPrincipalJointPairPotential
import AdS4CFT3.TwistedABJMActualPrincipalRadialRealTail
/-! # Equal physical chemical angle matter symmetries and self wall

For Δ_a=π/2 the actual paired microscopic kernel has
  W(−t,α)=1−W(t,α),   W(t,−α)=W(t,α),
  R(−t,α)=R(t,α),     R(t,−α)=−R(t,α).
The real kernel is strictly increasing in α and thus has its sign.
At t=0 the genuine self matter factor gives
R(0,α)=log((1+sin α)/(1−sin α)); it diverges positively at
α→π/2 from below, and negatively at the opposite wall.
These are original matter factors and principal branches, the
mechanism needed to exclude angular boundaries of the actual
paired finite-rank saddle rather than imposing an interior ansatz.
-/
noncomputable section
open scoped Classical Topology ComplexConjugate
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Set Filter

def actualEqualPrincipalAngles:Fin 4→ℝ:=fun _=>Real.pi/2

theorem actual_equal_principal_angles_balanced:
    (∑a:Fin 4,actualEqualPrincipalAngles a)=2*Real.pi:=by simp [actualEqualPrincipalAngles];ring

theorem actual_equal_principal_angles_positive:
    ∀a,0<actualEqualPrincipalAngles a∧actualEqualPrincipalAngles a<Real.pi:=by
  intro a
  unfold actualEqualPrincipalAngles
  constructor <;>linarith [Real.pi_pos]

theorem actual_equal_principal_allowed:
    actualPrincipalAllowedAngles actualEqualPrincipalAngles=Ioo (-(Real.pi/2)) (Real.pi/2):=by
  unfold actualPrincipalAllowedAngles actualPrincipalPairedLower actualPrincipalPairedUpper actualEqualPrincipalAngles
  rw [show Real.pi/2-Real.pi= -(Real.pi/2) by ring,show Real.pi-Real.pi/2=Real.pi/2 by ring]
  simp

theorem actual_equal_angle_log_edge_explicit(s:ℂ):
    actualPrincipalLogEdge actualEqualPrincipalAngles s=
      2*Complex.log (1-Complex.exp s*I)-2*Complex.log (1+Complex.exp s*I):=by
  have A:Complex.exp (I*(Real.pi/2:ℝ))=I:=by
    rw [mul_comm,Complex.ofReal_div]
    simpa only [Complex.ofReal_ofNat] using Complex.exp_pi_div_two_mul_I
  have B:Complex.exp (-(I*(Real.pi/2:ℝ)))= -I:=by
    rw [Complex.exp_neg,A]
    simp
  change Complex.log (1-Complex.exp (s+I*(Real.pi/2:ℝ)))+
    Complex.log (1-Complex.exp (s+I*(Real.pi/2:ℝ)))-
    Complex.log (1-Complex.exp (s-I*(Real.pi/2:ℝ)))-
    Complex.log (1-Complex.exp (s-I*(Real.pi/2:ℝ)))=_
  rw [show s-I*(Real.pi/2:ℝ)=s+ -(I*(Real.pi/2:ℝ)) by ring]
  simp only [Complex.exp_add,A,B,mul_neg,sub_neg_eq_add]
  ring

theorem actual_equal_angle_log_edge_conjugate(s:ℂ)(S:actualPrincipalEdgeStrip actualEqualPrincipalAngles s):
    actualPrincipalLogEdge actualEqualPrincipalAngles (conj s)= -conj (actualPrincipalLogEdge actualEqualPrincipalAngles s):=by
  have Signs:=actual_principal_edge_sign_strict actualEqualPrincipalAngles s S
  have A:Complex.exp (I*(Real.pi/2:ℝ))=I:=by
    rw [mul_comm,Complex.ofReal_div]
    simpa only [Complex.ofReal_ofNat] using Complex.exp_pi_div_two_mul_I
  have P:0<(Complex.exp s*I).im:=by
    have E:=Signs.2.2.1
    change 0<(Complex.exp (s+I*(Real.pi/2:ℝ))).im at E
    rwa [Complex.exp_add,A] at E
  have H1:(1-Complex.exp s*I).arg≠Real.pi:=by
    intro E
    have F:=(Complex.arg_eq_pi_iff.mp E).2
    rw [Complex.sub_im,Complex.one_im,zero_sub] at F
    linarith
  have H2:(1+Complex.exp s*I).arg≠Real.pi:=by
    intro E
    have F:=(Complex.arg_eq_pi_iff.mp E).2
    rw [Complex.add_im,Complex.one_im,zero_add] at F
    linarith
  rw [actual_equal_angle_log_edge_explicit,actual_equal_angle_log_edge_explicit]
  have B1:1-Complex.exp (conj s)*I=conj (1+Complex.exp s*I):=by
    rw [Complex.exp_conj,map_add,map_one,map_mul,Complex.conj_I];ring
  have B2:1+Complex.exp (conj s)*I=conj (1-Complex.exp s*I):=by
    rw [Complex.exp_conj,map_sub,map_one,map_mul,Complex.conj_I];ring
  rw [B1,B2,Complex.log_conj _ H2,Complex.log_conj _ H1,map_sub,map_mul,map_mul]
  rw [show conj (2:ℂ)=(2:ℂ) by rw [show (2:ℂ)=1+1 by norm_num,map_add,map_one]]
  ring

theorem actual_equal_angle_matter_sign_symmetry(t α:ℝ)(A:α∈actualPrincipalAllowedAngles actualEqualPrincipalAngles):
    actualFixedAnglePhaseOccupancy actualEqualPrincipalAngles (-α) t=actualFixedAnglePhaseOccupancy actualEqualPrincipalAngles α t∧
    actualPrincipalRealMatter actualEqualPrincipalAngles t (-α)= -actualPrincipalRealMatter actualEqualPrincipalAngles t α:=by
  have E:=actual_equal_angle_log_edge_conjugate (actualFixedAngleLogPoint α t)
    ((actual_allowed_angle_strip _ _ _).mpr A)
  have H:conj (actualFixedAngleLogPoint α t)=actualFixedAngleLogPoint (-α) t:=by
    unfold actualFixedAngleLogPoint
    simp [map_add,map_mul,Complex.conj_I] <;>ring
  rw [H] at E
  have I:=congrArg Complex.im E
  have R:=congrArg Complex.re E
  simp only [Complex.neg_im,Complex.conj_im,neg_neg] at I
  simp only [Complex.neg_re,Complex.conj_re] at R
  exact ⟨by unfold actualFixedAnglePhaseOccupancy;rw [I],R⟩

theorem actual_equal_angle_matter_radial_symmetry(t α:ℝ)(A:α∈actualPrincipalAllowedAngles actualEqualPrincipalAngles):
    actualFixedAnglePhaseOccupancy actualEqualPrincipalAngles α (-t)=1-actualFixedAnglePhaseOccupancy actualEqualPrincipalAngles α t∧
    actualPrincipalRealMatter actualEqualPrincipalAngles (-t) α=actualPrincipalRealMatter actualEqualPrincipalAngles t α:=by
  let s:=actualFixedAngleLogPoint α t
  have S:actualPrincipalEdgeStrip actualEqualPrincipalAngles s:=(actual_allowed_angle_strip _ _ _).mpr A
  have Ref:actualPrincipalReflectedAngles actualEqualPrincipalAngles=actualEqualPrincipalAngles:=by funext u;fin_cases u <;>rfl
  have E:=actual_principal_matter_reciprocal_phase actualEqualPrincipalAngles s actual_equal_principal_angles_balanced S
  have R:=actual_principal_matter_reciprocal_real actualEqualPrincipalAngles s S
  rw [Ref] at E R
  have F: -s=actualFixedAngleLogPoint (-α) (-t):=by unfold s actualFixedAngleLogPoint;push_cast;ring
  rw [F] at E R
  have A':-α∈actualPrincipalAllowedAngles actualEqualPrincipalAngles:=by
    rw [actual_equal_principal_allowed] at A ⊢
    exact ⟨by linarith [A.2],by linarith [A.1]⟩
  obtain ⟨I',R'⟩:=actual_equal_angle_matter_sign_symmetry (-t) α A
  constructor
  · unfold actualFixedAnglePhaseOccupancy at I' ⊢
    change (actualPrincipalLogEdge actualEqualPrincipalAngles (actualFixedAngleLogPoint α t)).im+
      (actualPrincipalLogEdge actualEqualPrincipalAngles (actualFixedAngleLogPoint (-α) (-t))).im= -2*Real.pi at E
    have p:2*Real.pi≠0:=by positivity
    field_simp [p] at I' ⊢
    linarith
  · unfold actualPrincipalRealMatter at R' ⊢
    change (actualPrincipalLogEdge actualEqualPrincipalAngles (actualFixedAngleLogPoint α t)).re+
      (actualPrincipalLogEdge actualEqualPrincipalAngles (actualFixedAngleLogPoint (-α) (-t))).re=0 at R
    linarith

theorem actual_equal_angle_real_zero(t:ℝ):
    actualPrincipalRealMatter actualEqualPrincipalAngles t 0=0:=by
  have A:(0:ℝ)∈actualPrincipalAllowedAngles actualEqualPrincipalAngles:=by
    rw [actual_equal_principal_allowed];exact ⟨by linarith [Real.pi_pos],by linarith [Real.pi_pos]⟩
  have E:=(actual_equal_angle_matter_sign_symmetry t 0 A).2
  rw [neg_zero] at E
  linarith

theorem actual_equal_angle_real_nonnegative(t α:ℝ)(A:α∈actualPrincipalAllowedAngles actualEqualPrincipalAngles)(H:0≤α):
    0≤actualPrincipalRealMatter actualEqualPrincipalAngles t α:=by
  have Z:(0:ℝ)∈actualPrincipalAllowedAngles actualEqualPrincipalAngles:=by
    rw [actual_equal_principal_allowed];exact ⟨by linarith [Real.pi_pos],by linarith [Real.pi_pos]⟩
  have E:=(actual_principal_real_matter_angle_strict actualEqualPrincipalAngles t).monotoneOn Z A H
  rwa [actual_equal_angle_real_zero] at E

theorem actual_equal_angle_self_real_formula(α:ℝ)(A:α∈actualPrincipalAllowedAngles actualEqualPrincipalAngles):
    actualPrincipalRealMatter actualEqualPrincipalAngles 0 α=Real.log ((1+Real.sin α)/(1-Real.sin α)):=by
  rw [actual_equal_principal_allowed] at A
  let s:=actualFixedAngleLogPoint α 0
  unfold actualPrincipalRealMatter
  change (actualPrincipalLogEdge actualEqualPrincipalAngles s).re=_
  rw [actual_equal_angle_log_edge_explicit]
  have eRe:(Complex.exp s*I).re= -Real.sin α:=by simp [s,actualFixedAngleLogPoint,Complex.mul_re,Complex.exp_im,Complex.exp_re]
  have eIm:(Complex.exp s*I).im=Real.cos α:=by simp [s,actualFixedAngleLogPoint,Complex.mul_im,Complex.exp_im,Complex.exp_re]
  have X:‖1-Complex.exp s*I‖^2=2*(1+Real.sin α):=by
    rw [←Complex.normSq_eq_norm_sq,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,Complex.one_re,Complex.one_im,eRe,eIm]
    nlinarith [Real.sin_sq_add_cos_sq α]
  have Y:‖1+Complex.exp s*I‖^2=2*(1-Real.sin α):=by
    rw [←Complex.normSq_eq_norm_sq,Complex.normSq_apply,Complex.add_re,Complex.add_im,Complex.one_re,Complex.one_im,eRe,eIm]
    nlinarith [Real.sin_sq_add_cos_sq α]
  have C:0<Real.cos α:=Real.cos_pos_of_mem_Ioo A
  have P:0<1+Real.sin α:=by
    have S:=Real.sin_sq_add_cos_sq α
    nlinarith [Real.sin_le_one α,Real.neg_one_le_sin α,sq_pos_of_pos C]
  have Q:0<1-Real.sin α:=by
    nlinarith [Real.sin_sq_add_cos_sq α,Real.sin_le_one α,Real.neg_one_le_sin α,sq_pos_of_pos C]
  have NX:‖1-Complex.exp s*I‖≠0:=by intro h;rw [h,zero_pow (by norm_num)] at X;linarith
  have NY:‖1+Complex.exp s*I‖≠0:=by intro h;rw [h,zero_pow (by norm_num)] at Y;linarith
  have LX:=congrArg Real.log X
  have LY:=congrArg Real.log Y
  rw [Real.log_pow,Real.log_mul (by norm_num) P.ne'] at LX
  rw [Real.log_pow,Real.log_mul (by norm_num) Q.ne'] at LY
  simp only [Complex.sub_re,Complex.mul_re,Complex.log_re]
  norm_num at LX LY ⊢
  rw [Real.log_div P.ne' Q.ne']
  linarith

theorem actual_equal_angle_self_real_arbitrarily_large(M:ℝ)(a0:ℝ)(A:a0<Real.pi/2):
    ∃a:ℝ,a0<a∧0<a∧a<Real.pi/2∧M<actualPrincipalRealMatter actualEqualPrincipalAngles 0 a:=by
  have p:0<Real.pi/2:=by positivity
  have L:Tendsto (fun a:ℝ=>Real.sin a) (𝓝[<] (Real.pi/2)) (𝓝 1):=by
    simpa only [Real.sin_pi_div_two] using (Real.continuous_sin.continuousAt (x:=Real.pi/2)).mono_left nhdsWithin_le_nhds
  let C:=Real.exp M
  have C0:0<C:=Real.exp_pos _
  have D:(C-1)/(C+1)<1:=(div_lt_iff₀ (by linarith:C+1>0)).mpr (by linarith)
  have Near:∀ᶠa in 𝓝[<] (Real.pi/2),(C-1)/(C+1)<Real.sin a:=L.eventually (eventually_gt_nhds D)
  have A1:∀ᶠa in 𝓝[<] (Real.pi/2),a0<a:=(eventually_gt_nhds A).filter_mono nhdsWithin_le_nhds
  have A2:∀ᶠa in 𝓝[<] (Real.pi/2),0<a:=(eventually_gt_nhds p).filter_mono nhdsWithin_le_nhds
  have A3:∀ᶠa in 𝓝[<] (Real.pi/2),a<Real.pi/2:=self_mem_nhdsWithin
  obtain ⟨a,E,A1',A2',A3'⟩:=(Near.and (A1.and (A2.and A3))).exists
  refine ⟨a,A1',A2',A3',?_⟩
  have S:a∈actualPrincipalAllowedAngles actualEqualPrincipalAngles:=by rw [actual_equal_principal_allowed];exact ⟨by linarith,A3'⟩
  rw [actual_equal_angle_self_real_formula a S]
  have L0:0<1-Real.sin a:=sub_pos.mpr (by
    have E:=Real.strictMonoOn_sin (show a∈Icc (-(Real.pi/2)) (Real.pi/2) from ⟨by linarith,A3'.le⟩)
      (show Real.pi/2∈Icc (-(Real.pi/2)) (Real.pi/2) from ⟨by linarith,le_rfl⟩) A3'
    simpa using E)
  have G:C<(1+Real.sin a)/(1-Real.sin a):=by
    have B:0<C+1:=by linarith
    have F: C-1<Real.sin a*(C+1):=(div_lt_iff₀ B).mp E
    exact (lt_div_iff₀ L0).mpr (by nlinarith)
  have H:=Real.log_lt_log C0 G
  simpa [C,Real.log_exp] using H

#print axioms actual_equal_angle_matter_radial_symmetry
#print axioms actual_equal_angle_self_real_arbitrarily_large
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
