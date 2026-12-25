import AdS4CFT3.ThermalQuotientLandau

/-! A local scalar-hair bifurcation at a prescribed real Robin coupling.
For stabilizing g>0 the constructed horizon-regular family has exactly
the zero profile and two opposite nonzero amplitudes on a quantitative
small-amplitude interval. This is a probe branch on a fixed metric. -/
namespace AdS4CFT3.Scalar.Thermal
open Real Complex Set Filter MeasureTheory
open scoped Topology
noncomputable section

def qWindow:ℝ:=(256*qOperatorCap)⁻¹
lemma qWindow_pos:0<qWindow:=inv_pos.mpr (mul_pos (by norm_num) qOperatorCap_pos)
lemma qWindow_scale:qWindow*qOperatorCap=1/256:=by unfold qWindow;field_simp[qOperatorCap_pos.ne']
lemma qSmall_of_window {t:ℝ}(T:t∈Icc 0 qWindow):qSmall t:=by
  unfold qSmall;rw[abs_of_nonneg T.1];have A:=mul_le_mul_of_nonneg_right T.2 qOperatorCap_pos.le;rw[qWindow_scale] at A;linarith
lemma qDeficit_cont:ContinuousOn qDeficit (Icc 0 qWindow):=continuousOn_id.mul (qCoeff_cont_small.mono (fun _ T=>qSmall_of_window T))
lemma qDeficit_growth {s t:ℝ}(S:s∈Icc 0 qWindow)(T:t∈Icc 0 qWindow)(U:s≤t):
    (1/8:ℝ)*qQuarticOverlap*(t-s)≤qDeficit t-qDeficit s:=by
  have D:=sub_nonneg.mpr U;have I:=qQuartic_positive
  have A:=qCoeff_lip (qSmall_of_window T) (qSmall_of_window S);rw[abs_of_nonneg D] at A
  have J:=mul_le_mul_of_nonneg_left (qCoeff_lower (qSmall_of_window T)) D
  have M:=mul_le_mul_of_nonneg_left (abs_le.mp A).1 S.1
  have B:=mul_le_mul_of_nonneg_right S.2 qOperatorCap_pos.le;rw[qWindow_scale] at B
  have C:=mul_le_mul_of_nonneg_right B (mul_nonneg I.le D)
  unfold qDeficit;nlinarith [mul_nonneg I.le D]
lemma qDeficit_strict:StrictMonoOn qDeficit (Icc 0 qWindow):=by
  intro s S t T U;have H:=qDeficit_growth S T U.le;linarith [mul_pos (mul_pos (by norm_num:0<(1/8:ℝ)) qQuartic_positive) (sub_pos.mpr U)]
lemma qDeficit_zero:qDeficit 0=0:=by simp[qDeficit]
lemma qDeficit_end:0<qDeficit qWindow:=by rw[←qDeficit_zero];exact qDeficit_strict (left_mem_Icc.mpr qWindow_pos.le) (right_mem_Icc.mpr qWindow_pos.le) qWindow_pos
lemma qDeficit_parameter {δ:ℝ}(D:0<δ)(E:δ<qDeficit qWindow):
    ∃!t:ℝ,t∈Ioo 0 qWindow ∧ qDeficit t=δ:=by
  have V:δ∈Icc (qDeficit 0) (qDeficit qWindow):=⟨by rw[qDeficit_zero];exact D.le,E.le⟩
  obtain ⟨t,T,Q⟩:=intermediate_value_Icc qWindow_pos.le qDeficit_cont V
  have P:0<t:=lt_of_le_of_ne T.1 (by rintro rfl;rw[qDeficit_zero] at Q;linarith)
  have M:t<qWindow:=lt_of_le_of_ne T.2 (by rintro rfl;linarith)
  exact ⟨t,⟨⟨P,M⟩,Q⟩,fun s S=>qDeficit_strict.injOn ⟨S.1.1.le,S.1.2.le⟩ T (S.2.trans Q.symm)⟩
lemma qFullField_sign (α t u:ℝ):qFullField (-α) t u= -qFullField α t u:=by unfold qFullField;ring
theorem prescribed_robin_pitchfork {μ κ g:ℝ}(G:0<g)(D:κ<qCritical μ)(E:qCritical μ-κ<qDeficit qWindow):
    ∃a:ℝ,0<a ∧ g*a^2<qWindow ∧
      (∀A:ℝ,g*A^2≤qWindow→(qBeta μ A (g*A^2)=κ*A ↔ A=0 ∨ A=a ∨ A= -a)) ∧
      (∀u∈Ioo (0:ℝ) 1,4*(u:ℂ)*compactKG 0 (-(9/4)) 0 (fun x=>(qFullField a (g*a^2) x:ℂ)) u=(g:ℂ)*(qFullField a (g*a^2) u:ℂ)^3):=by
  obtain ⟨t,⟨T,Q⟩,_⟩:=qDeficit_parameter (sub_pos.mpr D) E
  let a:=Real.sqrt (t/g);have A:0<a:=Real.sqrt_pos.mpr (div_pos T.1 G)
  have J:g*a^2=t:=by unfold a;rw[Real.sq_sqrt (div_nonneg T.1.le G.le)];field_simp[G.ne']
  refine ⟨a,A,J ▸ T.2,?_,fun u U=>nonlinear_quotient_KG a g (qSmall_of_window (J ▸ ⟨T.1.le,T.2.le⟩)) U⟩
  intro b B;rw[landau_boundary_equation]
  constructor
  · intro H;by_cases Z:b=0
    · exact Or.inl Z
    · right;have K:qRobinBranch μ (g*b^2)=κ:=mul_left_cancel₀ Z (by rwa[mul_comm κ b] at H)
      have C:qDeficit (g*b^2)=qDeficit t:=by unfold qRobinBranch at K;linarith
      have P:g*b^2=t:=qDeficit_strict.injOn ⟨mul_nonneg G.le (sq_nonneg _),B⟩ ⟨T.1.le,T.2.le⟩ C
      have W:(b-a)*(b+a)=0:=by have N:b^2=a^2:=mul_left_cancel₀ G.ne' (P.trans J.symm);nlinarith
      rcases mul_eq_zero.mp W with L|L
      · exact Or.inl (sub_eq_zero.mp L)
      · exact Or.inr (by linarith)
  · rintro (Z|Z|Z)
    · rw[Z];ring
    · rw[Z,J,qRobinBranch,Q];ring
    · rw[Z,neg_sq,J,qRobinBranch,Q];ring
theorem no_subcritical_compensation {μ κ g α:ℝ}(G:0<g)(A:α≠0)(T:qSmall (g*α^2))(D:qCritical μ≤κ):
    qBeta μ α (g*α^2)≠κ*α:=by
  intro H;rw[landau_boundary_equation,mul_comm κ α] at H;have Q:=mul_left_cancel₀ A H
  have L:0<qDeficit (g*α^2):=mul_pos (mul_pos G (sq_pos_of_ne_zero A)) (qCoeff_pos T)
  unfold qRobinBranch at Q;linarith
#print axioms prescribed_robin_pitchfork
#print axioms no_subcritical_compensation
end
end AdS4CFT3.Scalar.Thermal
