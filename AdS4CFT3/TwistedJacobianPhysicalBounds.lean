import AdS4CFT3.TwistedVacuumWallEntropy
import AdS4CFT3.TwistedAllRankRegular
import AdS4CFT3.TwistedJacobianSingular

/-! Row-specific angular clearance estimates for the actual, unexpanded
Jacobian at the genuine finite ABJM canonical chamber vacuum. -/
noncomputable section
namespace AdS4CFT3.Twisted.AlgebraicBethe.Chamber.Homotopy
open Complex Real Finset Set RadialBethe
open scoped ComplexConjugate Matrix

theorem actual_scatter_polar {N:ℕ}{w:Point N}(S:State 1 w)(i j:Fin N):
    I*(hol w (high j)/hol w (low i)) =
      (Real.exp (rpart w j-rpart w i):ℂ)*phase (Real.pi/2-(apart w i+apart w j)) := by
  rw [show hol w (high j)/hol w (low i)=Complex.exp (dif w i j) by
    rw [dif,Complex.exp_sub]; rfl, paired_dif S i j, unit_cis]
  unfold sa
  rw [Complex.exp_sub]
  -- Combine the pi/2 circle factor and the angle into the same exponential.
  rw [show ((↑(Real.pi/2-(apart w i+apart w j)):ℂ)*I) =
    ((Real.pi/2:ℝ):ℂ)*I - ((apart w i+apart w j:ℝ):ℂ)*I by push_cast; ring,
    Complex.exp_sub, Complex.ofReal_exp]
  have h : Complex.exp (((Real.pi/2:ℝ):ℂ)*I)=I := by
    rw [Complex.exp_mul_I]
    simp [← Complex.ofReal_cos, ← Complex.ofReal_sin]
  rw [h]
  ring

theorem clearance_sine {N:ℕ}{w:Point N}(S:State 1 w)(i j:Fin N):
    2/Real.pi*wallMargin w i≤Real.sin (Real.pi/2-(apart w i+apart w j)) ∧
    2/Real.pi*wallMargin w j≤Real.sin (Real.pi/2-(apart w i+apart w j)) := by
  let a:=apart w i+apart w j
  have hab: |a|≤|apart w i|+|apart w j|:=abs_add_le _ _
  have hi:=abs_lt.mpr (angles S i)
  have hj:=abs_lt.mpr (angles S j)
  let x:=Real.pi/2-|a|
  have hx:0≤x:=by dsimp [x]; linarith
  have hxp:x≤Real.pi/2:=by dsimp [x]; linarith [abs_nonneg a]
  have hsin:Real.sin (Real.pi/2-a)=Real.sin x:=by
    rw [Real.sin_pi_div_two_sub]; unfold x
    rw [Real.sin_pi_div_two_sub,Real.cos_abs]
  change _≤Real.sin (Real.pi/2-a) ∧ _≤Real.sin (Real.pi/2-a)
  rw [hsin]
  have h := Real.mul_le_sin hx hxp
  constructor
  · exact (mul_le_mul_of_nonneg_left (show wallMargin w i≤x by unfold wallMargin x; linarith) (by positivity)).trans h
  · exact (mul_le_mul_of_nonneg_left (show wallMargin w j≤x by unfold wallMargin x; linarith) (by positivity)).trans h

theorem actual_scatter_dissipation {N:ℕ}{w:Point N}(S:State 1 w)(i j:Fin N):
    0< -(G (hol w) i j).im := by
  unfold G
  rw [show hol w (high j)/hol w (low i)=Complex.exp (dif w i j) by rw [dif,Complex.exp_sub]; rfl]
  exact scatter_dissipative (inside (S.1 i j))

theorem actual_scatter_rows {N:ℕ}{w:Point N}(S:State 1 w)(i j:Fin N):
    ‖G (hol w) i j‖≤Real.pi/wallMargin w i ∧
    ‖G (hol w) i j‖≤Real.pi/wallMargin w j := by
  obtain ⟨h₁,h₂⟩:=clearance_sine S i j
  have hp:0<Real.sin (Real.pi/2-(apart w i+apart w j)):=
    (mul_pos (by positivity) (wallMargin_pos S i)).trans_le h₁
  have h:=polar_bound (actual_scatter_polar S i j) hp
  change ‖G (hol w) i j‖≤_ at h
  constructor
  · apply h.trans
    rw [div_le_div_iff₀ hp (wallMargin_pos S i)]
    have h' := mul_le_mul_of_nonneg_left h₁ Real.pi_pos.le
    rwa [← mul_assoc,show Real.pi*(2/Real.pi)=2 by field_simp] at h'
  · apply h.trans
    rw [div_le_div_iff₀ hp (wallMargin_pos S j)]
    have h' := mul_le_mul_of_nonneg_left h₂ Real.pi_pos.le
    rwa [← mul_assoc,show Real.pi*(2/Real.pi)=2 by field_simp] at h'

set_option maxHeartbeats 1000000 in
theorem actual_scatter_quotient {N:ℕ}{w:Point N}(S:State 1 w)(i j:Fin N):
    ‖G (hol w) i j‖^2/(-(G (hol w) i j).im)≤Real.pi/wallMargin w i ∧
    ‖G (hol w) i j‖^2/(-(G (hol w) i j).im)≤Real.pi/wallMargin w j := by
  let θ:=Real.pi/2-(apart w i+apart w j)
  let t:=rpart w j-rpart w i
  obtain ⟨h₁,h₂⟩:=clearance_sine S i j
  have hp:0<Real.sin θ:=(mul_pos (by positivity) (wallMargin_pos S i)).trans_le h₁
  have hG:=actual_scatter_polar S i j
  have hg:0<‖rGap θ t‖:=(mul_pos (by norm_num) hp).trans_le (normGap_ge hp.le)
  have hx:2≤Real.exp (-t)+Real.exp t:=by linarith [Real.add_one_le_exp t,Real.add_one_le_exp (-t)]
  have eq:‖G (hol w) i j‖^2/(-(G (hol w) i j).im)=
     4/((Real.exp (-t)+Real.exp t)*Real.sin θ) := by
    unfold G
    rw [polar_dissipation hG,polar_scatter hG,norm_div,norm_neg]
    rw [show ‖(4:ℂ)‖=(4:ℝ) by norm_num]
    change (4/‖rGap θ t‖)^2/(4*((Real.exp (-t)+Real.exp t)*Real.sin θ)/‖rGap θ t‖^2)=_
    field_simp [hp.ne',hg.ne',show (Real.exp (-t)+Real.exp t)≠0 by positivity] <;> ring
  rw [eq]
  have hlim:4/((Real.exp (-t)+Real.exp t)*Real.sin θ)≤2/Real.sin θ:=by
    apply (div_le_div_iff₀ (mul_pos (by positivity) hp) hp).2
    nlinarith [mul_le_mul_of_nonneg_right hx hp.le]
  constructor
  · apply hlim.trans
    rw [div_le_div_iff₀ hp (wallMargin_pos S i)]
    have h' := mul_le_mul_of_nonneg_left h₁ Real.pi_pos.le
    rwa [← mul_assoc,show Real.pi*(2/Real.pi)=2 by field_simp] at h'
  · apply hlim.trans
    rw [div_le_div_iff₀ hp (wallMargin_pos S j)]
    have h' := mul_le_mul_of_nonneg_left h₂ Real.pi_pos.le
    rwa [← mul_assoc,show Real.pi*(2/Real.pi)=2 by field_simp] at h'


theorem pair_work_cap {N:ℕ}{w:Point N}(S:State 1 w)(v:Point N)(i j:Fin N):
    ‖G (hol w) i j*(v (high j)-v (low i))‖^2≤
      (Real.pi/wallMargin w i)*energy (G (hol w)) v ∧
    ‖G (hol w) i j*(v (high j)-v (low i))‖^2≤
      (Real.pi/wallMargin w j)*energy (G (hol w)) v := by
  let g:=G (hol w)
  have gp:0< -(g i j).im:=actual_scatter_dissipation S i j
  have E:=edge_le_energy (fun i j=>(actual_scatter_dissipation S i j).le) v i j
  obtain ⟨q₁,q₂⟩:=actual_scatter_quotient S i j
  have f:‖g i j*(v (high j)-v (low i))‖^2 =
    (‖g i j‖^2/(-(g i j).im))*dissEdge g v i j := by
    rw [norm_mul,mul_pow];unfold dissEdge;field_simp [gp.ne', neg_ne_zero.mp gp.ne']
  have en:0≤dissEdge g v i j:=mul_nonneg gp.le (sq_nonneg _)
  rw [f]
  exact ⟨(mul_le_mul_of_nonneg_right q₁ en).trans
      (mul_le_mul_of_nonneg_left E (div_nonneg Real.pi_pos.le (wallMargin_pos S i).le)),
    (mul_le_mul_of_nonneg_right q₂ en).trans
      (mul_le_mul_of_nonneg_left E (div_nonneg Real.pi_pos.le (wallMargin_pos S j).le))⟩

def rowMargin {N:ℕ}(w:Point N)(u:Cartan N):ℝ :=
  Sum.elim (wallMargin w) (wallMargin w) u

theorem rowMargin_pos {N:ℕ}{w:Point N}(S:State 1 w)(u:Cartan N):0<rowMargin w u := by
  cases u <;> exact wallMargin_pos S _

private theorem row_norm_aux {N : ℕ} (x y : ℂ) (f : Fin N → ℂ) (q : ℝ)
    (heq : y=x+∑j,f j) (h : ∀ j, ‖f j‖≤q) : ‖x‖≤‖y‖+(N:ℝ)*q := by
  have eq : x=y-(∑j,f j):=by rw [heq];ring
  have hs:‖∑j,f j‖≤(N:ℝ)*q:=by
    apply (norm_sum_le _ _).trans
    simpa using sum_le_sum (s:=univ) (fun j _=>h j)
  calc
    ‖x‖=_:=congrArg norm eq
    _≤‖y‖+‖∑j,f j‖:=norm_sub_le _ _
    _≤_:=add_le_add le_rfl hs

theorem actual_row_work {N:ℕ}{w:Point N}(S:State 1 w)(v:Point N)(u:Cartan N):
    ‖v u‖≤‖(jMatrix 1 (G (hol w))).mulVec v u‖+(N:ℝ)*
      Real.sqrt ((Real.pi/rowMargin w u)*energy (G (hol w)) v) := by
  rw [jac_action]
  cases u with
  | inl i =>
    apply row_norm_aux (f:=fun j=>G (hol w) i j*(v (high j)-v (low i)))
    · simp [tangent,low]
    · intro j
      exact Real.le_sqrt_of_sq_le (pair_work_cap S v i j).1
  | inr j =>
    apply row_norm_aux (f:=fun i=>G (hol w) i j*(v (high j)-v (low i)))
    · simp [tangent,high]
    · intro i
      exact Real.le_sqrt_of_sq_le (pair_work_cap S v i j).2

#print axioms actual_scatter_quotient
#print axioms actual_row_work
end AdS4CFT3.Twisted.AlgebraicBethe.Chamber.Homotopy
