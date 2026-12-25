import AdS4CFT3.DiskQESNonlinearRadialInverse

/-!
# Sharp subcritical criterion for regular radial nonlinear QES graphs

Do not impose a second artificial Dirichlet condition at the axis.
A continuous radial gradient forces the actual nonlinear area current
to vanish there. Every regular radial solution of the sourced equation
therefore has the same integrated flux. Inversion proves both the
strict subcritical condition is necessary and that the constructed
regular anchored graph is unique whenever it exists.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.DiskQES.Nonlinear
open AnnularRT

theorem ang_nonneg_closed {t : ℝ} (T : t∈Icc (0:ℝ) 1) : 0≤ang t := by
  unfold ang; nlinarith only [mul_nonneg (sub_nonneg.mpr T.2) (show 0≤1+t by linarith [T.1])]

theorem root_radial_closed {t : ℝ} (T : t∈Icc (0:ℝ) 1) (p : ℝ) : 0<gramRoot t p 0 := by
  unfold gramRoot K
  simp only [zero_pow (by norm_num : 2≠0),zero_div,add_zero]
  exact sqrt_pos.mpr (add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg (ang_nonneg_closed T) (sq_nonneg _)))

structure RegularNonlinear (eps : ℝ) (j h g : ℝ→ℝ) : Prop where
  height : ContinuousOn h (Icc 0 1)
  gradient : ContinuousOn g (Icc 0 1)
  derivative : ∀t∈Ioo (0:ℝ) 1, HasDerivAt h (g t) t
  equation : ∀t∈Ioo (0:ℝ) 1, HasDerivAt (fun x=>flux x (g x)) (eps*j t) t
  anchor : h 0=0

theorem actual_nonlinear_graph {j : ℝ→ℝ} (J : Continuous j) {eps : ℝ} (H : Subcritical eps j) :
    RegularNonlinear eps j (nonlinearShape eps j) (nonlinearSlope eps j) where
  height := nonlinear_shape_cont J H
  gradient := inverse_regular J H
  derivative := fun t T=>nonlinear_shape_d J H T
  equation := fun t T=>actual_nonlinear_equation J T H
  anchor := anchored_shape eps j

theorem axis_current (p : ℝ) : flux 1 p=0 := by simp [flux,radialWeight,ang]

theorem necessary_current {j h g : ℝ→ℝ} {eps : ℝ} (J : Continuous j) (H : RegularNonlinear eps j h g)
    {t : ℝ} (T : t∈Ioo (0:ℝ) 1) : flux t (g t)= -eps*tailSource j t := by
  have Q : ContinuousOn g (Icc t 1) := H.gradient.mono (Icc_subset_Icc_left T.1.le)
  have W : ContinuousOn radialWeight (Icc t 1) := by
    intro x X
    have P : 0<x:=T.1.trans_le X.1
    have C : ContinuousAt radialWeight x := by unfold radialWeight ang; fun_prop (disch:=positivity)
    exact C.continuousWithinAt
  have A : ContinuousOn (fun x=>gramRoot x (g x) 0) (Icc t 1) := by
    have C : Continuous (fun x:ℝ=>ang x) := by unfold ang; fun_prop
    unfold gramRoot K; simp only [zero_pow (by norm_num : 2≠0),zero_div,add_zero]
    exact continuous_sqrt.comp_continuousOn (continuousOn_const.add (C.continuousOn.mul (Q.pow 2)))
  have B : ContinuousOn (fun x=>flux x (g x)) (Icc t 1) := by
    unfold flux
    exact (W.mul Q).div A (fun x X=>(root_radial_closed ⟨T.1.le.trans X.1,X.2⟩ _).ne')
  have F:=intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le T.2.le B
    (fun x X=>H.equation x ⟨T.1.trans X.1,X.2⟩) ((J.const_mul eps).intervalIntegrable ..)
  rw [intervalIntegral.integral_const_mul,axis_current,zero_sub] at F
  unfold tailSource; linarith only [F]

theorem exact_inverse_necessary {j : ℝ→ℝ} {g eps t : ℝ} (T : t∈Ioo (0:ℝ) 1)
    (F : flux t g= -eps*tailSource j t) :
    0<discriminant eps j t ∧ g=nonlinearSlope eps j t := by
  have A:=ang_pos T
  have W : 0<radialWeight t:=div_pos A (sq_pos_of_pos T.1)
  have R:=root_pos T g 0
  have S:=root_sq T g 0
  simp only [K,zero_pow (by norm_num : 2≠0),zero_div,add_zero] at S
  have Q : g/gramRoot t g 0=eps*slope j t := by
    have E:=radial_current T.1 j
    unfold flux at F
    apply (mul_right_inj' W.ne').mp
    rw [←mul_div_assoc,F]; linear_combination -eps*E
  have Q1 := (eq_div_iff R.ne').mp Q.symm
  have E : discriminant eps j t = 1/(gramRoot t g 0)^2 := by
    unfold discriminant sourceSquare
    rw [show eps^2*(ang t*(slope j t)^2)=ang t*(eps*slope j t)^2 by ring,←Q]
    rw [div_pow]; field_simp [R.ne']; linarith only [S]
  have D : 0<discriminant eps j t := by rw [E]; positivity
  have E0 : sqrt (discriminant eps j t)=1/gramRoot t g 0 := by
    rw [E,sqrt_div (by norm_num : 0≤(1:ℝ)),sqrt_one,sqrt_sq R.le]
  refine ⟨D,?_⟩
  unfold nonlinearSlope; rw [E0,div_div_eq_mul_div,div_one]
  exact Q1.symm

theorem nonlinear_subcritical_necessary {j h g : ℝ→ℝ} {eps : ℝ}
    (J : Continuous j) (H : RegularNonlinear eps j h g) : Subcritical eps j := by
  intro t T
  rcases T.1.lt_or_eq with P|E
  · rcases T.2.lt_or_eq with Q|E
    · exact (exact_inverse_necessary ⟨P,Q⟩ (necessary_current J H ⟨P,Q⟩)).1
    · subst t; simp [discriminant,sourceSquare,ang]
  · subst t; simp [discriminant,sourceSquare,slopes_at_ends]

theorem nonlinear_unique_gradient {j h g : ℝ→ℝ} {eps t : ℝ}
    (J : Continuous j) (H : RegularNonlinear eps j h g) (T : t∈Ioo (0:ℝ) 1) :
    g t=nonlinearSlope eps j t :=
  (exact_inverse_necessary T (necessary_current J H T)).2

theorem nonlinear_unique_shape {j h g : ℝ→ℝ} {eps t : ℝ}
    (J : Continuous j) (H : RegularNonlinear eps j h g) (T : t∈Icc (0:ℝ) 1) :
    h t=nonlinearShape eps j t := by
  have S:=nonlinear_subcritical_necessary J H
  have I : IntervalIntegrable (nonlinearSlope eps j) volume 0 t :=
    ((inverse_regular J S).mono (Icc_subset_Icc_right T.2)).intervalIntegrable_of_Icc T.1
  have F:=intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le T.1
    (H.height.mono (Icc_subset_Icc_right T.2))
    (fun x X=>(H.derivative x ⟨X.1,X.2.trans_le T.2⟩).congr_deriv
      (nonlinear_unique_gradient J H ⟨X.1,X.2.trans_le T.2⟩)) I
  rw [H.anchor,sub_zero] at F; exact F.symm

theorem exact_radial_existence_iff {j : ℝ→ℝ} (J : Continuous j) (eps : ℝ) :
    (∃h g,RegularNonlinear eps j h g) ↔ Subcritical eps j := by
  constructor
  · rintro ⟨h,g,H⟩; exact nonlinear_subcritical_necessary J H
  · intro H; exact ⟨_,_,actual_nonlinear_graph J H⟩

#print axioms exact_radial_existence_iff
#print axioms nonlinear_unique_shape
end AdS4CFT3.DiskQES.Nonlinear
