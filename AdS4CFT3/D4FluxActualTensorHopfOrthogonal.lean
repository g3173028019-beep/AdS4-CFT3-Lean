import AdS4CFT3.D4FluxActualTensorHopfCoordinate

/-! # Orthogonality of the true covariant Hopf action

The complexified bilinear Euclidean form, not a formal
Hermitian charge constraint, contracts the Cartesian
polynomial tensor slots. Each actual real two-plane
coframe rotation preserves this form, so all trace and
differential contractions use the same orthogonal matrix.
-/
noncomputable section
namespace AdS4CFT3.D4FluxActualTensorHopfOrthogonal
open D4FluxAmbientFormOscillator (Axis)
open D4FluxActualAmbientExteriorForms (P)
open D4FluxActualNullCoframeTransform (Coframe realCov evenAxis oddAxis axis_cases plane positive
  plane_even plane_odd positive_even positive_odd)
open D4FluxActualFormHopfPullback
open D4FluxActualTensorHighestHopfCharacter (rotEntry)
open MvPolynomial

def dot (u v:Coframe):ℂ:=∑i:Axis,u i*v i
theorem dot_basis (a b:Axis):dot (realCov a) (realCov b)=if a=b then 1 else 0:=by
  unfold dot
  rw [Finset.sum_eq_single a]
  · simp [realCov,D4FluxActualAmbientExteriorForms.basis,Pi.single_apply,eq_comm]
  · intro i _ h
    simp [realCov,D4FluxActualAmbientExteriorForms.basis,Pi.single_eq_of_ne h]
  · simp
theorem dot_add_left (u v w:Coframe):dot (u+v) w=dot u w+dot v w:=by simp [dot,add_mul,Finset.sum_add_distrib]
theorem dot_add_right (u v w:Coframe):dot u (v+w)=dot u v+dot u w:=by simp [dot,mul_add,Finset.sum_add_distrib]
theorem dot_sub_left (u v w:Coframe):dot (u-v) w=dot u w-dot v w:=by simp [dot,sub_mul,Finset.sum_sub_distrib]
theorem dot_sub_right (u v w:Coframe):dot u (v-w)=dot u v-dot u w:=by simp [dot,mul_sub,Finset.sum_sub_distrib]
theorem dot_smul_left (a:ℂ) (u v:Coframe):dot (a • u) v=a*dot u v:=by
  simp [dot,mul_assoc,←Finset.mul_sum]
theorem dot_smul_right (a:ℂ) (u v:Coframe):dot u (a • v)=a*dot u v:=by
  simp only [dot,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring
theorem even_inj:Function.Injective evenAxis:=fun a b h=>by
  have E:=congrArg plane h
  simpa only [plane_even] using E
theorem odd_inj:Function.Injective oddAxis:=fun a b h=>by
  have E:=congrArg plane h
  simpa only [plane_odd] using E
theorem even_ne_odd (a b:Fin 4):evenAxis a≠oddAxis b:=by
  intro h
  have E:=congrArg positive h
  simp only [positive_even,positive_odd,Bool.true_eq_false] at E
theorem even_eq (a b:Fin 4):evenAxis a=evenAxis b↔a=b:=even_inj.eq_iff
theorem odd_eq (a b:Fin 4):oddAxis a=oddAxis b↔a=b:=odd_inj.eq_iff
theorem trig (t:ℝ):(Real.cos t:ℂ)*(Real.cos t:ℂ)+(Real.sin t:ℂ)*(Real.sin t:ℂ)=1:=by
  exact_mod_cast (by nlinarith [Real.sin_sq_add_cos_sq t]:Real.cos t*Real.cos t+Real.sin t*Real.sin t=1)
theorem rot_even_even (t:ℝ) (a b:Fin 4):
    dot (covRotate t (realCov (evenAxis a))) (covRotate t (realCov (evenAxis b)))=
      if a=b then 1 else 0:=by
  simp only [covRotate_even,dot_sub_left,dot_sub_right,dot_smul_left,dot_smul_right,dot_basis,
    even_eq,odd_eq,even_ne_odd,if_false,Ne.symm (even_ne_odd b a)]
  split_ifs <;> simp only [mul_one,mul_zero,sub_zero,zero_sub,sub_neg_eq_add] <;> first | exact trig t | linear_combination trig t | ring
theorem rot_odd_odd (t:ℝ) (a b:Fin 4):
    dot (covRotate t (realCov (oddAxis a))) (covRotate t (realCov (oddAxis b)))=
      if a=b then 1 else 0:=by
  simp only [covRotate_odd,dot_add_left,dot_add_right,dot_smul_left,dot_smul_right,dot_basis,
    even_eq,odd_eq,even_ne_odd,if_false,Ne.symm (even_ne_odd b a)]
  split_ifs <;>simp only [mul_one,mul_zero,zero_add,add_zero] <;> first | exact trig t | linear_combination trig t | ring
theorem rot_even_odd (t:ℝ) (a b:Fin 4):
    dot (covRotate t (realCov (evenAxis a))) (covRotate t (realCov (oddAxis b)))=0:=by
  simp only [covRotate_even,covRotate_odd,dot_sub_left,dot_add_right,dot_smul_left,dot_smul_right,
    dot_basis,even_eq,odd_eq,even_ne_odd,if_false,Ne.symm (even_ne_odd b a)]
  ring
theorem dot_sym (u v:Coframe):dot u v=dot v u:=by
  exact Finset.sum_congr rfl (fun i _=>mul_comm _ _)
theorem column_orthogonal (t:ℝ) (a b:Axis):
    (∑i:Axis,rotEntry t i a*rotEntry t i b)=if a=b then 1 else 0:=by
  change dot (covRotate t (realCov a)) (covRotate t (realCov b))=_
  have A:=axis_cases a
  have B:=axis_cases b
  by_cases P:positive a <;>by_cases Q:positive b
  · rw [if_pos P] at A;rw [if_pos Q] at B
    rw [←A,←B,rot_even_even]
    simp only [even_eq]
  · rw [if_pos P] at A;rw [if_neg Q] at B
    rw [←A,←B,rot_even_odd,if_neg (even_ne_odd _ _)]
  · rw [if_neg P] at A;rw [if_pos Q] at B
    rw [←A,←B,dot_sym,rot_even_odd,if_neg (Ne.symm (even_ne_odd _ _))]
  · rw [if_neg P] at A;rw [if_neg Q] at B
    rw [←A,←B,rot_odd_odd]
    simp only [odd_eq]
end D4FluxActualTensorHopfOrthogonal
#print axioms AdS4CFT3.D4FluxActualTensorHopfOrthogonal.column_orthogonal
