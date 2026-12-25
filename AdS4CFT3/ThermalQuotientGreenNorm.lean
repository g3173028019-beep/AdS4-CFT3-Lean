import AdS4CFT3.ThermalQuotientCubic

/-! Positivity and norm control of the actual nonlinear radial Green kernel
on the full exterior (not merely compact subintervals). -/
namespace AdS4CFT3.Scalar.Thermal
open Real Complex Set Filter MeasureTheory
open scoped Topology
noncomputable section

lemma qGreen_int_sub {d:ℝ→ℝ}(D:ContinuousOn d (Icc 0 1)){a b:ℝ}(A:a∈Icc (0:ℝ) 1)(B:b∈Icc (0:ℝ) 1):
    IntervalIntegrable (qGreenSlope d) volume a b:=by
  apply (qGreen_integrable D).mono_set;rw[uIcc_of_le zero_le_one];exact uIcc_subset_Icc A B
lemma qTail_linear {d e:ℝ→ℝ}(D:ContinuousOn d (Icc 0 1))(E:ContinuousOn e (Icc 0 1))(a b u:ℝ):
    qTail (fun v=>a*d v+b*e v) u=a*qTail d u+b*qTail e u:=by
  unfold qTail;change (∫v in u..1,a*qLoad d v+b*qLoad e v)=_
  rw[intervalIntegral.integral_add (((qLoad_cont D).intervalIntegrable _ _).const_mul a) (((qLoad_cont E).intervalIntegrable _ _).const_mul b),intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul]
lemma qTailAvg_linear {d e:ℝ→ℝ}(D:ContinuousOn d (Icc 0 1))(E:ContinuousOn e (Icc 0 1))(a b u:ℝ):
    qTailAvg (fun v=>a*d v+b*e v) u=a*qTailAvg d u+b*qTailAvg e u:=by
  by_cases U:u=1
  · subst u;have J:ContinuousOn (fun v=>a*d v+b*e v) (Icc 0 1):=(continuousOn_const.mul D).add (continuousOn_const.mul E)
    rw[qTailAvg_one J,qTailAvg_one D,qTailAvg_one E]
  · apply mul_left_cancel₀ (sub_ne_zero.mpr (Ne.symm U));rw[qTailAvg_eq,qTail_linear D E]
    linear_combination -a*qTailAvg_eq d u-b*qTailAvg_eq e u
lemma qGreen_linear {d e:ℝ→ℝ}(D:ContinuousOn d (Icc 0 1))(E:ContinuousOn e (Icc 0 1))(a b:ℝ){u:ℝ}(U:u∈Icc (0:ℝ) 1):
    qGreen (fun v=>a*d v+b*e v) u=a*qGreen d u+b*qGreen e u:=by
  have Z(v:ℝ):qGreenSlope (fun x=>a*d x+b*e x) v=a*qGreenSlope d v+b*qGreenSlope e v:=by
    unfold qGreenSlope;rw[qTailAvg_linear D E];ring
  unfold qGreen;simp_rw[Z]
  rw[intervalIntegral.integral_add ((qGreen_int_sub D (left_mem_Icc.mpr zero_le_one) U).const_mul a) ((qGreen_int_sub E (left_mem_Icc.mpr zero_le_one) U).const_mul b),intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul]
lemma qSlope_nonneg {d:ℝ→ℝ}(D:ContinuousOn d (Icc 0 1))(P:∀x∈Icc (0:ℝ) 1,0≤d x){u:ℝ}(U:u∈Icc (0:ℝ) 1):0≤qGreenSlope d u:=by
  have A:0≤qTailAvg d u:=by
    rcases U.2.lt_or_eq with L|L
    · apply nonneg_of_mul_nonneg_right (a:=1-u)
      · rw[qTailAvg_eq];apply intervalIntegral.integral_nonneg_of_forall L.le;intro x;exact P _ (qClamp_mem _)
      · exact sub_pos.mpr L
    · subst u;rw[qTailAvg_one D];exact P _ U
  exact div_nonneg A (mul_nonneg (mul_nonneg (by norm_num) U.1) (sq_nonneg _))
lemma qGreen_positiveMap {d:ℝ→ℝ}(D:ContinuousOn d (Icc 0 1))(P:∀x∈Icc (0:ℝ) 1,0≤d x){u:ℝ}(U:u∈Icc (0:ℝ) 1):0≤qGreen d u:=by
  apply intervalIntegral.integral_nonneg U.1;intro x X;exact qSlope_nonneg D P ⟨X.1,X.2.trans U.2⟩
lemma qGreen_maximum {d:ℝ→ℝ}(D:ContinuousOn d (Icc 0 1))(P:∀x∈Icc (0:ℝ) 1,0≤d x){u:ℝ}(U:u∈Icc (0:ℝ) 1):qGreen d u≤qGreen d 1:=by
  have A:=intervalIntegral.integral_add_adjacent_intervals (qGreen_int_sub D (left_mem_Icc.mpr zero_le_one) U) (qGreen_int_sub D U (right_mem_Icc.mpr zero_le_one))
  have B:0≤∫x in u..1,qGreenSlope d x:=intervalIntegral.integral_nonneg U.2 (fun x X=>qSlope_nonneg D P ⟨U.1.trans X.1,X.2⟩)
  unfold qGreen;linarith
lemma qGreen_uniform {d e:ℝ→ℝ}(D:ContinuousOn d (Icc 0 1))(E:ContinuousOn e (Icc 0 1))(P:∀x∈Icc (0:ℝ) 1,0≤e x){c:ℝ}(C:0≤c)(H:∀x∈Icc (0:ℝ) 1,|d x|≤c*e x){u:ℝ}(U:u∈Icc (0:ℝ) 1):|qGreen d u|≤c*qGreen e 1:=by
  have plus(v:ℝ)(V:v∈Icc (0:ℝ) 1):0≤1*d v+c*e v:=by linarith [(abs_le.mp (H v V)).1]
  have minus(v:ℝ)(V:v∈Icc (0:ℝ) 1):0≤(-1)*d v+c*e v:=by linarith [(abs_le.mp (H v V)).2]
  have A:=qGreen_positiveMap ((continuousOn_const.mul D).add (continuousOn_const.mul E)) plus U
  have B:=qGreen_positiveMap ((continuousOn_const.mul D).add (continuousOn_const.mul E)) minus U
  change 0≤qGreen (fun v=>1*d v+c*e v) u at A
  change 0≤qGreen (fun v=>(-1)*d v+c*e v) u at B
  rw[qGreen_linear D E 1 c U] at A;rw[qGreen_linear D E (-1) c U] at B
  have S:=mul_le_mul_of_nonneg_left (qGreen_maximum E P U) C
  exact abs_le.mpr ⟨by linarith,by linarith⟩
#print axioms qGreen_uniform
end
end AdS4CFT3.Scalar.Thermal
