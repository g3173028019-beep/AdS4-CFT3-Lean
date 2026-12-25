import AdS4CFT3.ThermalQuotientShapeLoad
import AdS4CFT3.ThermalQuotientPicard

/-! Jacobian-correct transformed Green kernel for variable horizon radius.
Its UV normalization is 1/2, paired with the doubled boundary logarithm
in z=√u. Both are measured limits rather than fitted constants. -/
namespace AdS4CFT3.Scalar.Thermal
open Real Filter Set MeasureTheory
open scoped Topology Interval
noncomputable section

def qDoubleRatio (z:ℝ):ℝ:=if z=0 then 1/2 else qRed z/qRed (z^2)
def qRadiusWeight (t z:ℝ):ℝ:=2*qDoubleRatio z^2/(1+z+t*z^2)
lemma qRed_doubled:Tendsto (fun z:ℝ=>qRed (z^2)/qRed z) (𝓝[>]0) (𝓝 2):=by
  have H:=((qRed_ratio.comp qSquare_zero).mul qRel_one).const_mul 2
  apply (show Tendsto (fun z:ℝ=>2*(qRed (z^2)/qLarge (z^2)*(qLarge z/qRed z))) (𝓝[>]0) (𝓝 2) by simpa using H).congr'
  filter_upwards[Ioo_mem_nhdsGT zero_lt_one] with z Z
  have L:qLarge (z^2)=2*qLarge z:=by unfold qLarge;rw[Real.log_pow];push_cast;ring
  rw[L];field_simp[(qLarge_pos Z).ne',(qRed_positive Z.1).ne']
lemma qDoubleRatio_cont:ContinuousOn qDoubleRatio (Icc 0 1):=by
  intro z Z;rcases Z.1.eq_or_lt with E|P
  · subst z
    have C:ContinuousWithinAt qDoubleRatio (Ioi 0) 0:=by
      rw[ContinuousWithinAt,show qDoubleRatio 0=1/2 by simp[qDoubleRatio] ]
      apply (show Tendsto (fun z:ℝ=>(qRed (z^2)/qRed z)⁻¹) (𝓝[>]0) (𝓝 (1/2)) by simpa[one_div] using qRed_doubled.inv₀ (by norm_num:(2:ℝ)≠0)).congr'
      filter_upwards[self_mem_nhdsWithin] with x X;simp[qDoubleRatio,(show 0<x from X).ne']
    exact (continuousWithinAt_Ioi_iff_Ici.mp C).mono Icc_subset_Ici_self
  · have V:ContinuousAt (fun x:ℝ=>qRed (x^2)) z:=(qRed_cont (sq_pos_of_pos P)).comp (f:=fun x:ℝ=>x^2) (by fun_prop)
    apply ContinuousAt.continuousWithinAt;apply ((qRed_cont P).div V (qRed_positive (sq_pos_of_pos P)).ne').congr_of_eventuallyEq
    filter_upwards[Ioi_mem_nhds P] with x X;simp[qDoubleRatio,(show 0<x from X).ne']
def qRatioMap:QProfile:=⟨fun z=>qDoubleRatio z,qDoubleRatio_cont.restrict⟩
def qWeightCap:ℝ:=4*‖qRatioMap‖^2
lemma qRadiusDen {t z:ℝ}(T:|t|≤1/2)(Z:z∈Icc (0:ℝ) 1):1/2≤1+z+t*z^2:=by
  have A:-(1/2:ℝ)≤t:=(abs_le.mp T).1
  have B:z^2≤1:=by nlinarith [sq_nonneg (1-z),mul_nonneg Z.1 (sub_nonneg.mpr Z.2)]
  nlinarith [mul_le_mul_of_nonneg_right A (sq_nonneg z),Z.1]
lemma qRadiusWeight_cont {t:ℝ}(T:|t|≤1/2):ContinuousOn (qRadiusWeight t) (Icc 0 1):=
  (continuousOn_const.mul (qDoubleRatio_cont.pow 2)).div ((continuousOn_const.add continuousOn_id).add (continuousOn_const.mul (continuousOn_id.pow 2))) (fun z Z=>(lt_of_lt_of_le (by norm_num) (qRadiusDen T Z)).ne')
lemma qRadiusWeight_bound {t z:ℝ}(T:|t|≤1/2)(Z:z∈Icc (0:ℝ) 1):|qRadiusWeight t z|≤qWeightCap:=by
  have P:=qRadiusDen T Z;have D:0<1+z+t*z^2:=lt_of_lt_of_le (by norm_num) P
  have R:|qDoubleRatio z|≤‖qRatioMap‖:=qRatioMap.norm_coe_le_norm ⟨z,Z⟩
  have B:qDoubleRatio z^2≤‖qRatioMap‖^2:=by simpa only[sq_abs] using pow_le_pow_left₀ (abs_nonneg _) R 2
  rw[qRadiusWeight,abs_of_nonneg (div_nonneg (by positivity) D.le),qWeightCap]
  apply (div_le_iff₀ D).mpr;nlinarith [mul_le_mul_of_nonneg_left P (show 0≤4*‖qRatioMap‖^2 by positivity)]
lemma qRadiusWeight_zero (t:ℝ):qRadiusWeight t 0=1/2:=by norm_num[qRadiusWeight,qDoubleRatio]
#print axioms qRed_doubled
#print axioms qRadiusWeight_bound
end
end AdS4CFT3.Scalar.Thermal
