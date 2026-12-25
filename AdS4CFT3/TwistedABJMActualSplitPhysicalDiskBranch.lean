import AdS4CFT3.TwistedABJMActualSplitPhysicalShortTail
import AdS4CFT3.TwistedABJMActualPrincipalExactPhaseCandidate
import AdS4CFT3.TwistedDilog
/-! # Exact physical inner-disk branch of the split paired kernel

For a negative radial difference, all four original matter factors
are inside their convergent disk. The two upper products have negative
imaginary part and the two lower products have positive imaginary part
on the full natural angle strip. Hence the difference of the principal
logs of the two products and the true aggregate log both lie in the
same open two-pi phase window. Their exponentials agree, fixing the
actual branch with no missing winding term. Radial reflection then
expresses the physical positive-tail phase deficit as the sum of four
original convergent sine-log series.
-/
noncomputable section
open scoped Classical Topology ComplexConjugate
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Set
open AdS4CFT3.Twisted.RadialBethe

theorem actual_split_disk_node_exp(φ t:ℝ):
    node φ t=1-Complex.exp (actualFixedAngleLogPoint φ t):=by
  unfold node phase actualFixedAngleLogPoint
  rw [Complex.ofReal_exp,Complex.exp_add,Complex.exp_mul_I,Complex.ofReal_cos,Complex.ofReal_sin]

theorem actual_split_disk_right_half(φ:ℝ){t:ℝ}(T:t<0):0<(node φ t).re:=by
  rw [node_re]
  have E:=Real.exp_lt_one_iff.mpr T
  have H:=mul_le_mul_of_nonneg_left (Real.cos_le_one φ) (Real.exp_pos t).le
  linarith

theorem actual_split_disk_nonzero(φ:ℝ){t:ℝ}(T:t<0):node φ t≠0:=by
  intro H
  have E:=actual_split_disk_right_half φ T
  rw [H,Complex.zero_re] at E
  exact (lt_irrefl 0) E

theorem actual_split_disk_log_pair(φ ψ:ℝ){t:ℝ}(T:t<0):
    Complex.log (node φ t*node ψ t)=Complex.log (node φ t)+Complex.log (node ψ t):=by
  have A:=abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl (actual_split_disk_right_half φ T)))
  have B:=abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl (actual_split_disk_right_half ψ T)))
  exact Complex.log_mul (actual_split_disk_nonzero φ T) (actual_split_disk_nonzero ψ T)
    (by constructor <;>linarith [A.1,A.2,B.1,B.2])

theorem actual_split_disk_node_neg_angle(φ t:ℝ):
    node (-φ) t=conj (node φ t):=by
  unfold node phase
  simp only [map_sub,map_mul,map_add,map_one,Complex.conj_I,Complex.conj_ofReal,Real.cos_neg,Real.sin_neg,Complex.ofReal_neg]
  ring

theorem actual_split_disk_log_negative_angle(φ:ℝ){t:ℝ}(T:t<0):
    (Complex.log (node (-φ) t)).im=logSlope φ t:=by
  rw [actual_split_disk_node_neg_angle,Complex.log_conj]
  · simp [logSlope,Complex.log_im]
  · exact (Complex.mem_slitPlane_iff_arg.mp (Complex.mem_slitPlane_iff.mpr (Or.inl (actual_split_disk_right_half φ T)))).1

def actualSplitDiskUpper(b α t:ℝ):ℂ:=
  node (b+α) t*node (Real.pi-b+α) t

def actualSplitDiskLower(a α t:ℝ):ℂ:=
  node (α-a) t*node (α-(Real.pi-a)) t

theorem actual_split_disk_upper_product(b α t:ℝ):
    actualSplitDiskUpper b α t=
      -2*Complex.exp (actualFixedAngleLogPoint α t)*(Complex.sinh (actualFixedAngleLogPoint α t)+I*(Real.sin b:ℂ)):=by
  unfold actualSplitDiskUpper
  rw [actual_split_disk_node_exp,actual_split_disk_node_exp,←actual_split_complement_factor_positive]
  have E(β:ℝ):actualFixedAngleLogPoint (β+α) t=actualFixedAngleLogPoint α t+I*(β:ℂ):=by
    unfold actualFixedAngleLogPoint;push_cast;ring
  rw [E,E]

theorem actual_split_disk_lower_product(a α t:ℝ):
    actualSplitDiskLower a α t=
      -2*Complex.exp (actualFixedAngleLogPoint α t)*(Complex.sinh (actualFixedAngleLogPoint α t)-I*(Real.sin a:ℂ)):=by
  unfold actualSplitDiskLower
  rw [actual_split_disk_node_exp,actual_split_disk_node_exp,←actual_split_complement_factor_negative]
  have E(β:ℝ):actualFixedAngleLogPoint (α-β) t=actualFixedAngleLogPoint α t-I*(β:ℂ):=by
    unfold actualFixedAngleLogPoint;push_cast;ring
  rw [E,E]

theorem actual_split_disk_upper_im(b α t:ℝ):
    (actualSplitDiskUpper b α t).im=
      -2*Real.exp t*Real.cos α*(Real.exp t*Real.sin α+Real.sin b):=by
  let s:=actualFixedAngleLogPoint α t
  have R:s.re=t:=by simp [s,actualFixedAngleLogPoint,Complex.mul_re]
  have I0:s.im=α:=by simp [s,actualFixedAngleLogPoint,Complex.mul_im]
  rw [actual_split_disk_upper_product]
  change (-2*Complex.exp s*(Complex.sinh s+I*(Real.sin b:ℂ))).im=_
  have TRe:(2:ℂ).re=2:=by norm_num
  have TIm:(2:ℂ).im=0:=by norm_num
  simp only [Complex.mul_im,Complex.mul_re,Complex.neg_re,Complex.neg_im,TRe,TIm,
    Complex.add_im,Complex.add_re,Complex.I_re,Complex.I_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,mul_zero,
    one_mul,mul_one,add_zero,zero_add,sub_zero,neg_zero]
  rw [Complex.exp_re,Complex.exp_im,(actual_split_sinh_parts s).1,(actual_split_sinh_parts s).2,R,I0]
  have E:Real.sinh t+Real.cosh t=Real.exp t:=by rw [Real.sinh_eq,Real.cosh_eq];ring
  linear_combination (-2*Real.exp t*Real.cos α*Real.sin α)*E

theorem real_split_disk_lower_im(a α t:ℝ):
    (actualSplitDiskLower a α t).im=
      2*Real.exp t*Real.cos α*(Real.sin a-Real.exp t*Real.sin α):=by
  let s:=actualFixedAngleLogPoint α t
  have R:s.re=t:=by simp [s,actualFixedAngleLogPoint,Complex.mul_re]
  have I0:s.im=α:=by simp [s,actualFixedAngleLogPoint,Complex.mul_im]
  rw [actual_split_disk_lower_product]
  change (-2*Complex.exp s*(Complex.sinh s-I*(Real.sin a:ℂ))).im=_
  have TRe:(2:ℂ).re=2:=by norm_num
  have TIm:(2:ℂ).im=0:=by norm_num
  simp only [Complex.mul_im,Complex.mul_re,Complex.neg_re,Complex.neg_im,TRe,TIm,
    Complex.sub_im,Complex.sub_re,Complex.I_re,Complex.I_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,mul_zero,
    one_mul,mul_one,add_zero,zero_add,sub_zero,neg_zero]
  rw [Complex.exp_re,Complex.exp_im,(actual_split_sinh_parts s).1,(actual_split_sinh_parts s).2,R,I0]
  have E:Real.sinh t+Real.cosh t=Real.exp t:=by rw [Real.sinh_eq,Real.cosh_eq];ring
  linear_combination (-2*Real.exp t*Real.cos α*Real.sin α)*E

theorem actual_split_disk_product_signs(a b α:ℝ)(P:actualSplitNaturalParameters a b)
    (A:α∈actualSplitAllowedAngles a b){t:ℝ}(T:t<0):
    (actualSplitDiskUpper b α t).im<0∧0<(actualSplitDiskLower a α t).im:=by
  have H:=actual_split_natural_trig a b P (actualFixedAngleLogPoint α t) ((actual_split_allowed_angle_strip a b t α).mpr A)
  simp only [actualFixedAngleLogPoint,Complex.add_im,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,Complex.I_im,
    Complex.I_re,mul_one,mul_zero,zero_add,add_zero] at H
  have SA:0<Real.sin a:=Real.sin_pos_of_pos_of_lt_pi P.1 (by linarith [P.2.1,Real.pi_pos])
  have SB:0<Real.sin b:=Real.sin_pos_of_pos_of_lt_pi P.2.2.1 (by linarith [P.2.2.2,Real.pi_pos])
  have e0:=Real.exp_pos t
  have e1:=Real.exp_lt_one_iff.mpr T
  have L:0<Real.exp t*Real.sin α+Real.sin b:=by
    by_cases h:0≤Real.sin α
    · positivity
    · nlinarith [mul_nonneg (show 0≤1-Real.exp t by linarith) (show 0≤ -Real.sin α by linarith),H.2.1]
  have U:0<Real.sin a-Real.exp t*Real.sin α:=by
    by_cases h:0≤Real.sin α
    · nlinarith [mul_nonneg (show 0≤1-Real.exp t by linarith) h,H.2.2]
    · nlinarith [mul_neg_of_pos_of_neg e0 (lt_of_not_ge h)]
  rw [actual_split_disk_upper_im,real_split_disk_lower_im]
  exact ⟨mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by norm_num) e0) H.1) L,
    mul_pos (mul_pos (mul_pos (by norm_num) e0) H.1) U⟩

theorem actual_split_disk_branch_im(a b α:ℝ)(P:actualSplitNaturalParameters a b)(A:α∈actualSplitAllowedAngles a b)
    {t:ℝ}(T:t<0):
    (actualSplitNaturalLogEdge a b (actualFixedAngleLogPoint α t)).im=
      -logSlope (b+α) t-logSlope (Real.pi-b+α) t-logSlope (a-α) t-logSlope (Real.pi-a-α) t:=by
  let s:=actualFixedAngleLogPoint α t
  let U:=actualSplitDiskUpper b α t
  let L:=actualSplitDiskLower a α t
  let E:=actualSplitNaturalLogEdge a b s
  let D:=Complex.log U-Complex.log L
  have S:actualSplitNaturalStrip a b s:=(actual_split_allowed_angle_strip a b t α).mpr A
  have N:U≠0:=mul_ne_zero (actual_split_disk_nonzero _ T) (actual_split_disk_nonzero _ T)
  have M:L≠0:=mul_ne_zero (actual_split_disk_nonzero _ T) (actual_split_disk_nonzero _ T)
  have Ex:Complex.exp E=Complex.exp D:=by
    unfold E D
    rw [actual_split_natural_exp_ratio a b P s S,Complex.exp_sub,Complex.exp_log N,Complex.exp_log M]
    unfold U L
    rw [actual_split_disk_upper_product,actual_split_disk_lower_product]
    exact (mul_div_mul_left _ _ (mul_ne_zero (by norm_num) (Complex.exp_ne_zero s))).symm
  have Ephase:=actual_split_natural_phase_range a b P s S
  have Sign:=actual_split_disk_product_signs a b α P A T
  have Dphase:-2*Real.pi<D.im∧D.im<0:=by
    unfold D
    rw [Complex.sub_im,Complex.log_im,Complex.log_im]
    have H1:=Complex.arg_neg_iff.mpr Sign.1
    have H2:=Complex.arg_nonneg_iff.mpr Sign.2.le
    exact ⟨by linarith [Complex.neg_pi_lt_arg U,Complex.arg_le_pi L],by linarith⟩
  have Eq:E.im=D.im:=actual_small_log_phase_exp_collision E D
    (abs_lt.mpr ⟨by linarith [Ephase.1,Dphase.2],by linarith [Ephase.2,Dphase.1]⟩) Ex
  change E.im=_
  rw [Eq]
  unfold D U L actualSplitDiskUpper actualSplitDiskLower
  rw [actual_split_disk_log_pair _ _ T,actual_split_disk_log_pair _ _ T]
  simp only [Complex.sub_im,Complex.add_im]
  rw [show α-a= -(a-α) by ring,show α-(Real.pi-a)= -(Real.pi-a-α) by ring,
    actual_split_disk_log_negative_angle _ T,actual_split_disk_log_negative_angle _ T]
  unfold logSlope
  simp only [Complex.log_im]
  ring

theorem actual_split_physical_defect_four_disk(a b α:ℝ)(P:actualSplitNaturalParameters a b)
    (A:α∈actualSplitAllowedAngles a b){t:ℝ}(T:0<t):
    actualSplitPhysicalDefect a b α t=
      (logSlope (b+α) (-t)+logSlope (Real.pi-b+α) (-t)+
        logSlope (a-α) (-t)+logSlope (Real.pi-a-α) (-t))/(2*Real.pi):=by
  unfold actualSplitPhysicalDefect
  rw [←(actual_split_natural_matter_radial_symmetry a b P t α A).1]
  unfold actualSplitNaturalOccupancy
  rw [actual_split_disk_branch_im a b α P A (neg_lt_zero.mpr T)]
  ring

#print axioms actual_split_disk_branch_im
#print axioms actual_split_physical_defect_four_disk
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
