import AdS4CFT3.TwistedABJMActualSplitPhysicalShortTail
/-! # True split bulk offset independent of every strict natural angle

The genuine aggregate logarithm has a uniform real exponential
tail on the enlarged asymmetric physical strip. The original
rectangle primitive shows the difference of two angular
potentials tends to zero in that tail; hence their radial
additive constants are identical. No uniform interior margin
or strictly positive lower coercivity through the wall is assumed.
-/
noncomputable section
open scoped Classical Topology Interval
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Set Filter MeasureTheory intervalIntegral Complex
variable {a b α:ℝ}

theorem actual_split_physical_real_tail(P:actualSplitNaturalParameters a b)
    (A:α∈actualSplitAllowedAngles a b){t:ℝ}(T:0<t)(E:Real.exp (-t)≤1/16):
    |actualSplitRealMatter a b t α|≤12*Real.exp (-t):=by
  let s:=actualFixedAngleLogPoint α t
  have sr:s.re=t:=by simp [s,actualFixedAngleLogPoint,Complex.mul_re]
  have B:=actual_split_natural_log_positive_tail a b P s
    ((actual_split_allowed_angle_strip a b t α).mpr A) (by rwa [sr]) (by rwa [sr])
  have H:=Complex.abs_re_le_norm (actualSplitNaturalLogEdge a b s+(2*Real.pi:ℝ)*I)
  simp only [Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    Complex.I_re,Complex.I_im,mul_zero,zero_mul,sub_zero,add_zero] at H
  change |actualSplitRealMatter a b t α|≤_
  exact H.trans (by simpa only [sr] using B)

theorem actual_split_physical_angle_diff_tail(P:actualSplitNaturalParameters a b)
    (A:α∈actualSplitAllowedAngles a b){t:ℝ}(T:0<t)(E:Real.exp (-t)≤1/16):
    |actualSplitJointPairPotential a b t α-actualSplitJointPairPotential a b t 0|≤3*Real.exp (-t):=by
  have Z:=actual_split_physical_zero_allowed P
  have Hα:=actual_split_joint_pair_alternate a b P t α Z A
  have H0:=actual_split_joint_pair_alternate a b P t 0 Z Z
  rw [intervalIntegral.integral_same,zero_div,sub_zero] at H0
  rw [Hα,H0,sub_right_comm,sub_self,zero_sub,abs_neg,abs_div,
    abs_of_pos (by positivity:(0:ℝ)<2*Real.pi)]
  have U:∀u∈uIcc (0:ℝ) α,‖actualSplitRealMatter a b t u‖≤12*Real.exp (-t):=by
    intro u U
    rw [Real.norm_eq_abs]
    exact actual_split_physical_real_tail P (actual_split_joint_allowed_angle_uIcc a b Z A U) T E
  have V:=intervalIntegral.norm_integral_le_of_norm_le_const (fun u hu=>U u (uIoc_subset_uIcc hu))
  rw [Real.norm_eq_abs,sub_zero] at V
  have F:|α|≤Real.pi/2:=abs_le.mpr ⟨by linarith [A.1,P.2.2.2],by linarith [A.2,P.2.1]⟩
  apply (div_le_iff₀ (by positivity)).mpr
  have D:=mul_le_mul_of_nonneg_right F (show 0≤12*Real.exp (-t) by positivity)
  nlinarith [V,D]

theorem actual_split_physical_tail_tends_zero(P:actualSplitNaturalParameters a b)
    (A:α∈actualSplitAllowedAngles a b):
    Tendsto (actualSplitPhysicalTail a b α) atTop (𝓝 0):=by
  have exp0:Tendsto (fun t:ℝ=>Real.exp (-t)) atTop (𝓝 0):=
    Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
  refine squeeze_zero' (.of_forall fun t=>actual_split_physical_tail_nonneg P A t) ?_
    (by simpa using exp0.const_mul (8:ℝ))
  filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
  exact actual_split_physical_tail_exp P A ht

theorem actual_split_physical_pair_diff_limit(P:actualSplitNaturalParameters a b)
    (A:α∈actualSplitAllowedAngles a b):
    Tendsto (fun t=>actualSplitJointPairPotential a b t α-actualSplitJointPairPotential a b t 0)
      atTop (𝓝 0):=by
  have exp0:Tendsto (fun t:ℝ=>Real.exp (-t)) atTop (𝓝 0):=
    Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
  have E:∀ᶠ t:ℝ in atTop,Real.exp (-t)≤1/16:=
    (exp0.eventually (Iio_mem_nhds (by norm_num:(0:ℝ)<1/16))).mono fun _ h=>h.le
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero' (.of_forall fun _=>norm_nonneg _) ?_ (by simpa using exp0.const_mul (3:ℝ))
  filter_upwards [E,eventually_gt_atTop (0:ℝ)] with t e ht
  rw [Real.norm_eq_abs]
  exact actual_split_physical_angle_diff_tail P A ht e

theorem actual_split_physical_common_offset(P:actualSplitNaturalParameters a b)
    (A:α∈actualSplitAllowedAngles a b):
    actualSplitPhysicalBulkOffset a b α=actualSplitPhysicalBulkOffset a b 0:=by
  have Z:=actual_split_physical_zero_allowed P
  have E:∀ᶠ t:ℝ in atTop,
      actualSplitPhysicalTail a b α t-actualSplitPhysicalTail a b 0 t-
        (actualSplitJointPairPotential a b t α-actualSplitJointPairPotential a b t 0)=
      actualSplitPhysicalBulkOffset a b α-actualSplitPhysicalBulkOffset a b 0:=by
    filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
    have H:=actual_split_physical_positive_pair_exact P A ht
    have K:=actual_split_physical_positive_pair_exact P Z ht
    simp only [actualSplitPhysicalKernel,abs_of_nonneg ht] at H K
    linarith
  have L:=((actual_split_physical_tail_tends_zero P A).sub
    (actual_split_physical_tail_tends_zero P Z)).sub
      (actual_split_physical_pair_diff_limit P A)
  have C:Tendsto (fun _:ℝ=>actualSplitPhysicalBulkOffset a b α-actualSplitPhysicalBulkOffset a b 0) atTop (𝓝 0):=by
    simpa only [sub_zero] using L.congr' E
  exact sub_eq_zero.mp (tendsto_nhds_unique C tendsto_const_nhds).symm

theorem actual_split_physical_pair_common_exact(P:actualSplitNaturalParameters a b)
    (A:α∈actualSplitAllowedAngles a b)(t:ℝ):
    actualSplitJointPairPotential a b t α-max t 0+actualSplitPhysicalBulkOffset a b 0=
      actualSplitPhysicalKernel a b α t:=by
  rw [←actual_split_physical_common_offset P A]
  exact actual_split_physical_pair_exact P A t

#print axioms actual_split_physical_common_offset
#print axioms actual_split_physical_pair_common_exact
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
