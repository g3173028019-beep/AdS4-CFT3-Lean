import AdS4CFT3.TwistedABJMActualRelativeTopologicalPrincipalPeriod
import AdS4CFT3.TwistedABJMPrincipalSelectedCoefficientReflectionGap
/-! # A physical selected-coefficient gap across the relative chemical period

For every level k≥5, the exact period s=1/k admits generic positive
central principal pairs θ, θ+sχ. Their original complete active
index and weight spectra coincide, but the archival selected
genus-three coefficient is not constant along this period.

The construction makes the first angle ε=s²/10000, the second
1/4−ε, and the others 3/8,3/8. All angles and their translated
ones stay in (0,1/2); after a small generic perturbation both
doublets split. Before translating the dimensionless square shape
is at least 1/(64ε); after translating all coordinates are ≥s/2,
giving the upper bound 64/s². Thus there is a strict gap before
and after the perturbation. This concerns only the attempted
identification of the full active index with the archival selected
genus-three coefficient at both points, not the validity of that
selected-branch calculation within its own hypotheses. -/
noncomputable section
open scoped Classical Topology
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Finset Set Filter

def relativePeriodSampleAngles(s:ℝ):Angles:=![s^2/10000,1/4-s^2/10000,3/8,3/8]

theorem relative_period_sample_epsilon_pos {s:ℝ}(S:0<s):0<s^2/10000:=by positivity

theorem relative_period_sample_epsilon_small {s:ℝ}(S:0<s)(U:s≤1/5):
    s^2/10000<1/8:=by nlinarith [mul_nonneg S.le (show 0≤1/5-s by linarith)]

theorem relative_period_sample_principal {s:ℝ}(S:0<s)(U:s≤1/5):
    principalAngles (relativePeriodSampleAngles s):=by
  have ep:=relative_period_sample_epsilon_pos S
  have el:=relative_period_sample_epsilon_small S U
  refine ⟨?_,?_⟩
  · intro a
    fin_cases a
    · exact ep
    · change 0<(1/4:ℝ)-s^2/10000
      linarith
    · norm_num [relativePeriodSampleAngles]
    · norm_num [relativePeriodSampleAngles]
  · rw [Fin.sum_univ_four]
    change s^2/10000+(1/4-s^2/10000)+3/8+3/8=1
    ring

theorem relative_period_sample_central {s:ℝ}(S:0<s)(U:s≤1/5):
    centralPrincipalAngles (relativePeriodSampleAngles s):=by
  have ep:=relative_period_sample_epsilon_pos S
  have el:=relative_period_sample_epsilon_small S U
  intro a
  fin_cases a
  · change 0<s^2/10000∧s^2/10000<1/2
    exact ⟨ep,by linarith⟩
  · change 0<(1/4:ℝ)-s^2/10000∧1/4-s^2/10000<1/2
    constructor <;>linarith
  · norm_num [relativePeriodSampleAngles]
  · norm_num [relativePeriodSampleAngles]

theorem relative_period_sample_shift_central {s:ℝ}(S:0<s)(U:s≤1/5):
    centralPrincipalAngles (relativeTiltAngles (relativePeriodSampleAngles s) s):=by
  have ep:=relative_period_sample_epsilon_pos S
  have el:=relative_period_sample_epsilon_small S U
  intro a
  fin_cases a
  · change 0<s^2/10000+s∧s^2/10000+s<1/2
    constructor <;>linarith
  · change 0<(1/4:ℝ)-s^2/10000+s∧1/4-s^2/10000+s<1/2
    constructor <;>linarith
  · change 0<(3/8:ℝ)-s∧3/8-s<1/2
    constructor <;>linarith
  · change 0<(3/8:ℝ)-s∧3/8-s<1/2
    constructor <;>linarith

theorem relative_period_sample_shift_min {s:ℝ}(S:0<s)(U:s≤1/5):
    ∀a:Fin 4,s/2≤relativeTiltAngles (relativePeriodSampleAngles s) s a:=by
  have ep:=relative_period_sample_epsilon_pos S
  have el:=relative_period_sample_epsilon_small S U
  intro a
  fin_cases a
  · change s/2≤s^2/10000+s
    linarith
  · change s/2≤(1/4:ℝ)-s^2/10000+s
    linarith
  · change s/2≤(3/8:ℝ)-s
    linarith
  · change s/2≤(3/8:ℝ)-s
    linarith

theorem relative_period_sample_shape_lower {s:ℝ}(S:0<s)(U:s≤1/5):
    1/(64*(s^2/10000))≤selectedGenusThreeShapeSquared (relativePeriodSampleAngles s):=by
  let θ:=relativePeriodSampleAngles s
  let ε:=s^2/10000
  have P:=relative_period_sample_central S U
  have ep:0<ε:=relative_period_sample_epsilon_pos S
  have el:ε<1/8:=relative_period_sample_epsilon_small S U
  have K:1/64≤θ 1*θ 2*θ 3:=by
    change 1/64≤(1/4-ε)*(3/8)*(3/8)
    linarith
  have R:1/θ 0≤1/θ 0+1/θ 1+1/θ 2+1/θ 3:=by
    linarith [one_div_pos.mpr (P 1).1,one_div_pos.mpr (P 2).1,one_div_pos.mpr (P 3).1]
  have Q:(1/θ 0)^2≤(1/θ 0+1/θ 1+1/θ 2+1/θ 3)^2:=
    pow_le_pow_left₀ (one_div_nonneg.mpr (P 0).1.le) R 2
  have M:ε/64≤θ 0*θ 1*θ 2*θ 3:=by
    have E:=mul_le_mul_of_nonneg_left K ep.le
    change ε/64 ≤ ε*θ 1*θ 2*θ 3
    linarith only [E]
  have E:=mul_le_mul M Q (sq_nonneg _) (mul_nonneg (mul_nonneg (mul_nonneg (P 0).1.le (P 1).1.le) (P 2).1.le) (P 3).1.le)
  change ε/64*(1/ε)^2≤selectedGenusThreeShapeSquared θ at E
  rw [show ε/64*(1/ε)^2=1/(64*ε) by field_simp [ep.ne']] at E
  exact E

theorem relative_period_shifted_shape_upper {s:ℝ}(S:0<s){θ:Angles}(P:centralPrincipalAngles θ)
    (M:∀a:Fin 4,s/2≤θ a):selectedGenusThreeShapeSquared θ≤64/s^2:=by
  have q(a:Fin 4):1/θ a≤2/s:=by
    apply (div_le_div_iff₀ (P a).1 S).mpr
    linarith [M a]
  have Q:1/θ 0+1/θ 1+1/θ 2+1/θ 3≤8/s:=by
    have E:2/s+2/s+2/s+2/s=8/s:=by ring
    linarith [q 0,q 1,q 2,q 3]
  have H(a:Fin 4):θ a≤1:=by linarith [(P a).2]
  have A₁:θ 0*θ 1≤1:=by
    nlinarith [mul_le_mul (H 0) (H 1) (P 1).1.le (zero_le_one:0≤(1:ℝ))]
  have A₂:θ 0*θ 1*θ 2≤1:=by
    nlinarith [mul_le_mul A₁ (H 2) (P 2).1.le (zero_le_one:0≤(1:ℝ))]
  have A:θ 0*θ 1*θ 2*θ 3≤1:=by
    nlinarith [mul_le_mul A₂ (H 3) (P 3).1.le (zero_le_one:0≤(1:ℝ))]
  have B:0≤1/θ 0+1/θ 1+1/θ 2+1/θ 3:=by
    have a:=one_div_pos.mpr (P 0).1
    have b:=one_div_pos.mpr (P 1).1
    have c:=one_div_pos.mpr (P 2).1
    have d:=one_div_pos.mpr (P 3).1
    linarith
  have C:=pow_le_pow_left₀ B Q 2
  have E:=mul_le_mul A C (sq_nonneg _) (zero_le_one:0≤(1:ℝ))
  unfold selectedGenusThreeShapeSquared
  rw [show 64/s^2=1*(8/s)^2 by ring]
  exact E

theorem relative_period_sample_shape_gap {s:ℝ}(S:0<s)(U:s≤1/5):
    selectedGenusThreeShapeSquared (relativeTiltAngles (relativePeriodSampleAngles s) s)<
      selectedGenusThreeShapeSquared (relativePeriodSampleAngles s):=by
  have A:=relative_period_sample_shape_lower S U
  have B:=relative_period_shifted_shape_upper S (relative_period_sample_shift_central S U)
    (relative_period_sample_shift_min S U)
  have G:64/s^2<1/(64*(s^2/10000)):=by
    have P:0<s^2:=sq_pos_of_pos S
    apply (div_lt_div_iff₀ P (by positivity)).mpr
    nlinarith
  exact lt_of_le_of_lt B (lt_of_lt_of_le G A)

theorem relative_tilt_angles_continuous(s:ℝ):Continuous (fun θ:Angles=>relativeTiltAngles θ s):=
  continuous_id.add continuous_const

theorem relative_period_generic_shape_gap {s:ℝ}(S:0<s)(U:s≤1/5):
    ∃θ:Angles,principalAngles θ∧centralPrincipalAngles θ∧
      centralPrincipalAngles (relativeTiltAngles θ s)∧integerIndependent θ∧
      selectedGenusThreeShapeSquared (relativeTiltAngles θ s)<selectedGenusThreeShapeSquared θ:=by
  let θ:=relativePeriodSampleAngles s
  have P:=relative_period_sample_central S U
  have T:=relative_period_sample_shift_central S U
  have C:=selected_shape_squared_continuous_at P
  have D:ContinuousAt (fun x:Angles=>selectedGenusThreeShapeSquared (relativeTiltAngles x s)) θ:=
    ContinuousAt.comp (f:=fun x:Angles=>relativeTiltAngles x s) (g:=selectedGenusThreeShapeSquared)
      (selected_shape_squared_continuous_at T) (relative_tilt_angles_continuous s).continuousAt
  have G:=D.eventually_lt C (relative_period_sample_shape_gap S U)
  have A:∀ᶠx in 𝓝 θ,centralPrincipalAngles x:=central_principal_angles_open.mem_nhds P
  have B:∀ᶠx in 𝓝 θ,centralPrincipalAngles (relativeTiltAngles x s):=
    (relative_tilt_angles_continuous s).continuousAt.eventually (central_principal_angles_open.mem_nhds T)
  obtain ⟨ε,ep,E⟩:=Metric.eventually_nhds_iff.mp ((A.and B).and G)
  obtain ⟨w,M,Pr,I⟩:=every_principal_angle_neighborhood_has_independent_point
    (relative_period_sample_principal S U) Metric.isOpen_ball (Metric.mem_ball_self ep)
  obtain ⟨⟨H,J⟩,L⟩:=E (Metric.mem_ball.mp M)
  exact ⟨w,Pr,H,J,I,L⟩

theorem relative_period_integer_independent {θ:Angles}(I:integerIndependent θ){k:ℕ}(hk:0<k)(m:ℤ):
    integerIndependent (relativeTiltAngles θ ((m:ℝ)/(k:ℝ))):=by
  intro a b c d E
  have K:(k:ℝ)≠0:=by exact_mod_cast hk.ne'
  change (a:ℝ)*(θ 0+(m:ℝ)/(k:ℝ))+(b:ℝ)*(θ 1+(m:ℝ)/(k:ℝ))+
    (c:ℝ)*(θ 2+(-((m:ℝ)/(k:ℝ))))=(d:ℝ) at E
  have F:(((k:ℤ)*a:ℤ):ℝ)*θ 0+(((k:ℤ)*b:ℤ):ℝ)*θ 1+(((k:ℤ)*c:ℤ):ℝ)*θ 2=
      (((k:ℤ)*d-m*(a+b-c):ℤ):ℝ):=by
    push_cast
    field_simp [K] at E
    linarith only [E]
  obtain ⟨A,B,C,D⟩:=I _ _ _ _ F
  have kn:(k:ℤ)≠0:=by exact_mod_cast hk.ne'
  have A':a=0:=(mul_eq_zero.mp A).resolve_left kn
  have B':b=0:=(mul_eq_zero.mp B).resolve_left kn
  have C':c=0:=(mul_eq_zero.mp C).resolve_left kn
  subst a;subst b;subst c
  simp only [add_zero,sub_zero,mul_zero] at D
  exact ⟨rfl,rfl,rfl,(mul_eq_zero.mp D).resolve_left kn⟩

#print axioms relative_period_sample_shape_gap
#print axioms relative_period_generic_shape_gap
#print axioms relative_period_integer_independent
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
