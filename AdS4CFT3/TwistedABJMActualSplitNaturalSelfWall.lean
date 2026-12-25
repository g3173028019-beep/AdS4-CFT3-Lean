import AdS4CFT3.TwistedABJMActualSplitJointPairPotential
/-! # Actual split paired self walls and radial reflection

For each finite positive complementary half-angle a,b, the exact diagonal
matter ratio is (sin b+sin δ)/(sin a−sin δ). The real logarithm diverges
with opposite signs at the two genuine matter walls, including maximally
degenerate endpoints a or b=π/2. Radial reflection remains exact despite
the broken angular-reflection symmetry. This supplies the unilateral
diagonal forces that rule out angle-wall constrained maxima.
-/
noncomputable section
open scoped Classical Topology ComplexConjugate
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Set Complex Filter

theorem actual_split_natural_zero_allowed(a b:ℝ)(P:actualSplitNaturalParameters a b):
    (0:ℝ)∈actualSplitAllowedAngles a b:=⟨neg_neg_of_pos P.2.2.1,P.1⟩

theorem actual_split_natural_matter_radial_symmetry(a b:ℝ)(P:actualSplitNaturalParameters a b)(t α:ℝ)
    (A:α∈actualSplitAllowedAngles a b):
    actualSplitNaturalOccupancy a b α (-t)=1-actualSplitNaturalOccupancy a b α t∧
    actualSplitRealMatter a b (-t) α=actualSplitRealMatter a b t α:=by
  let s:=actualFixedAngleLogPoint α t
  have R:=actual_split_natural_log_radial_reflection a b P s ((actual_split_allowed_angle_strip a b t α).mpr A)
  have E: -conj s=actualFixedAngleLogPoint α (-t):=by
    unfold s actualFixedAngleLogPoint
    simp only [map_add,map_mul,Complex.conj_ofReal,Complex.conj_I,ofReal_neg]
    ring
  rw [E] at R
  have I0:=congrArg Complex.im R
  have R0:=congrArg Complex.re R
  simp only [Complex.sub_im,Complex.conj_im,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
    Complex.I_re,Complex.I_im,mul_one,mul_zero,add_zero] at I0
  simp only [Complex.sub_re,Complex.conj_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    Complex.I_re,Complex.I_im,mul_one,mul_zero,sub_zero] at R0
  constructor
  · unfold actualSplitNaturalOccupancy
    field_simp [Real.pi_ne_zero]
    linarith
  · exact R0

theorem actual_split_natural_self_real_formula(a b:ℝ)(P:actualSplitNaturalParameters a b)(α:ℝ)
    (A:α∈actualSplitAllowedAngles a b):
    actualSplitRealMatter a b 0 α=Real.log ((Real.sin b+Real.sin α)/(Real.sin a-Real.sin α)):=by
  let s:=actualFixedAngleLogPoint α 0
  have S:actualSplitNaturalStrip a b s:=(actual_split_allowed_angle_strip a b 0 α).mpr A
  have E:s=(α:ℂ)*I:=by simp [s,actualFixedAngleLogPoint]
  have T:Complex.sinh s=(Real.sin α:ℂ)*I:=by rw [E,Complex.sinh_mul_I,Complex.ofReal_sin]
  have N:actualSplitNaturalNumerator b s=((Real.sin b+Real.sin α:ℝ):ℂ):=by
    unfold actualSplitNaturalNumerator
    rw [T]
    simp only [Complex.ofReal_add,Complex.ofReal_sub]
    have V: (I:ℂ)^2= -1:=Complex.I_sq
    linear_combination -((Real.sin α:ℂ)+(Real.sin b:ℂ))*V
  have D:actualSplitNaturalDenominator a s=((Real.sin a-Real.sin α:ℝ):ℂ):=by
    unfold actualSplitNaturalDenominator
    rw [T]
    simp only [Complex.ofReal_add,Complex.ofReal_sub]
    have V: (I:ℂ)^2= -1:=Complex.I_sq
    linear_combination ((Real.sin α:ℂ)-(Real.sin a:ℂ))*V
  have H:=actual_split_natural_trig a b P s S
  have SI:s.im=α:=by simp [s,actualFixedAngleLogPoint,Complex.mul_im]
  rw [SI] at H
  have U:0<Real.sin b+Real.sin α:=by linarith [H.2.1]
  have V:0<Real.sin a-Real.sin α:=by linarith [H.2.2]
  unfold actualSplitRealMatter
  change (actualSplitNaturalLogEdge a b s).re=_
  unfold actualSplitNaturalLogEdge
  rw [N,D]
  simp only [Complex.sub_re,Complex.log_re,Complex.mul_re,ofReal_re,ofReal_im,I_re,I_im,
    zero_mul,mul_zero,sub_zero,Complex.norm_real,Real.norm_eq_abs,abs_of_pos U,abs_of_pos V]
  rw [Real.log_div U.ne' V.ne']

theorem actual_split_natural_self_upper_unbounded(a b:ℝ)(P:actualSplitNaturalParameters a b)
    (M c:ℝ)(C:c<a):
    ∃δ:ℝ,c<δ∧δ∈actualSplitAllowedAngles a b∧M<actualSplitRealMatter a b 0 δ:=by
  let q:=Real.exp M
  have Q:0<q:=Real.exp_pos _
  have SA:0<Real.sin a:=Real.sin_pos_of_pos_of_lt_pi P.1 (by linarith [P.2.1,Real.pi_pos])
  have SB:0<Real.sin b:=Real.sin_pos_of_pos_of_lt_pi P.2.2.1 (by linarith [P.2.2.2,Real.pi_pos])
  have H:(q*Real.sin a-Real.sin b)/(q+1)<Real.sin a:=
    (div_lt_iff₀ (by positivity)).mpr (by nlinarith)
  have L:Tendsto Real.sin (𝓝[<] a) (𝓝 (Real.sin a)):=
    (Real.continuous_sin.continuousAt (x:=a)).mono_left nhdsWithin_le_nhds
  have Near:=L.eventually (eventually_gt_nhds H)
  have cNear:∀ᶠδ in 𝓝[<] a,c<δ:=(eventually_gt_nhds C).filter_mono nhdsWithin_le_nhds
  have bNear:∀ᶠδ in 𝓝[<] a,-b<δ:=(eventually_gt_nhds (show -b<a by linarith [P.1,P.2.2.1])).filter_mono nhdsWithin_le_nhds
  have aNear:∀ᶠδ in 𝓝[<] a,δ<a:=self_mem_nhdsWithin
  obtain ⟨δ,T,U,V,W⟩:=(Near.and (cNear.and (bNear.and aNear))).exists
  have S:δ∈actualSplitAllowedAngles a b:=⟨V,W⟩
  refine ⟨δ,U,S,?_⟩
  rw [actual_split_natural_self_real_formula a b P δ S]
  have F:=actual_split_natural_trig a b P (actualFixedAngleLogPoint δ 0) ((actual_split_allowed_angle_strip a b 0 δ).mpr S)
  simp only [actualFixedAngleLogPoint,ofReal_zero,zero_add,Complex.mul_im,ofReal_re,I_im,ofReal_im,I_re,mul_one,mul_zero,add_zero] at F
  have D:0<Real.sin a-Real.sin δ:=by linarith [F.2.2]
  have T':q*Real.sin a-Real.sin b<Real.sin δ*(q+1):=(div_lt_iff₀ (by positivity)).mp T
  have E:q<(Real.sin b+Real.sin δ)/(Real.sin a-Real.sin δ):=(lt_div_iff₀ D).mpr (by nlinarith)
  simpa [q] using Real.log_lt_log Q E

theorem actual_split_natural_self_lower_unbounded(a b:ℝ)(P:actualSplitNaturalParameters a b)
    (M c:ℝ)(C:-b<c):
    ∃δ:ℝ,δ<c∧δ∈actualSplitAllowedAngles a b∧actualSplitRealMatter a b 0 δ<M:=by
  let q:=Real.exp M
  have Q:0<q:=Real.exp_pos _
  have SA:0<Real.sin a:=Real.sin_pos_of_pos_of_lt_pi P.1 (by linarith [P.2.1,Real.pi_pos])
  have SB:0<Real.sin b:=Real.sin_pos_of_pos_of_lt_pi P.2.2.1 (by linarith [P.2.2.2,Real.pi_pos])
  have H:Real.sin (-b)<(q*Real.sin a-Real.sin b)/(q+1):=by
    rw [Real.sin_neg]
    exact (lt_div_iff₀ (by positivity)).mpr (by nlinarith [mul_pos Q SA,mul_pos Q SB])
  have L:Tendsto Real.sin (𝓝[>] (-b)) (𝓝 (Real.sin (-b))):=
    (Real.continuous_sin.continuousAt (x:=-b)).mono_left nhdsWithin_le_nhds
  have Near:=L.eventually (eventually_lt_nhds H)
  have cNear:∀ᶠδ in 𝓝[>] (-b),δ<c:=(eventually_lt_nhds C).filter_mono nhdsWithin_le_nhds
  have aNear:∀ᶠδ in 𝓝[>] (-b),δ<a:=(eventually_lt_nhds (show -b<a by linarith [P.1,P.2.2.1])).filter_mono nhdsWithin_le_nhds
  have bNear:∀ᶠδ in 𝓝[>] (-b),-b<δ:=self_mem_nhdsWithin
  obtain ⟨δ,T,U,V,W⟩:=(Near.and (cNear.and (aNear.and bNear))).exists
  have S:δ∈actualSplitAllowedAngles a b:=⟨W,V⟩
  refine ⟨δ,U,S,?_⟩
  rw [actual_split_natural_self_real_formula a b P δ S]
  have F:=actual_split_natural_trig a b P (actualFixedAngleLogPoint δ 0) ((actual_split_allowed_angle_strip a b 0 δ).mpr S)
  simp only [actualFixedAngleLogPoint,ofReal_zero,zero_add,Complex.mul_im,ofReal_re,I_im,ofReal_im,I_re,mul_one,mul_zero,add_zero] at F
  have D:0<Real.sin a-Real.sin δ:=by linarith [F.2.2]
  have U0:0<Real.sin b+Real.sin δ:=by linarith [F.2.1]
  have T':Real.sin δ*(q+1)<q*Real.sin a-Real.sin b:=(lt_div_iff₀ (by positivity)).mp T
  have E:(Real.sin b+Real.sin δ)/(Real.sin a-Real.sin δ)<q:=(div_lt_iff₀ D).mpr (by nlinarith)
  simpa [q] using Real.log_lt_log (div_pos U0 D) E

#print axioms actual_split_natural_matter_radial_symmetry
#print axioms actual_split_natural_self_real_formula
#print axioms actual_split_natural_self_upper_unbounded
#print axioms actual_split_natural_self_lower_unbounded
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
