import AdS4CFT3.ThermalQuotientEuclideanMetric

/-! Bounds on the **true derivative** of the matched BF zero mode, from
positive consecutive Euler moments. These handle gravitational lapse
integrability without assuming an unproved differentiated UV expansion. -/
namespace AdS4CFT3.Scalar.Thermal
open Real Complex Set Filter MeasureTheory
open scoped Topology
noncomputable section

lemma qRed_moment_bounds {u:ℝ}(U:0<u):
    0≤(moment (1/4) (3/4) 0 1 u).re ∧ u*(moment (1/4) (3/4) 0 1 u).re≤2*qRed u:=by
  let M:=volume.restrict (Ioi (0:ℝ))
  let φ:=fun j:ℕ=>fun y:ℝ=>(thermalJet (1/4) (3/4) 0 j u y).re
  have I(j:ℕ):Integrable (φ j) M:=(bfJet_int (a:=1/4) (b:=3/4) (by norm_num) (by norm_num) U j).re
  have E(j:ℕ):(moment (1/4) (3/4) 0 j u).re=∫y,φ j y ∂M:=(integral_re (bfJet_int (a:=1/4) (b:=3/4) (by norm_num) (by norm_num) U j)).symm
  have N(y:ℝ)(Y:0<y):0≤φ 0 y:=by unfold φ;rw[qTest_eq u y U Y,Complex.ofReal_re];positivity
  have B(y:ℝ)(Y:0<y):φ 1 y=φ 0 y/(y+u):=by unfold φ;rw[jet_shift _ _ _ _ (by linarith:0<y+u),pow_one,qTest_eq u y U Y,←Complex.ofReal_div,Complex.ofReal_re,Complex.ofReal_re]
  rw[E 1];constructor
  · apply integral_nonneg_of_ae;filter_upwards[ae_restrict_mem (μ:=volume) (measurableSet_Ioi (a:=(0:ℝ)))] with y Y;rw[B y Y];exact div_nonneg (N y Y) (by linarith [show 0<y from Y])
  · rw[qRed,eulerMode,E 0,show 2*((∫y,φ 0 y ∂M)/2)=∫y,φ 0 y ∂M by ring]
    rw[←integral_const_mul];apply integral_mono_ae ((I 1).const_mul _) (I 0)
    filter_upwards[ae_restrict_mem (μ:=volume) (measurableSet_Ioi (a:=(0:ℝ)))] with y Y
    rw[B y Y,←mul_div_assoc];apply (div_le_iff₀ (by linarith [show 0<y from Y])).mpr;nlinarith [mul_nonneg (N y Y) (show 0<y from Y).le]
lemma qRed_d_bound {u:ℝ}(U:0<u): -(qRed u)/4≤u*deriv qRed u ∧ u*deriv qRed u≤0:=by
  have E:=(bfEuler_jets (a:=1/4) (b:=3/4) (by norm_num) (by norm_num) U).1
  have J:=((Complex.reCLM.hasFDerivAt.comp_hasDerivAt u E).div_const 2).deriv
  change deriv qRed u=((-(1/4:ℂ)*moment (1/4) (3/4) 0 1 u).re)/2 at J
  rw[Complex.mul_re] at J;norm_num at J;obtain ⟨N,B⟩:=qRed_moment_bounds U
  rw[J];constructor <;> nlinarith [mul_nonneg U.le N]
lemma qStatic_slope {u:ℝ}(U:0<u):qStatic u/2≤u*deriv qStatic u ∧ u*deriv qStatic u≤3/4*qStatic u:=by
  have J:=(Real.hasDerivAt_rpow_const (x:=u) (p:=(3/4:ℝ)) (Or.inl U.ne')).fun_mul (qRed_diff U).hasDerivAt
  change HasDerivAt qStatic _ u at J
  have B:=qRed_d_bound U;have X:=mul_le_mul_of_nonneg_left B.1 (Real.rpow_pos_of_pos U (3/4:ℝ)).le
  have Y:=mul_le_mul_of_nonneg_left B.2 (Real.rpow_pos_of_pos U (3/4:ℝ)).le
  rw[J.deriv,Real.rpow_sub_one U.ne'];unfold qStatic;constructor <;> field_simp[U.ne'] <;> nlinarith [mul_le_mul_of_nonneg_left X U.le,mul_le_mul_of_nonneg_left Y U.le]
lemma qStatic_dpos {u:ℝ}(U:0<u):0<deriv qStatic u:=pos_of_mul_pos_right ((half_pos (qStatic_pos U)).trans_le (qStatic_slope U).1) U.le
lemma qStatic_zero:qStatic 0=0:=by norm_num[qStatic,Real.zero_rpow]
lemma qStatic_cont:ContinuousOn qStatic (Icc 0 1):=by
  intro u U;rcases U.1.eq_or_lt with E|P
  · subst u
    have P:Tendsto (fun u:ℝ=>u^(5/8:ℝ)) (𝓝[>]0) (𝓝 0):=by simpa using ((Real.continuousAt_rpow_const 0 (5/8) (Or.inr (by norm_num))).continuousWithinAt (s:=Ioi (0:ℝ))).tendsto
    have Z:ContinuousWithinAt qStatic (Ioi (0:ℝ)) 0:=by
      rw[ContinuousWithinAt,qStatic_zero];apply (by simpa using P.mul qScaled_zero : Tendsto (fun u:ℝ=>u^(5/8:ℝ)*(u^(1/8:ℝ)*qRed u)) (𝓝[>]0) (𝓝 0)).congr'
      filter_upwards[self_mem_nhdsWithin] with u H;unfold qStatic;rw[←mul_assoc,←Real.rpow_add (show 0<u from H)];norm_num
    exact (continuousWithinAt_Ioi_iff_Ici.mp Z).mono Icc_subset_Ici_self
  · exact (qStatic_diff P).continuousAt.continuousWithinAt
#print axioms qStatic_slope
end
end AdS4CFT3.Scalar.Thermal
