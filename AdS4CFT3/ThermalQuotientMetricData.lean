import AdS4CFT3.ThermalQuotientBackreaction

/-! Actual UV mass-log coefficient and regular horizon surface gravity.
The temperature statement is at fixed horizon area and normalized boundary
time. It does not compare free energies of dynamical gravitational saddles. -/
namespace AdS4CFT3.Scalar.Thermal
open Real Complex Filter Set MeasureTheory
open scoped Topology
noncomputable section

def qLogSlope (u:ℝ):ℝ:=u*deriv qStatic u/qStatic u
lemma qLogSlope_bounds {u:ℝ}(U:0<u):qLogSlope u∈Icc (1/2:ℝ) (3/4):=by
  unfold qLogSlope;constructor
  · apply (le_div_iff₀ (qStatic_pos U)).mpr;linarith [(qStatic_slope U).1]
  · exact (div_le_iff₀ (qStatic_pos U)).mpr (qStatic_slope U).2
lemma qRed_deriv_value {u:ℝ}(U:0<u):deriv qRed u=(deriv (eulerMode (1/4) (3/4) 0) u).re/2:=
  ((Complex.reCLM.hasFDerivAt.comp_hasDerivAt u (bfEuler_jets (a:=1/4) (b:=3/4) (by norm_num) (by norm_num) U).1.differentiableAt.hasDerivAt).div_const 2).deriv
lemma qRed_flux:Tendsto (fun u:ℝ=>u*deriv qRed u) (𝓝[>]0) (𝓝 (-(1/2:ℝ))):=by
  have L:=(Complex.continuous_re.tendsto _).comp (bfEuler_flux (a:=1/4) (b:=3/4) (by norm_num) (by norm_num))
  apply (by simpa [neg_div] using L.div_const 2 : Tendsto (fun u:ℝ=>((u:ℂ)*deriv (eulerMode (1/4) (3/4) 0) u).re/2) (𝓝[>]0) (𝓝 (-(1/2:ℝ)))).congr'
  filter_upwards[self_mem_nhdsWithin] with u U;rw[qRed_deriv_value (show 0<u from U),Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero];ring
lemma qSlope_formula {u:ℝ}(U:0<u):qLogSlope u=3/4+(u*deriv qRed u)/qRed u:=by
  have J:=(Real.hasDerivAt_rpow_const (x:=u) (p:=(3/4:ℝ)) (Or.inl U.ne')).fun_mul (qRed_diff U).hasDerivAt;change HasDerivAt qStatic _ u at J
  rw[qLogSlope,J.deriv,Real.rpow_sub_one U.ne',qStatic];field_simp[U.ne',(qRed_positive U).ne',(Real.rpow_pos_of_pos U (3/4:ℝ)).ne'] <;> ring
lemma qRed_ratio:Tendsto (fun u:ℝ=>qRed u/qLarge u) (𝓝[>]0) (𝓝 1):=by simpa only[inv_div,inv_one] using qRel_one.inv₀ one_ne_zero
lemma qSlope_limit:Tendsto qLogSlope (𝓝[>]0) (𝓝 (3/4:ℝ)):=by
  have A:Tendsto (fun u=>(qRed u)⁻¹) (𝓝[>]0) (𝓝 0):=by
    apply (by simpa using qRel_one.mul qRef_zero : Tendsto (fun u=>qLarge u/qRed u*qRef u) (𝓝[>]0) (𝓝 0)).congr'
    filter_upwards[self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds zero_lt_one)] with u U B
    unfold qRef;field_simp[(qLarge_pos ⟨U,B⟩).ne',(qRed_positive (show 0<u from U)).ne']
  apply (by simpa using (qRed_flux.mul A).const_add (3/4:ℝ) : Tendsto (fun u=>3/4+(u*deriv qRed u)*(qRed u)⁻¹) (𝓝[>]0) (𝓝 (3/4:ℝ))).congr'
  filter_upwards[self_mem_nhdsWithin] with u U;rw[qSlope_formula (show 0<u from U),div_eq_mul_inv (u*deriv qRed u)]
lemma qMass_factored (γ:ℝ){u:ℝ}(U:0<u):qMass2 γ u= -γ*(1-u)*qRed u^2*qLogSlope u:=by
  have S:=qP_mass U;unfold qMass2 qLogSlope;field_simp[(qStatic_pos U).ne'];linear_combination (-γ*deriv qStatic u)*S
theorem mass_BF_log_squared (γ:ℝ):Tendsto (fun u=>qMass2 γ u/qLarge u^2) (𝓝[>]0) (𝓝 (-(3/4:ℝ)*γ)):=by
  have A:Tendsto (fun u:ℝ=>1-u) (𝓝[>]0) (𝓝 1):=by simpa using (continuous_const.sub continuous_id).continuousAt (x:=(0:ℝ)) |>.continuousWithinAt.tendsto (s:=Ioi 0) (f:=fun u:ℝ=>1-u)
  have L:=(((A.const_mul (-γ)).mul (qRed_ratio.pow 2)).mul qSlope_limit)
  apply (by simpa [mul_comm] using L : Tendsto (fun u:ℝ=> -γ*(1-u)*(qRed u/qLarge u)^2*qLogSlope u) (𝓝[>]0) (𝓝 (-(3/4:ℝ)*γ))).congr'
  filter_upwards[self_mem_nhdsWithin] with u U;rw[qMass_factored γ (show 0<u from U),div_pow];ring
lemma qStatic_horizon_slope:deriv qStatic 1=(9/16)*qStatic 1:=by
  let f:=eulerMode (1/4) (3/4) 0
  have A:=bfEuler_gauss (a:=1/4) (b:=3/4) (by norm_num) (by norm_num) zero_lt_one
  have D:deriv f 1= -(3/16:ℂ)*f 1:=by unfold forwardGauss at A;change deriv (eulerMode (1/4) (3/4) 0) 1=_;unfold f;norm_num at A ⊢;linear_combination -A
  have R:=congrArg Complex.re D
  have S:deriv qRed 1= -(3/16)*qRed 1:=by rw[qRed_deriv_value zero_lt_one];unfold qRed;change (deriv f 1).re/2= -(3/16:ℝ)*((f 1).re/2);rw[D,Complex.mul_re];norm_num <;> ring
  have J:=(Real.hasDerivAt_rpow_const (x:=1) (p:=(3/4:ℝ)) (Or.inl one_ne_zero)).fun_mul (qRed_diff zero_lt_one).hasDerivAt
  change HasDerivAt qStatic _ 1 at J;rw[J.deriv,qStatic,S];norm_num;ring
lemma qMass_horizon_jet (γ:ℝ):HasDerivAt (qMass2 γ) (9*γ/16*qStatic 1^2) 1:=by
  apply ((((qP_jet zero_lt_one).fun_mul (qStatic_diff2 zero_lt_one).hasDerivAt).const_mul (-γ)).fun_mul (qStatic_diff zero_lt_one).hasDerivAt).congr_deriv
  rw[qStatic_horizon_slope,qP];norm_num;ring
def qPerturbedBlack (γ ε r:ℝ):ℝ:=qBlack r (ε*qMass2 γ (r^(-(2:ℝ))))
lemma qBlack_horizon_jet (γ ε:ℝ):HasDerivAt (qPerturbedBlack γ ε) (2+ε*(9*γ/4*qStatic 1^2)) 1:=by
  have U:=Real.hasDerivAt_rpow_const (x:=1) (p:=(-(2:ℝ))) (Or.inl one_ne_zero)
  have M:=((qMass_horizon_jet γ).comp_of_eq 1 U (by norm_num)).const_mul ε
  apply (qBlack_jet one_ne_zero M).congr_deriv;unfold qBlackD;norm_num [qMass_horizon];ring
def qTemperature4π (γ ε:ℝ):ℝ:=Real.exp (-(ε*qLapse2 γ 1))*deriv (qPerturbedBlack γ ε) 1
def qTemperatureCoeff (γ:ℝ):ℝ:=9*γ/4*qStatic 1^2-2*qLapse2 γ 1
theorem horizon_temperature_jet (γ:ℝ):HasDerivAt (qTemperature4π γ) (qTemperatureCoeff γ) 0:=by
  have E:qTemperature4π γ=(fun ε:ℝ=>Real.exp (-(ε*qLapse2 γ 1))*(2+ε*(9*γ/4*qStatic 1^2))):=funext fun ε=>by rw[qTemperature4π,(qBlack_horizon_jet γ ε).deriv]
  rw[E];apply ((((hasDerivAt_id (0:ℝ)).mul_const (qLapse2 γ 1)).neg.exp).fun_mul (((hasDerivAt_id (0:ℝ)).mul_const (9*γ/4*qStatic 1^2)).const_add 2)).congr_deriv
  unfold qTemperatureCoeff;norm_num;ring
theorem fixed_area_temperature_bounds {γ:ℝ}(G:0<γ):
    (3/4)*γ*qStatic 1^2≤qTemperatureCoeff γ ∧ qTemperatureCoeff γ≤(5/4)*γ*qStatic 1^2:=by
  obtain ⟨L,B⟩:=qRedshift_bounds;unfold qTemperatureCoeff qLapse2;constructor <;> nlinarith [mul_le_mul_of_nonneg_left L G.le,mul_le_mul_of_nonneg_left B G.le]
#print axioms mass_BF_log_squared
#print axioms horizon_temperature_jet
#print axioms fixed_area_temperature_bounds
end
end AdS4CFT3.Scalar.Thermal
