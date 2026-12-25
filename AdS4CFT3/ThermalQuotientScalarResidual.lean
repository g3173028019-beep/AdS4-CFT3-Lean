import AdS4CFT3.ThermalQuotientCoupledResponse

/-! Evaluate the nonlinear, backreacted divergence-form scalar equation
on one common Taylor field and metric: the residual is exactly a polynomial
beginning at order five. This is a controlled perturbative solution, not a
claim of an exact finite-amplitude fully coupled saddle. -/
namespace AdS4CFT3.Scalar.Thermal
open Real Filter Set
open scoped Topology
noncomputable section

def qTaylorScalar (g γ a u:ℝ):ℝ:=a*qStatic u+a^3*qThird g γ u
def qTaylorMass (γ a u:ℝ):ℝ:=a^2*qMass2 γ u
def qTaylorLapse (γ a u:ℝ):ℝ:=a^2*qLapse2 γ u
def qMetricKG (g:ℝ)(m χ v:ℝ→ℝ)(u:ℝ):ℝ:=
  Real.exp (χ u)*deriv (fun x=>Real.exp (-(χ x))*(qP x-2*x*m x)*deriv v x) u+
  (9/16)*u^(-(5/2):ℝ)*v u-g/4*u^(-(5/2):ℝ)*(v u)^3
lemma qTaylor_d (g γ a:ℝ){u:ℝ}(U:u∈Ioc (0:ℝ) 1):HasDerivAt (qTaylorScalar g γ a) (a*deriv qStatic u+a^3*deriv (qThird g γ) u) u:=
  ((qStatic_diff U.1).hasDerivAt.const_mul a).fun_add ((qThird_jet g γ U).hasDerivAt.const_mul (a^3))
lemma qTaylor_dd (g γ a:ℝ){u:ℝ}(U:u∈Ioo (0:ℝ) 1):HasDerivAt (deriv (qTaylorScalar g γ a)) (a*deriv (deriv qStatic) u+a^3*deriv (deriv (qThird g γ)) u) u:=by
  have E:deriv (qTaylorScalar g γ a)=ᶠ[𝓝 u] fun x=>a*deriv qStatic x+a^3*deriv (qThird g γ) x:=by filter_upwards[isOpen_Ioo.mem_nhds U] with x V using (qTaylor_d g γ a ⟨V.1,V.2.le⟩).deriv
  exact (((qStatic_diff2 U.1).hasDerivAt.const_mul a).fun_add ((qThird_jet2 g γ U).hasDerivAt.const_mul (a^3))).congr_of_eventuallyEq E
lemma qTaylor_mass_d (γ a:ℝ){u:ℝ}(U:u∈Ioo (0:ℝ) 1):HasDerivAt (qTaylorMass γ a) (a^2*deriv (qMass2 γ) u) u:=(qMass_jet γ U).differentiableAt.hasDerivAt.const_mul _
lemma qTaylor_lapse_d (γ a:ℝ){u:ℝ}(U:u∈Ioc (0:ℝ) 1):HasDerivAt (qTaylorLapse γ a) (a^2*deriv (qLapse2 γ) u) u:=(qLapse_jet γ U).differentiableAt.hasDerivAt.const_mul _
lemma qMetricKG_eval {m χ v:ℝ→ℝ}(g:ℝ){u:ℝ}(U:0<u)(M:DifferentiableAt ℝ m u)(C:DifferentiableAt ℝ χ u)(V:DifferentiableAt ℝ (deriv v) u):
    qMetricKG g m χ v u=qLinear v u-((2*m u+2*u*deriv m u)*deriv v u+2*u*m u*deriv (deriv v) u+deriv χ u*qP u*deriv v u)+
        deriv χ u*(2*u*m u)*deriv v u-g/4*u^(-(5/2):ℝ)*v u^3:=by
  have J:=(((C.hasDerivAt.neg.exp).fun_mul ((qP_jet U).differentiableAt.hasDerivAt.sub (((hasDerivAt_id u).const_mul 2).fun_mul M.hasDerivAt))).fun_mul V.hasDerivAt).deriv
  simp only[Pi.neg_apply,Pi.mul_apply,Pi.sub_apply,id_eq,mul_one] at J
  unfold qMetricKG;rw[J];unfold qLinear;simp only[Real.exp_neg,Pi.neg_apply,Pi.mul_apply,Pi.sub_apply,id_eq,mul_one];field_simp[(Real.exp_ne_zero (χ u))] <;> ring
/-- At each exterior point the fifth, seventh and ninth coefficients are
finite actual functions of the determined fields; no 'small' assumption on
a is needed to verify the exact residual identity. -/
theorem coupled_scalar_residual (g γ:ℝ){u:ℝ}(U:u∈Ioo (0:ℝ) 1):
    ∃b₅ b₇ b₉:ℝ,∀a:ℝ,qMetricKG g (qTaylorMass γ a) (qTaylorLapse γ a) (qTaylorScalar g γ a) u=
      a^5*(b₅+a^2*(b₇+a^2*b₉)):=by
  let b:=qThird g γ;let s:=u^(-(5/2):ℝ)
  refine ⟨-qMetricLinear γ b u+qMetricQuadratic γ qStatic u-(3*g/4)*s*(qStatic u)^2*b u,
    qMetricQuadratic γ b u-(3*g/4)*s*qStatic u*(b u)^2,-g/4*s*(b u)^3,?_⟩
  intro a;have P:u∈Ioc (0:ℝ) 1:=⟨U.1,U.2.le⟩
  rw[qMetricKG_eval g U.1 (qTaylor_mass_d γ a U).differentiableAt (qTaylor_lapse_d γ a P).differentiableAt (qTaylor_dd g γ a U).differentiableAt]
  unfold qLinear qMetricLinear qMetricQuadratic;rw[(qTaylor_d g γ a P).deriv,(qTaylor_dd g γ a U).deriv,(qTaylor_mass_d γ a U).deriv,(qTaylor_lapse_d γ a P).deriv];unfold qTaylorMass qTaylorScalar
  have Z:=qLinear_static U;have B:=sourced_cubic_Einstein_KG g γ U
  unfold qLinear at Z B;unfold qMetricLinear at B;unfold b s;linear_combination a*Z+a^3*B
#print axioms coupled_scalar_residual
end
end AdS4CFT3.Scalar.Thermal
