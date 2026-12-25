import AdS4CFT3.ThermalQuotientScalarResidual

/-! Both coordinate Einstein constraints and the Klein--Gordon equation
on the *same* reconstructed fields, with exact residual orders. -/
namespace AdS4CFT3.Scalar.Thermal
open Real Filter Set
open scoped Topology
noncomputable section

def qMassConstraint (g γ:ℝ)(m φ:ℝ→ℝ)(u:ℝ):ℝ:=deriv m u+
  γ*((qP u-2*u*m u)*(deriv φ u)^2-(9/16)*u^(-(5/2):ℝ)*(φ u)^2+g/8*u^(-(5/2):ℝ)*(φ u)^4)
def qLapseConstraint (γ:ℝ)(χ φ:ℝ→ℝ)(u:ℝ):ℝ:=deriv χ u-2*γ*u*(deriv φ u)^2
/-- These are the very constraints obtained by contracting the spacetime Ricci
tensor, after the true change of radius and potential V(φ)=−9φ²/8+gφ⁴/4. -/
theorem einstein_constraint_coordinates (g γ m mᵤ χᵤ φ z:ℝ){u:ℝ}(U:0<u):
    let r:=1/sqrt u
    let dr:= -(2*u*sqrt u)
    (dr*mᵤ-γ*r^2*(qBlack r m*(dr*z)^2/2+(-(9/8)*φ^2+g/4*φ^4))=
      dr*(mᵤ+γ*((qP u-2*u*m)*z^2-(9/16)*u^(-(5/2):ℝ)*φ^2+g/8*u^(-(5/2):ℝ)*φ^4))) ∧
    (dr*χᵤ+γ*r*(dr*z)^2=dr*(χᵤ-2*γ*u*z^2)):=by
  dsimp only;obtain ⟨P,N,_⟩:=qRadialFactors U
  rw[qBlack,one_div_pow,Real.sq_sqrt U.le,P,N];constructor <;> field_simp[U.ne',(Real.sqrt_pos.mpr U).ne'] <;> ring_nf <;> simp[show sqrt u^3=u*sqrt u by rw[pow_succ,Real.sq_sqrt U.le],Real.sq_sqrt U.le] <;> ring
lemma qPositive_exterior {γ u:ℝ}(G:0<γ)(U:u∈Ioo (0:ℝ) 1)(a:ℝ):0<qBlack (1/sqrt u) (qTaylorMass γ a u):=by
  have M:qTaylorMass γ a u≤0:=mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (qMass_negative G U).le
  have A:1<1/u:=(one_lt_div U.1).mpr U.2
  rw[qBlack,one_div_pow,Real.sq_sqrt U.1.le];linarith [div_nonpos_of_nonpos_of_nonneg (show 2*qTaylorMass γ a u≤0 by linarith) (show 0≤1/sqrt u by positivity)]
theorem coupled_einstein_residual (g γ:ℝ){u:ℝ}(U:u∈Ioo (0:ℝ) 1):
    ∃ mE cE:ℝ→ℝ,Continuous mE ∧ Continuous cE ∧ ∀a:ℝ,
    qMassConstraint g γ (qTaylorMass γ a) (qTaylorScalar g γ a) u=a^4*mE a ∧
    qLapseConstraint γ (qTaylorLapse γ a) (qTaylorScalar g γ a) u=a^4*cE a:=by
  let f:=qStatic u;let d:=deriv qStatic u;let w:=qThird g γ u;let v:=deriv (qThird g γ) u;let s:=u^(-(5/2):ℝ)
  let mE:=fun a:ℝ=>γ*(qP u*(2*d*v+a^2*v^2)-2*u*qMass2 γ u*(d+a^2*v)^2-(9/16)*s*(2*f*w+a^2*w^2)+g/8*s*(f+a^2*w)^4)
  let cE:=fun a:ℝ=> -2*γ*u*(2*d*v+a^2*v^2)
  refine ⟨mE,cE,by unfold mE;fun_prop,by unfold cE;fun_prop,?_⟩
  intro a;have P:u∈Ioc (0:ℝ) 1:=⟨U.1,U.2.le⟩
  constructor
  · rw[qMassConstraint,(qTaylor_mass_d γ a U).deriv,(qMass_jet γ U).deriv,(qTaylor_d g γ a P).deriv]
    unfold qMassLoad qTaylorScalar qTaylorMass mE f d w v s;ring
  · rw[qLapseConstraint,(qTaylor_lapse_d γ a P).deriv,(qLapse_jet γ P).deriv,(qTaylor_d g γ a P).deriv];unfold qNormSlope cE d v;ring
/-- Perturbative solution through cubic order for the scalar and quadratic
order for the metric, with genuine boundary data and finite-interval domain. -/
theorem coupled_exterior_certificate {γ:ℝ}(G:0<γ)(g:ℝ){u:ℝ}(U:u∈Ioo (0:ℝ) 1):
    (∀a:ℝ,0<qBlack (1/sqrt u) (qTaylorMass γ a u)) ∧
    (∃mE cE:ℝ→ℝ,Continuous mE ∧ Continuous cE ∧ ∀a:ℝ,
      qMassConstraint g γ (qTaylorMass γ a) (qTaylorScalar g γ a) u=a^4*mE a ∧
      qLapseConstraint γ (qTaylorLapse γ a) (qTaylorScalar g γ a) u=a^4*cE a) ∧
    (∃b₅ b₇ b₉:ℝ,∀a:ℝ,qMetricKG g (qTaylorMass γ a) (qTaylorLapse γ a) (qTaylorScalar g γ a) u=a^5*(b₅+a^2*(b₇+a^2*b₉))):=
  ⟨qPositive_exterior G U,coupled_einstein_residual g γ U,coupled_scalar_residual g γ U⟩
#print axioms einstein_constraint_coordinates
#print axioms coupled_exterior_certificate
end
end AdS4CFT3.Scalar.Thermal
