import AdS4CFT3.D4FluxRaritaActualPolynomialOps
import AdS4CFT3.D4FluxRaritaPolynomialChirality

/-! # Chirality operator on the concrete polynomial Fock module

The parity label really is the chirality of the sixteen-component
ambient spinor. Coordinate multiplication and differentiation preserve
it, while every actual Clifford generator interchanges the two
eight-dimensional sectors. This instantiates the abstract chiral
Fischer construction without a further parity assumption. -/
noncomputable section
namespace AdS4CFT3.D4FluxRaritaActualChiralParity
open D4FluxRaritaActualPolynomialOps
open D4FluxRaritaPolynomialChirality
open D4FluxRaritaWeylCliffordAlgebra (Axis)
def P:F→ₗ[ℂ] F where
  toFun f c b:=sign c • f c b
  map_add' f h:=by funext c b;exact smul_add _ _ _
  map_smul' r f:=by
    funext c b
    change sign c • (r • f c b)=r • (sign c • f c b)
    rw [smul_comm]
theorem P_apply (f:F) (c:Bool) (b:D4FluxEightCliffordChiralRealization.Ket):
    P f c b=sign c • f c b:=rfl
def grading:Grading actual where
  P:=P
  pX i f:=by
    funext c b
    simp only [P_apply,actual,x_apply,MvPolynomial.smul_eq_C_mul]
    ring
  pd i f:=by
    funext c b
    simp only [P_apply,actual,dp_apply,MvPolynomial.smul_eq_C_mul,MvPolynomial.pderiv_C_mul]
  pΓ i f:=by
    funext c b
    simp only [P_apply,actual,gp_apply,Pi.neg_apply,sign_flip,MvPolynomial.smul_eq_C_mul,map_neg]
    ring
theorem actual_chiral_iff (b:Bool) (f:F):
    chiral grading b f ↔∀c,c≠b→∀s,f c s=0:=by
  constructor
  · intro H c hc s
    have e:=congrFun (congrFun H c) s
    change sign c • f c s=sign b • f c s at e
    have E:(sign c-sign b) • f c s=0:=by rw [sub_smul,e,sub_self]
    have h:sign c-sign b≠0:=by
      cases c <;>cases b
      · exact False.elim (hc rfl)
      · norm_num [sign]
      · norm_num [sign]
      · exact False.elim (hc rfl)
    exact (smul_eq_zero.mp E).resolve_left h
  · intro H
    funext c s
    change sign c • f c s=sign b • f c s
    by_cases hc:c=b
    · simp [hc]
    · rw [H c hc s,smul_zero,smul_zero]
end AdS4CFT3.D4FluxRaritaActualChiralParity
#print axioms AdS4CFT3.D4FluxRaritaActualChiralParity.actual_chiral_iff
