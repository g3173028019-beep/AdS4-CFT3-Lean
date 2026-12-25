import AdS4CFT3.D4FluxRaritaPolynomialGrades

/-! # Orbital Dirac commutators controlling the weak TT constraints

Let L=X-slash D−Euler be the ordinary spin angular Dirac before
subtracting the spin connection constant. The normal-coordinate,
ambient gamma-trace, and projected gradient test families are
invariant under L on the unit sphere. This module proves the
underlying ambient Weyl–Clifford operator identities; the sphere
identity X-slash²=1 is only imposed after actual evaluation. -/
noncomputable section
namespace AdS4CFT3.D4FluxTTConstraintWeylCommutators
open D4FluxRaritaWeylCliffordAlgebra D4FluxRaritaPolynomialGrades
variable {V:Type*} [AddCommGroup V] [Module ℂ V] (A:Ops V)
def L:V→ₗ[ℂ] V:=(slash A).comp (D A)-Euler A
def K (a:Axis):V→ₗ[ℂ] V:=A.deriv a-(A.X a).comp (Euler A)
theorem L_apply (f:V):L A f=slash A (D A f)-Euler A f:=rfl
theorem K_apply (a:Axis) (f:V):K A a f=A.deriv a f-A.X a (Euler A f):=rfl
theorem slash_X (a:Axis) (f:V):slash A (A.X a f)=A.X a (slash A f):=by
  simp only [slash_apply,map_sum,←A.XΓ,A.XX _ a]
theorem slash_deriv (a:Axis) (f:V):
    A.deriv a (slash A f)=A.Γ a f+slash A (A.deriv a f):=by
  simp only [slash_apply,map_sum,A.dX,A.dΓ,Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_eq_single a]
  · simp
  · intro j _ hj;simp [Ne.symm hj]
  · simp
theorem slash_gamma (a:Axis) (f:V):
    slash A (A.Γ a f)+A.Γ a (slash A f)=(2:ℂ) • A.X a f:=by
  simp only [slash_apply,map_sum,← A.XΓ,←Finset.sum_add_distrib,←map_add,A.ΓΓ]
  rw [Finset.sum_eq_single a]
  · simp
  · intro j _ hj;simp [hj]
  · simp
theorem E_slash (f:V):Euler A (slash A f)=slash A (Euler A f)+slash A f:=by
  simp only [slash_apply,map_sum,E_X,E_gamma,Finset.sum_add_distrib]
theorem E_D (f:V):Euler A (D A f)=D A (Euler A f)-D A f:=by
  simp only [D_apply,map_sum,E_gamma,E_deriv,map_sub,Finset.sum_sub_distrib]
theorem L_E (f:V):L A (Euler A f)=Euler A (L A f):=by
  simp only [L_apply,map_sub,E_slash,E_D]
  abel
theorem L_X (a:Axis) (f:V):
    L A (A.X a f)=A.X a (L A f+f)-A.Γ a (slash A f):=by
  simp only [L_apply,D_X,map_add,map_sub,slash_X,E_X]
  have H:=slash_gamma A a f
  rw [eq_sub_of_add_eq H]
  rw [two_smul];abel
theorem L_gamma (a:Axis) (f:V):
    L A (A.Γ a f)=A.Γ a (L A f-(2:ℂ) • f)+(2:ℂ) • K A a (slash A f)
      +(2:ℂ) • A.X a (slash A f)-(2:ℂ) • A.X a (D A f)
      +(2:ℂ) • A.X a (slash A (Euler A f)):=by
  have H:=slash_gamma A a (D A f)
  have Q:K A a (slash A f)=A.Γ a f+slash A (A.deriv a f)-
      A.X a (slash A (Euler A f)+slash A f):=by rw [K_apply,slash_deriv,E_slash]
  simp only [L_apply,D_gamma,map_sub,map_smul,E_gamma,Q,map_add]
  rw [eq_sub_of_add_eq H]
  -- Preserve the exact Euler term: the sphere rewriting will combine
  -- Df and slash E f into slash L f only after radii are set to one.
  module
theorem L_deriv (a:Axis) (f:V):
    L A (A.deriv a f)=A.deriv a (L A f)+A.deriv a f-A.Γ a (D A f):=by
  simp only [L_apply,D_deriv,E_deriv,map_sub,slash_deriv]
  abel
theorem L_K (a:Axis) (f:V):
    L A (K A a f)=K A a (L A f+f)-
      A.Γ a (D A f-slash A (Euler A f)):=by
  simp only [K_apply,map_sub,map_add,L_deriv,L_X,L_E,←L_E]
  module
end D4FluxTTConstraintWeylCommutators
#print axioms AdS4CFT3.D4FluxTTConstraintWeylCommutators.L_X
#print axioms AdS4CFT3.D4FluxTTConstraintWeylCommutators.L_gamma
#print axioms AdS4CFT3.D4FluxTTConstraintWeylCommutators.L_K
