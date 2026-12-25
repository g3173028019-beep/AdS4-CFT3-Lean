import AdS4CFT3.M2DunklFiniteHeisenberg
/-! # All-rank quadratic Ward operators on the actual polynomial model
Off-diagonal reflection contacts cancel the diagonal contacts in
[L,x_i]. Only *after* this cancellation does the expected sl₂
action hold, without residual Weyl operators and before averaging. -/
noncomputable section
open scoped Classical
namespace AdS4CFT3.M2DunklFinite
open Finset MvPolynomial
variable {N:ℕ}
def anti {A:Type*}[Ring A](u v:A):A:=u*v+v*u

theorem square_bracket {A:Type*}[Ring A](u v:A):bracket (u^2) v=anti u (bracket u v):=by
  unfold anti bracket;noncomm_ring

theorem anti_one_sub {A:Type*}[Ring A](u v:A):anti u (1-v)=2*u-anti u v:=by
  unfold anti;noncomm_ring

theorem anti_smul {A:Type*}[Ring A][Algebra ℂ A](z:ℂ)(u v:A):anti u (z • v)=z • anti u v:=by
  simp only [anti,mul_smul_comm,smul_mul_assoc,smul_add]

theorem anti_sum {A ι:Type*}[Ring A](u:A)(s:Finset ι)(f:ι→A):
    anti u (∑i∈s,f i)=∑i∈s,anti u (f i):=by
  simp only [anti,Finset.mul_sum,Finset.sum_mul,Finset.sum_add_distrib]

theorem paired_anticontact (c:ℂ)(i j:Fin N):
    anti (D c j) (reflectOp i j)=anti (D c i) (reflectOp i j):=by
  simp only [anti,reflection_covariant,Equiv.swap_apply_left,Equiv.swap_apply_right,add_comm]

theorem diagonal_square_contact (c:ℂ)(i:Fin N):
    bracket ((D c i)^2) (coordinate i)=
      2*D c i-c • ∑j∈univ.erase i,anti (D c i) (reflectOp i j):=by
  rw [square_bracket,full_operator_contact,if_pos rfl,anti_one_sub,anti_smul,anti_sum]

theorem crossed_square_contact (c:ℂ){i j:Fin N}(ji:j≠i):
    bracket ((D c j)^2) (coordinate i)=c • anti (D c i) (reflectOp i j):=by
  rw [square_bracket,full_operator_contact,if_neg ji,anti_smul,reflection_symmetric j i,
    paired_anticontact]

/-- The L−x identity in the full type-A polynomial representation. -/
theorem quadratic_momentum_contact (c:ℂ)(i:Fin N):bracket (totalL N c) (coordinate i)=2*D c i:=by
  rw [totalL,bracket_sum_left,←Finset.sum_erase_add _ _ (mem_univ i),diagonal_square_contact]
  have p:(∑j∈univ.erase i,bracket ((D c j)^2) (coordinate i))=
      c • ∑j∈univ.erase i,anti (D c i) (reflectOp i j):=by
    rw [Finset.smul_sum];exact Finset.sum_congr rfl fun j hj=>crossed_square_contact c (mem_erase.mp hj).1
  rw [p];abel

theorem kinetic_momenta_commute (c:ℂ)(i:Fin N):bracket (totalL N c) (D c i)=0:=by
  simp [totalL,bracket_sum_left,square_bracket,all_dunkl_commute,anti]

theorem quadratic_positions_commute (i:Fin N):bracket (totalQ N) (coordinate i)=0:=by
  apply LinearMap.ext;intro P;change powerSum N 2*(X i*P)-X i*(powerSum N 2*P)=0;ring

theorem polar_duality (c:ℂ)(i:Fin N):
    bracket (totalL N c) (coordinate i)=2*D c i ∧
    bracket (totalQ N) (D c i)= -(2*coordinate i) ∧
    bracket (totalL N c) (D c i)=0 ∧ bracket (totalQ N) (coordinate i)=0:=by
  exact ⟨quadratic_momentum_contact c i,by rw [bracket_reverse,quadratic_position_contact],
    kinetic_momenta_commute c i,quadratic_positions_commute i⟩

theorem bracket_zero_right {A:Type*}[Ring A](u:A):bracket u 0=0:=by simp [bracket]
theorem bracket_two_right {A:Type*}[Ring A](u v:A):bracket u (2*v)=2*bracket u v:=by
  unfold bracket;noncomm_ring
theorem bracket_neg_right {A:Type*}[Ring A](u v:A):bracket u (-v)= -bracket u v:=by
  unfold bracket;noncomm_ring

/-- Four times the Cartan generator. The true spherical Cartan has
a c-dependent constant although its adjoint action is universal. -/
def fourCartan (N:ℕ)(c:ℂ):Endo N:=bracket (totalL N c) (totalQ N)
theorem cartan_positive (c:ℂ)(i:Fin N):bracket (fourCartan N c) (coordinate i)=4*coordinate i:=by
  rw [fourCartan,double_bracket_identity,quadratic_positions_commute,quadratic_momentum_contact,
    bracket_zero_right,bracket_two_right,bracket_reverse (totalQ N),quadratic_position_contact];noncomm_ring

theorem cartan_negative (c:ℂ)(i:Fin N):bracket (fourCartan N c) (D c i)= -(4*D c i):=by
  rw [fourCartan,double_bracket_identity,kinetic_momenta_commute,
    bracket_reverse (totalQ N),quadratic_position_contact,bracket_neg_right,
    bracket_two_right,quadratic_momentum_contact,bracket_zero_right];noncomm_ring

#print axioms polar_duality
#print axioms cartan_positive
#print axioms cartan_negative
end AdS4CFT3.M2DunklFinite
