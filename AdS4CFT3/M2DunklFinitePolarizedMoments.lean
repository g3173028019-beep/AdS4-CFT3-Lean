import AdS4CFT3.M2DunklFiniteSphericalState
import AdS4CFT3.M2DunklFiniteHeisenberg
/-! # Physical polarized trace moments of arbitrary order
One color contributes (u x_i+v D_i)^m with its actual noncommutative
order. The coefficients are symmetrized mixed words, not x_i^a D_i^b.
Summing over colors produces a genuine spherical operator. The linear
translation and position Ward identities hold on every state and
survive the explicit projector. Convention [D,x]=+1, ℏ=1. -/
noncomputable section
open scoped Classical
namespace AdS4CFT3.M2DunklFinite
open Finset MvPolynomial
variable {N:ℕ}
def pencil (c u v:ℂ)(i:Fin N):Endo N:=u • coordinate i+v • D c i
def protectedMoment (N:ℕ)(c u v:ℂ)(m:ℕ):Endo N:=∑i:Fin N,(pencil c u v i)^m

theorem coordinate_relabels (g:Weyl N)(i:Fin N)(P:Wave N):
    relabel g (coordinate i P)=coordinate (g i) (relabel g P):=by
  change relabel g (X i*P)=X (g i)*relabel g P
  simp [map_mul,relabel]

theorem pencil_relabels (g:Weyl N)(c u v:ℂ)(i:Fin N)(P:Wave N):
    relabel g (pencil c u v i P)=pencil c u v (g i) (relabel g P):=by
  simp only [pencil,LinearMap.add_apply,LinearMap.smul_apply,map_add,map_smul,
    coordinate_relabels,dunkl_covariant]

theorem power_relabels (g:Weyl N)(c u v:ℂ)(i:Fin N)(m:ℕ)(P:Wave N):
    relabel g (((pencil c u v i)^m) P)=((pencil c u v (g i))^m) (relabel g P):=by
  induction m generalizing P with
  | zero=>simp
  | succ n ih=>
    rw [pow_succ',pow_succ',Module.End.mul_apply,Module.End.mul_apply,pencil_relabels,ih]

theorem protected_all_moments (c u v:ℂ)(m:ℕ):WeylScalar (protectedMoment N c u v m):=by
  intro g P;simp only [protectedMoment,LinearMap.sum_apply,map_sum,power_relabels]
  exact Equiv.sum_comp g (fun i=>((pencil c u v i)^m) (relabel g P))

theorem actual_spherical_moment (c u v:ℂ)(m:ℕ)(P:Wave N)(inv:P.IsSymmetric):
    compressed (protectedMoment N c u v m) P=protectedMoment N c u v m P:=
  spherical_insertion (protected_all_moments c u v m) P inv

theorem spherical_constant (c u v:ℂ):protectedMoment N c u v 0=(N:Endo N):=by
  simp [protectedMoment,nsmul_eq_mul]

theorem bracket_add_right {A:Type*}[Ring A](x y z:A):bracket x (y+z)=bracket x y+bracket x z:=by
  unfold bracket;noncomm_ring
theorem bracket_times {A:Type*}[Ring A](x y z:A):
    bracket x (y*z)=bracket x y*z+y*bracket x z:=by unfold bracket;noncomm_ring

theorem scalar_contact_power {A:Type*}[Ring A][Algebra ℂ A](G q:A)(z:ℂ)
    (contact:bracket G q=z • (1:A))(m:ℕ):
    bracket G (q^(m+1))=(m+1) • (z • q^m):=by
  induction m with
  | zero=>simpa using contact
  | succ m ih=>
    rw [pow_succ q (m+1),bracket_times,ih,contact]
    simp only [←Nat.cast_smul_eq_nsmul ℂ,smul_mul_assoc,mul_smul_comm,mul_one,←pow_succ,smul_smul,Nat.cast_add,Nat.cast_one];module

theorem momentum_pencil (c u v:ℂ)(i:Fin N):bracket (totalD N c) (pencil c u v i)=u • 1:=by
  simp only [pencil,bracket_add_right,bracket_smul_right,linear_momentum_contact,total_momenta_commute,
    smul_zero,add_zero]

theorem position_pencil (c u v:ℂ)(i:Fin N):bracket (totalX N) (pencil c u v i)=(-v) • 1:=by
  simp only [pencil,bracket_add_right,bracket_smul_right,total_positions_commute,smul_zero,zero_add]
  rw [bracket_reverse,linear_position_contact,smul_neg];exact (neg_smul v (1:Endo N)).symm

theorem central_moment_ward {G:Endo N}(c u v z:ℂ)(m:ℕ)
    (localRow:∀i:Fin N,bracket G (pencil c u v i)=z • 1):
    bracket G (protectedMoment N c u v (m+1))=(m+1) • (z • protectedMoment N c u v m):=by
  simp only [protectedMoment,bracket_sum,scalar_contact_power G _ z (localRow _) m,←Finset.smul_sum]

theorem linear_protected_wards (c u v:ℂ)(m:ℕ):
    bracket (totalD N c) (protectedMoment N c u v (m+1))=
      (m+1) • (u • protectedMoment N c u v m) ∧
    bracket (totalX N) (protectedMoment N c u v (m+1))=
      (m+1) • ((-v) • protectedMoment N c u v m):=
  ⟨central_moment_ward c u v u m (momentum_pencil c u v),
   central_moment_ward c u v (-v) m (position_pencil c u v)⟩

#print axioms actual_spherical_moment
#print axioms linear_protected_wards
end AdS4CFT3.M2DunklFinite
