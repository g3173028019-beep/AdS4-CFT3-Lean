import AdS4CFT3.M2DunklFinitePolarizedMoments
import AdS4CFT3.M2DunklFiniteCubicCommutator
/-! # Exact rotation of the all-rank protected trace pencil
Both spinor directions are arbitrary. The quadratic current is the
actual sum of local noncommuting squares; it is not defined as a
rotation generator by fiat. The mass term drops out of the adjoint
rotation even though it remains in the Cartan's scalar action. -/
noncomputable section
open scoped Classical
namespace AdS4CFT3.M2DunklFinite
open Finset MvPolynomial
variable {N:ℕ}
def mixedCartan (N:ℕ)(c:ℂ):Endo N:=∑i:Fin N,anti (D c i) (coordinate i)

theorem four_cartan_resolved (c:ℂ):fourCartan N c=2*mixedCartan N c:=by
  simp only [fourCartan,totalL,bracket_sum_left,square_bracket,quadratic_position_contact,
    mixedCartan,Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _=>by unfold anti;noncomm_ring

theorem two_scales {A:Type*}[Ring A][Algebra ℂ A](a:A):2*a=(2:ℂ) • a:=by
  rw [show (2:ℂ)=1+1 by norm_num,add_smul,one_smul,two_mul]

theorem four_scales {A:Type*}[Ring A][Algebra ℂ A](a:A):4*a=(4:ℂ) • a:=by
  rw [show (4:ℂ)=2+2 by norm_num,add_smul,←two_scales];noncomm_ring

theorem mixed_is_true_cartan (c:ℂ):mixedCartan N c=(1/2:ℂ) • fourCartan N c:=by
  rw [four_cartan_resolved,two_scales,smul_smul];norm_num

theorem bracket_smul_left {A:Type*}[Ring A][Algebra ℂ A](z:ℂ)(a b:A):bracket (z • a) b=z • bracket a b:=by
  simp only [bracket,smul_mul_assoc,mul_smul_comm,smul_sub]

theorem bracket_add_left {A:Type*}[Ring A](a b d:A):bracket (a+b) d=bracket a d+bracket b d:=by
  unfold bracket;noncomm_ring

theorem mixed_weights (c:ℂ)(i:Fin N):
    bracket (mixedCartan N c) (coordinate i)=(2:ℂ) • coordinate i ∧
    bracket (mixedCartan N c) (D c i)=(-2:ℂ) • D c i:=by
  rw [mixed_is_true_cartan];constructor
  · rw [bracket_smul_left,cartan_positive,four_scales,smul_smul];norm_num
  · rw [bracket_smul_left,cartan_negative,four_scales,smul_neg,smul_smul];module

theorem squared_pencil {A:Type*}[Ring A][Algebra ℂ A](a b:ℂ)(x d:A):
    (a • x+b • d)^2=a^2 • x^2+(a*b) • anti d x+b^2 • d^2:=by
  simp only [pow_two,add_mul,mul_add,smul_mul_assoc,mul_smul_comm,smul_smul,anti,smul_add];module

theorem measured_quadratic (a b c:ℂ):
    protectedMoment N c a b 2=a^2 • totalQ N+(a*b) • mixedCartan N c+b^2 • totalL N c:=by
  change protectedMoment N c a b 2=a^2 • tracePosition N 2+(a*b) • mixedCartan N c+b^2 • totalL N c
  have row(i:Fin N):(pencil c a b i)^2=a^2 • (coordinate i)^2+
      (a*b) • anti (D c i) (coordinate i)+b^2 • (D c i)^2:=
    squared_pencil a b (coordinate i) (D c i)
  simp only [protectedMoment,row,Finset.sum_add_distrib,←Finset.smul_sum,
    position_trace_is_operator_sum,mixedCartan,totalL]

theorem quadratic_rotates_pencil (a b c u v:ℂ)(i:Fin N):
    bracket (protectedMoment N c a b 2) (pencil c u v i)=
      (2*(b*u-a*v)) • pencil c a b i:=by
  have p:=polar_duality c i
  have h:=mixed_weights c i
  simp only [measured_quadratic,pencil,bracket_add_left,bracket_add_right,
    bracket_smul_left,bracket_smul_right,p.1,p.2.1,p.2.2.1,p.2.2.2,h.1,h.2,two_scales,
    smul_neg,smul_zero,zero_add,add_zero,smul_smul,smul_add];module

/-- All possible single replacements in the ordered product. -/
def variation {A:Type*}[Ring A](x dir:A):ℕ→A
  | 0=>0
  | n+1=>variation x dir n*x+x^n*dir

theorem variation_from_adjoint {A:Type*}[Ring A](T x:A)(n:ℕ):
    bracket T (x^n)=variation x (bracket T x) n:=by
  induction n with
  | zero=>simp [variation,bracket]
  | succ n ih=>rw [pow_succ,bracket_times,ih,variation]

theorem variation_scalar {A:Type*}[Ring A][Algebra ℂ A](x y:A)(z:ℂ)(n:ℕ):
    variation x (z • y) n=z • variation x y n:=by
  induction n with
  | zero=>simp [variation]
  | succ n ih=>simp only [variation,ih,smul_mul_assoc,mul_smul_comm,smul_add]

def polarizedDerivative (N:ℕ)(c u v a b:ℂ)(n:ℕ):Endo N:=
  ∑i:Fin N,variation (pencil c u v i) (pencil c a b i) n

theorem quadratic_all_moment_ward (a b c u v:ℂ)(n:ℕ):
    bracket (protectedMoment N c a b 2) (protectedMoment N c u v n)=
      (2*(b*u-a*v)) • polarizedDerivative N c u v a b n:=by
  change bracket (protectedMoment N c a b 2) (∑i:Fin N,(pencil c u v i)^n)=_
  rw [bracket_sum];simp only [variation_from_adjoint,quadratic_rotates_pencil,
    variation_scalar,←Finset.smul_sum,polarizedDerivative]

#print axioms quadratic_rotates_pencil
#print axioms quadratic_all_moment_ward
end AdS4CFT3.M2DunklFinite
