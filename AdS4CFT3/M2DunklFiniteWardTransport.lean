import AdS4CFT3.M2DunklFinitePolarizedRotations
import AdS4CFT3.M2DunklFiniteTrueWeylCoefficient
import Mathlib.Algebra.Polynomial.Derivative
/-! # Algebraic transport of sphere-sector Ward identities
A polynomial operator family H(t) obeying H'=[G,H] is determined on
all symmetric states by its constant term whenever G preserves those
states. Every coefficient proof is finite. We do not exponentiate an
unbounded operator, complete a Hilbert space, or assume a vacuum Ward
functional. This implements the infinitesimal flavor shear exactly. -/
noncomputable section
open scoped Classical
namespace AdS4CFT3.M2DunklFinite
open Finset
variable {N:ℕ}{A:Type*}[Ring A][Algebra ℂ A]
def transported (g:A)(F:Polynomial A):Prop:=Polynomial.derivative F=bracket (Polynomial.C g) F

theorem transport_zero (g:A):transported g 0:=by simp [transported,bracket]
theorem transport_one (g:A):transported g 1:=by simp [transported,bracket]
theorem transport_add {g:A}{f h:Polynomial A}(a:transported g f)(b:transported g h):
    transported g (f+h):=by unfold transported at *;rw [map_add,a,b,bracket_add_right]
theorem transport_sub {g:A}{f h:Polynomial A}(a:transported g f)(b:transported g h):
    transported g (f-h):=by
  unfold transported at *;rw [map_sub,a,b];unfold bracket;noncomm_ring
theorem transport_mul {g:A}{f h:Polynomial A}(a:transported g f)(b:transported g h):
    transported g (f*h):=by unfold transported at *;rw [Polynomial.derivative_mul,a,b,bracket_times]
theorem transport_smul {g:A}{f:Polynomial A}(s:ℂ)(a:transported g f):
    transported g (s • f):=by unfold transported at *;rw [Polynomial.derivative_smul,a,bracket_smul_right]

theorem transport_pow {g:A}{f:Polynomial A}(a:transported g f)(n:ℕ):transported g (f^n):=by
  induction n with
  | zero=>rw [pow_zero];exact transport_one g
  | succ n ih=>rw [pow_succ];exact transport_mul ih a

theorem transport_sum {g:A}{ι:Type*}(s:Finset ι)(f:ι→Polynomial A)
    (h:∀i∈s,transported g (f i)):transported g (∑i∈s,f i):=by
  classical
  induction s using Finset.induction_on with
  | empty=>simp [transport_zero]
  | @insert i s ne ih=>
    rw [Finset.sum_insert ne]
    exact transport_add (h i (by simp)) (ih (fun j hj=>h j (by simp [hj])))

theorem constant_commutator (g d:A):
    bracket (Polynomial.C g) (Polynomial.C d)=Polynomial.C (bracket g d):=by simp [bracket]
theorem transported_constant {g d:A}(h:bracket g d=0):transported g (Polynomial.C d):=by
  simp [transported,constant_commutator,h]
theorem uniformizer_commutes (g:A):bracket (Polynomial.C g) Polynomial.X=0:=by
  rw [bracket,Polynomial.X_mul_C,sub_self]

theorem shear_pencil_law {g x d:A}(xrow:bracket g x=d)(drow:bracket g d=0):
    transported g (formalPencil x d):=by
  unfold transported formalPencil
  rw [map_add,Polynomial.derivative_C,Polynomial.derivative_mul,Polynomial.derivative_X,
    Polynomial.derivative_C,bracket_add_right,bracket_times,uniformizer_commutes,
    constant_commutator,constant_commutator,xrow,drow];simp

def shearGenerator (N:ℕ)(c:ℂ):Endo N:=(1/2:ℂ) • totalL N c

theorem shear_generator_rows (c:ℂ)(i:Fin N):
    bracket (shearGenerator N c) (coordinate i)=D c i ∧ bracket (shearGenerator N c) (D c i)=0:=by
  unfold shearGenerator;rw [bracket_smul_left,bracket_smul_left,quadratic_momentum_contact,
    kinetic_momenta_commute,two_scales,smul_smul,smul_zero];norm_num

theorem generator_preserves_sphere (c:ℂ)(P:Wave N)(s:P.IsSymmetric):
    (shearGenerator N c P).IsSymmetric:=by
  rw [shearGenerator,LinearMap.smul_apply,radial_on_all]
  exact (radial_is_physical c P s).smul _

theorem coefficient_transport {g:Endo N}{F:Polynomial (Endo N)}(law:transported g F)(k:ℕ):
    F.coeff (k+1)*(k+1)=bracket g (F.coeff k):=by
  have h:=congrArg (fun p:Polynomial (Endo N)=>p.coeff k) law
  simpa only [Polynomial.coeff_derivative,bracket,Polynomial.coeff_sub,Polynomial.coeff_C_mul,
    Polynomial.coeff_mul_C] using h

theorem all_spherical_coefficients {g:Endo N}{F:Polynomial (Endo N)}(law:transported g F)
    (stable:∀P:Wave N,P.IsSymmetric→(g P).IsSymmetric)
    (base:∀P:Wave N,P.IsSymmetric→F.coeff 0 P=0)(j:ℕ)(P:Wave N)(s:P.IsSymmetric):
    F.coeff j P=0:=by
  induction j generalizing P with
  | zero=>exact base P s
  | succ j ih=>
    have h:=congrArg (fun T:Endo N=>T P) (coefficient_transport law j)
    have scalar:(((j:Endo N)+1):Endo N) P=((j+1:ℕ):ℂ) • P:=by
      rw [←Nat.cast_succ,Module.End.natCast_apply,Nat.cast_smul_eq_nsmul]
    change F.coeff (j+1) ((((j:Endo N)+1):Endo N) P)=
        g ((F.coeff j) P)-(F.coeff j) (g P) at h
    rw [scalar,map_smul,ih P s,ih (g P) (stable P s),map_zero,sub_zero] at h
    exact (smul_eq_zero.mp h).resolve_left (by exact_mod_cast Nat.succ_ne_zero j)

#print axioms all_spherical_coefficients
#print axioms shear_pencil_law
end AdS4CFT3.M2DunklFinite
