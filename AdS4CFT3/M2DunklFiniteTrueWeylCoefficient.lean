import AdS4CFT3.M2DunklFinitePlacementTriangle
import AdS4CFT3.M2DunklFiniteCubicCommutator
import Mathlib.Algebra.Polynomial.Coeff
/-! # True formal polarization coefficient of the protected ordered insertion
The commuting polarization variable is formal; its coefficients live
in a noncommutative endomorphism ring. Thus no rearrangement of a
momentum past a position, or interpolation between selected numerical
sources, can change the measured mixed insertion. -/
noncomputable section
open scoped Classical
namespace AdS4CFT3.M2DunklFinite
open Finset
variable {N:ℕ}{A:Type*}[Ring A]
def formalPencil (x d:A):Polynomial A:=Polynomial.C x+Polynomial.X*Polynomial.C d

theorem polar_rec_zero (x d:A)(f:Polynomial A):
    (formalPencil x d*f).coeff 0=x*f.coeff 0:=by
  rw [formalPencil,add_mul,mul_assoc,Polynomial.coeff_add,Polynomial.coeff_C_mul,
    Polynomial.coeff_X_mul_zero,add_zero]

theorem polar_rec_succ (x d:A)(f:Polynomial A)(k:ℕ):
    (formalPencil x d*f).coeff (k+1)=x*f.coeff (k+1)+d*f.coeff k:=by
  rw [formalPencil,add_mul,mul_assoc,Polynomial.coeff_add,Polynomial.coeff_C_mul,
    Polynomial.coeff_X_mul,Polynomial.coeff_C_mul]

theorem zeroth_pencil (x d:A)(n:ℕ):((formalPencil x d)^n).coeff 0=x^n:=by
  induction n with
  | zero=>simp
  | succ n ih=>rw [pow_succ',polar_rec_zero,ih,pow_succ']

def onePlaced (x d:A)(m:ℕ):A:=∑k∈range (m+1),x^(m-k)*d*x^k
def allDouble (x d:A)(m:ℕ):A:=
  triangleSum m (fun q k=>x^(m-q)*d*x^(q-k)*d*x^k)

theorem onePlaced_succ (x d:A)(m:ℕ):
    onePlaced x d (m+1)=x*onePlaced x d m+d*x^(m+1):=by
  rw [onePlaced,Finset.sum_range_succ,onePlaced,Finset.mul_sum,Nat.sub_self,pow_zero,one_mul]
  congr 1;apply Finset.sum_congr rfl;intro i h
  have ke:=mem_range.mp h
  rw [show m+1-i=(m-i)+1 by omega,pow_succ'];noncomm_ring

theorem first_pencil (x d:A)(m:ℕ):((formalPencil x d)^(m+1)).coeff 1=onePlaced x d m:=by
  induction m with
  | zero=>simp [formalPencil,onePlaced]
  | succ m ih=>rw [pow_succ' (formalPencil x d) (m+1),polar_rec_succ x d _ 0,ih,zeroth_pencil,onePlaced_succ]

theorem allDouble_succ (x d:A)(m:ℕ):
    allDouble x d (m+1)=x*allDouble x d m+d*onePlaced x d (m+1):=by
  unfold allDouble triangleSum
  rw [Finset.sum_range_succ (fun q=>∑k∈range (q+1),x^(m+1-q)*d*x^(q-k)*d*x^k) (m+1)]
  rw [Finset.mul_sum,onePlaced,Finset.mul_sum,Nat.sub_self,pow_zero,one_mul]
  congr 1
  · apply Finset.sum_congr rfl;intro q qh;rw [Finset.mul_sum]
    apply Finset.sum_congr rfl;intro k _
    rw [show m+1-q=(m-q)+1 by have h:=mem_range.mp qh;omega,pow_succ'];noncomm_ring
  · apply Finset.sum_congr rfl;intro k _;noncomm_ring

theorem quadratic_pencil_coefficient (x d:A)(m:ℕ):
    ((formalPencil x d)^(m+2)).coeff 2=allDouble x d m:=by
  induction m with
  | zero=>
    rw [show 0+2=1+1 by decide,pow_succ',polar_rec_succ x d _ 1,pow_one]
    simp [formalPencil,allDouble,triangleSum]
  | succ m ih=>
    rw [show m+1+2=(m+2)+1 by omega,pow_succ' (formalPencil x d) (m+2),
      polar_rec_succ x d _ 1,ih,first_pencil x d (m+1),allDouble_succ]

def formalMeasuredMoment (N:ℕ)(c:ℂ)(r:ℕ):Polynomial (Endo N):=
  ∑i:Fin N,(formalPencil (coordinate i) (D c i))^r

theorem two_momentum_acts (c:ℂ)(m:ℕ)(P:Wave N):
    (formalMeasuredMoment N c (m+2)).coeff 2 P=sumPlacements c m P:=by
  rw [formalMeasuredMoment,Polynomial.finsetSum_coeff,LinearMap.sum_apply]
  simp only [quadratic_pencil_coefficient]
  rw [sumPlacements,true_gap_census m (fun a b k=>placed c a b k P)];unfold triangleSum allDouble
  simp only [triangleSum,LinearMap.sum_apply,Module.End.mul_apply,position_power,placed,orderedSecond,colorPower]
  calc
    _=∑q∈range (m+1),∑i:Fin N,∑k∈range (q+1),
       (MvPolynomial.X i)^(m-q)*D c i ((MvPolynomial.X i)^(q-k)*D c i ((MvPolynomial.X i)^k*P)):=Finset.sum_comm
    _=_:=by apply Finset.sum_congr rfl;intro q _;exact Finset.sum_comm

theorem physical_mixed_coefficient (c:ℂ)(m:ℕ)(P:Wave N):
    trueTwoMomentum c m P=(Fintype.card (Places m):ℂ)⁻¹ • (formalMeasuredMoment N c (m+2)).coeff 2 P:=by
  rw [trueTwoMomentum,scalar_as_constant,two_momentum_acts]

#print axioms quadratic_pencil_coefficient
#print axioms physical_mixed_coefficient
end AdS4CFT3.M2DunklFinite
