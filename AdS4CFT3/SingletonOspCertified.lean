import AdS4CFT3.GradedOspRepresentation
import AdS4CFT3.SingletonTensorGram
/-! Full osp representation of the computed geometric bulk algebra on
the explicit boundary free tensor state spaces. Conjugacy statements
involve the actual B of six lens Killing spinors, not an arbitrary
orthogonal change of convention. -/
noncomputable section
namespace AdS4CFT3.SingletonOspCertified
open GradedOspRepresentation SingletonKets SingletonRealization SingletonFermions SingletonParity SingletonTensorStates SingletonGeometric
open SingletonUnitaryOsp OscillatorCommutator GradedKetModel GravitinoClifford AdSSymplectic Orthosymplectic InternalKillingBracket
set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency true in
set_option maxHeartbeats 600000 in
theorem one_full : GradedOspRepresentation.Full SingletonParity.graded := by
  constructor <;> simp only [SingletonParity.graded]
  · rintro ⟨a,m⟩;exact SingletonUnitaryOsp.parity_even a m
  · exact SingletonUnitaryOsp.even_symmetric
  · exact OscillatorEvenBracket.mixed SingletonRealization.model
  · intro a b m n ha hm;have he:=OscillatorEvenBracket.even_even (ι:=Axis) (T:=Operator) model a b m n ha hm;with_reducible exact he

theorem zero_full : GradedOspRepresentation.Full trivial where
  parity_even:=fun _=>Commute.one_left _
  symmetric:=by intro a m _ _;intro x y;change pair (0:Ket Unit) y=pair x 0;simp
  mixed:=by intro a m Q _ _;exact map_zero (rot (0:Op Unit))
  body:=by intro a b m n _ _;exact map_zero (rot (0:Op Unit))

theorem tensor_full (w:List Bool) : GradedOspRepresentation.Full (composite w) := by
  induction w with
  | nil=>exact zero_full
  | cons _ xs ih=>exact product_full one_full ih

def ia (k:ℕ) (a:Internal (Label k 0)) : Internal Axis:=B k*a*(B k).transpose
theorem skew (k:ℕ) (a:Internal (Label k 0)) (h:a.transpose= -a) : (ia k a).transpose= -(ia k a) := by
  simp [ia,Matrix.transpose_mul,h,Matrix.mul_assoc]
theorem mul_ia (k:ℕ) (hk:2<k) (a b:Internal (Label k 0)) : ia k a*ia k b=ia k (a*b) := by
  change (B k*a*(B k).transpose)*(B k*b*(B k).transpose)=_
  calc _=(B k*a)*((B k).transpose*B k)*b*(B k).transpose:=by simp only [Matrix.mul_assoc]
       _=_:=by rw [BtB k hk,Matrix.mul_one];simp only [ia,Matrix.mul_assoc]

theorem mixed_matrix (k:ℕ) (hk:2<k) (a:Internal (Label k 0)) (m:RMat) (Q:Odd (Label k 0)) :
    eo k (m*Q-Q*a)=m*eo k Q-eo k Q*ia k a := by
  change (m*Q-Q*a)*(B k).transpose=m*(Q*(B k).transpose)-(Q*(B k).transpose)*(B k*a*(B k).transpose)
  have he: (Q*(B k).transpose)*(B k*a*(B k).transpose)=(Q*a)*(B k).transpose:=by
    calc _=Q*((B k).transpose*B k)*a*(B k).transpose:=by simp only [Matrix.mul_assoc]
         _=_:=by rw [BtB k hk,Matrix.mul_one]
  rw [Matrix.sub_mul,he,Matrix.mul_assoc m Q]

variable {I:Type*} [DecidableEq I]
def geometric (k:ℕ) (hk:2<k) (A:Model Axis I) : Model (Label k 0) I where
  even:=A.even.comp (ev k)
  odd:=A.odd.comp (eo k)
  parity:=A.parity
  parity_sym:=A.parity_sym
  involution:=A.involution
  parity_odd:=fun Q=>A.parity_odd _
  sym:=fun Q=>A.sym _
  square:=by intro Q;change A.even (ev k (ri Q Q,ad Q Q))=_;rw [preserves k hk,A.square];rfl

theorem geometric_full (k:ℕ) (hk:2<k) (A:Model Axis I) (hA:GradedOspRepresentation.Full A) :
    GradedOspRepresentation.Full (geometric k hk A) where
  parity_even:=fun X=>hA.parity_even _
  symmetric:=fun a m ha hm=>hA.symmetric (ia k a) m (skew _ _ ha) hm
  mixed:=by intro a m Q ha hm;change rot (A.even (ia k a,m)) (A.odd (eo k Q))=A.odd (eo k (m*Q-Q*a));rw [hA.mixed _ _ _ (skew _ _ ha) hm,mixed_matrix k hk]
  body:=by
    intro a b m n ha hm
    change rot (A.even (ia k a,m)) (A.even (ia k b,n))=A.even (ia k (a*b-b*a),m*n-n*m)
    rw [hA.body _ _ _ _ (skew _ _ ha) hm,mul_ia k hk,mul_ia k hk]
    congr 2;simp [ia,Matrix.mul_sub,Matrix.sub_mul]

/-- Any finite word of holomorphic and conjugate singleton states
carries all full homogeneous brackets of the actual geometric osp(6|4),
and both even and odd Hermiticity on the dense positive ket core. -/
theorem all_tensor_brackets (k p q:ℕ) (hk:2<k) : GradedOspRepresentation.Full (geometric k hk (composite (word p q))) ∧
    ∀ Q P,(geometric k hk (composite (word p q))).even (ri Q P,ad Q P)=
      (geometric k hk (composite (word p q))).odd Q*(geometric k hk (composite (word p q))).odd P+
      (geometric k hk (composite (word p q))).odd P*(geometric k hk (composite (word p q))).odd Q :=
  ⟨geometric_full _ hk _ (tensor_full _),odd_pair _⟩

end AdS4CFT3.SingletonOspCertified
#print axioms AdS4CFT3.SingletonOspCertified.all_tensor_brackets
