import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Linear
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
/-!
# Explicit second-order radial jet calculus

A true second-order jet keeps the actual value, first and
second derivative profiles, rather than choosing new derivatives
after each operation. The calculus proves these operations
preserve actual differentiability at each open exterior point.
It is used for the regular EF readout with H as the only
nonconstant denominator (the blackening f may vanish).
-/
noncomputable section
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.Polar.ComponentCompat

structure RadialJet2 where
  val:ℝ→ℂ
  vel:ℝ→ℂ
  acc:ℝ→ℂ

structure RadialJet2.Valid (J:RadialJet2) (u:ℝ):Prop where
  first:HasDerivAt J.val (J.vel u) u
  second:HasDerivAt J.vel (J.acc u) u

def RadialJet2.const (c:ℂ):RadialJet2:=⟨fun _=>c,fun _=>0,fun _=>0⟩
def RadialJet2.clock:RadialJet2:=⟨fun x=>(x:ℂ),fun _=>1,fun _=>0⟩

def RadialJet2.add (X Y:RadialJet2):RadialJet2:=
  ⟨fun u=>X.val u+Y.val u,fun u=>X.vel u+Y.vel u,fun u=>X.acc u+Y.acc u⟩
def RadialJet2.neg (X:RadialJet2):RadialJet2:=
  ⟨fun u=> -X.val u,fun u=> -X.vel u,fun u=> -X.acc u⟩
def RadialJet2.sub (X Y:RadialJet2):RadialJet2:=X.add Y.neg
def RadialJet2.mul (X Y:RadialJet2):RadialJet2:=
  ⟨fun u=>X.val u*Y.val u,
    fun u=>X.vel u*Y.val u+X.val u*Y.vel u,
    fun u=>X.acc u*Y.val u+2*X.vel u*Y.vel u+X.val u*Y.acc u⟩
def RadialJet2.inv (X:RadialJet2):RadialJet2:=
  ⟨fun u=>(X.val u)⁻¹,fun u=>-X.vel u/(X.val u)^2,
    fun u=>2*(X.vel u)^2/(X.val u)^3-X.acc u/(X.val u)^2⟩
def RadialJet2.div (X Y:RadialJet2):RadialJet2:=X.mul Y.inv

instance : Add RadialJet2:=⟨RadialJet2.add⟩
instance : Neg RadialJet2:=⟨RadialJet2.neg⟩
instance : Sub RadialJet2:=⟨RadialJet2.sub⟩
instance : Mul RadialJet2:=⟨RadialJet2.mul⟩
instance : Div RadialJet2:=⟨RadialJet2.div⟩

theorem RadialJet2.valid_const (c:ℂ) (u:ℝ):(RadialJet2.const c).Valid u:=
  ⟨hasDerivAt_const u c,hasDerivAt_const u 0⟩
theorem RadialJet2.valid_clock (u:ℝ):RadialJet2.clock.Valid u:=
  ⟨Complex.ofRealCLM.hasDerivAt,hasDerivAt_const u 1⟩

theorem RadialJet2.Valid.add {X Y:RadialJet2} {u:ℝ}
    (A:X.Valid u) (B:Y.Valid u):(X+Y).Valid u:=
  ⟨A.first.fun_add B.first,A.second.fun_add B.second⟩
theorem RadialJet2.Valid.neg {X:RadialJet2} {u:ℝ}
    (A:X.Valid u):(-X).Valid u:=
  ⟨A.first.neg,A.second.neg⟩
theorem RadialJet2.Valid.sub {X Y:RadialJet2} {u:ℝ}
    (A:X.Valid u) (B:Y.Valid u):(X-Y).Valid u:=A.add B.neg
theorem RadialJet2.Valid.mul {X Y:RadialJet2} {u:ℝ}
    (A:X.Valid u) (B:Y.Valid u):(X*Y).Valid u:=by
  refine ⟨A.first.fun_mul B.first,?_⟩
  apply ((A.second.fun_mul B.first).fun_add (A.first.fun_mul B.second)).congr_deriv
  change _=X.acc u*Y.val u+2*X.vel u*Y.vel u+X.val u*Y.acc u
  ring
theorem RadialJet2.Valid.inv {X:RadialJet2} {u:ℝ}
    (A:X.Valid u) (h:X.val u≠0):X.inv.Valid u:=by
  refine ⟨A.first.inv h,?_⟩
  apply (A.second.neg.fun_div (A.first.pow 2) (pow_ne_zero 2 h)).congr_deriv
  change _=2*(X.vel u)^2/(X.val u)^3-X.acc u/(X.val u)^2
  simp only [Pi.pow_apply,Pi.neg_apply,Nat.reduceSub,pow_one,Nat.cast_ofNat]
  field_simp [h]
  ring
theorem RadialJet2.Valid.div {X Y:RadialJet2} {u:ℝ}
    (A:X.Valid u) (B:Y.Valid u) (h:Y.val u≠0):(X/Y).Valid u:=A.mul (B.inv h)

@[simp] lemma RadialJet2.val_add (X Y:RadialJet2) (u:ℝ): (X+Y).val u=X.val u+Y.val u:=rfl

@[simp] lemma RadialJet2.vel_add (X Y:RadialJet2) (u:ℝ): (X+Y).vel u=X.vel u+Y.vel u:=rfl

@[simp] lemma RadialJet2.acc_add (X Y:RadialJet2) (u:ℝ): (X+Y).acc u=X.acc u+Y.acc u:=rfl

@[simp] lemma RadialJet2.val_sub (X Y:RadialJet2) (u:ℝ): (X-Y).val u=X.val u-Y.val u:=by
  change _+(-_) = _-_
  rw [sub_eq_add_neg]

@[simp] lemma RadialJet2.vel_sub (X Y:RadialJet2) (u:ℝ): (X-Y).vel u=X.vel u-Y.vel u:=by
  change _+(-_) = _-_
  rw [sub_eq_add_neg]

@[simp] lemma RadialJet2.acc_sub (X Y:RadialJet2) (u:ℝ): (X-Y).acc u=X.acc u-Y.acc u:=by
  change _+(-_) = _-_
  rw [sub_eq_add_neg]

@[simp] lemma RadialJet2.val_mul (X Y:RadialJet2) (u:ℝ): (X*Y).val u=X.val u*Y.val u:=rfl

@[simp] lemma RadialJet2.vel_mul (X Y:RadialJet2) (u:ℝ): (X*Y).vel u=X.vel u*Y.val u+X.val u*Y.vel u:=rfl

@[simp] lemma RadialJet2.acc_mul (X Y:RadialJet2) (u:ℝ): (X*Y).acc u=X.acc u*Y.val u+2*X.vel u*Y.vel u+X.val u*Y.acc u:=rfl

@[simp] lemma RadialJet2.val_div (X Y:RadialJet2) (u:ℝ): (X/Y).val u=X.val u*(Y.val u)⁻¹:=rfl

@[simp] lemma RadialJet2.vel_div (X Y:RadialJet2) (u:ℝ): (X/Y).vel u=X.vel u*(Y.val u)⁻¹+X.val u*(-Y.vel u/(Y.val u)^2):=rfl

@[simp] lemma RadialJet2.acc_div (X Y:RadialJet2) (u:ℝ): (X/Y).acc u=X.acc u*(Y.val u)⁻¹+2*X.vel u*(-Y.vel u/(Y.val u)^2)+X.val u*(2*(Y.vel u)^2/(Y.val u)^3-Y.acc u/(Y.val u)^2):=rfl

@[simp] lemma RadialJet2.val_neg (X:RadialJet2) (u:ℝ): (-X).val u=-X.val u:=rfl

@[simp] lemma RadialJet2.vel_neg (X:RadialJet2) (u:ℝ): (-X).vel u=-X.vel u:=rfl

@[simp] lemma RadialJet2.acc_neg (X:RadialJet2) (u:ℝ): (-X).acc u=-X.acc u:=rfl

@[simp] lemma RadialJet2.val_const (c:ℂ) (u:ℝ): (RadialJet2.const c).val u=c:=rfl

@[simp] lemma RadialJet2.vel_const (c:ℂ) (u:ℝ): (RadialJet2.const c).vel u=0:=rfl

@[simp] lemma RadialJet2.acc_const (c:ℂ) (u:ℝ): (RadialJet2.const c).acc u=0:=rfl

@[simp] lemma RadialJet2.val_clock (u:ℝ): RadialJet2.clock.val u=(u:ℂ):=rfl

@[simp] lemma RadialJet2.vel_clock (u:ℝ): RadialJet2.clock.vel u=1:=rfl

@[simp] lemma RadialJet2.acc_clock (u:ℝ): RadialJet2.clock.acc u=0:=rfl

end AdS4CFT3.Planar.Hydro.FiniteKStability.Polar.ComponentCompat
