import AdS4CFT3.DiskQESAngularWeakStateBulkEntropy

/-!
# Literal directional derivative of the supplied state Taylor entropy

The weak state Hessian/third force must actually be
derivatives of the supplied entropy model. A symmetric
bounded Hessian and a third height-to-force map whose
paired trilinear form is fully symmetric give exactly
the state force F+Kh+T(h,h)/2. Here the derivative is
the actual one along arbitrary affine height lines in the
true L² space, not an abstract independent forcing law.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology InnerProductSpace
namespace AdS4CFT3.DiskQES.Angular

def SymmetricDiskThirdForce (T : DiskStateThirdForce) : Prop :=
  (∀x y z,inner ℝ (T x y) z=inner ℝ (T y x) z) ∧
  (∀x y z,inner ℝ (T x y) z=inner ℝ (T x z) y)

def boundedStateTaylorForce (F : DiskGradientL2) (K : DiskStateHessian) (T : DiskStateThirdForce) (x : DiskGradientL2) :=
  F+K x+(1/2:ℝ) • T x x

theorem bounded_state_hessian_line_exact (K : DiskStateHessian)
    (S : ∀x y,inner ℝ (K x) y=inner ℝ x (K y)) (x v : DiskGradientL2) (t : ℝ):
    inner ℝ (K (x+t • v)) (x+t • v)=inner ℝ (K x) x+2*t*inner ℝ (K x) v+t^2*inner ℝ (K v) v := by
  simp only [map_add,map_smul,inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right]
  rw [S v x,real_inner_comm (K x) v]
  ring

theorem bounded_state_third_line_exact (T : DiskStateThirdForce) (S : SymmetricDiskThirdForce T) (x v : DiskGradientL2) (t : ℝ):
    inner ℝ (T (x+t • v) (x+t • v)) (x+t • v)=inner ℝ (T x x) x+3*t*inner ℝ (T x x) v+
      3*t^2*inner ℝ (T v v) x+t^3*inner ℝ (T v v) v := by
  simp [map_add,map_smul,inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right,smul_smul]
  have A:inner ℝ (T x v) x=inner ℝ (T x x) v:=S.2 x v x
  have B:inner ℝ (T v x) x=inner ℝ (T x x) v:=(S.1 v x x).trans A
  have C:inner ℝ (T x v) v=inner ℝ (T v v) x:=(S.1 x v v).trans (S.2 v x v)
  have D:inner ℝ (T v x) v=inner ℝ (T v v) x:=S.2 v x v
  rw [A,B,C,D]
  ring

theorem bounded_state_taylor_line_exact (F : DiskGradientL2) (K : DiskStateHessian) (T : DiskStateThirdForce)
    (SK : ∀x y,inner ℝ (K x) y=inner ℝ x (K y)) (ST : SymmetricDiskThirdForce T)
    (x v : DiskGradientL2) (t : ℝ):
    boundedStateTaylorEntropy F K T (x+t • v)=
      boundedStateTaylorEntropy F K T x+t*inner ℝ (boundedStateTaylorForce F K T x) v+
      t^2*(inner ℝ (K v) v/2+inner ℝ (T v v) x/2)+t^3*inner ℝ (T v v) v/6 := by
  unfold boundedStateTaylorEntropy boundedStateTaylorForce
  rw [bounded_state_hessian_line_exact K SK,bounded_state_third_line_exact T ST]
  simp only [inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right]
  ring

theorem bounded_state_taylor_actual_directional_derivative (F : DiskGradientL2) (K : DiskStateHessian) (T : DiskStateThirdForce)
    (SK : ∀x y,inner ℝ (K x) y=inner ℝ x (K y)) (ST : SymmetricDiskThirdForce T)
    (x v : DiskGradientL2):
    HasDerivAt (fun t:ℝ=>boundedStateTaylorEntropy F K T (x+t • v))
      (inner ℝ (boundedStateTaylorForce F K T x) v) 0 := by
  let a:=inner ℝ (boundedStateTaylorForce F K T x) v
  let b:=inner ℝ (K v) v/2+inner ℝ (T v v) x/2
  let c:=inner ℝ (T v v) v/6
  have I:=hasDerivAt_id' (0:ℝ)
  have E:HasDerivAt (fun t:ℝ=>boundedStateTaylorEntropy F K T x+t*a+t^2*b+t^3*c) a 0:=by
    convert (((I.mul_const a).const_add (boundedStateTaylorEntropy F K T x)).fun_add
      ((I.fun_pow 2).mul_const b)).fun_add ((I.fun_pow 3).mul_const c) using 1 <;>ring
  apply E.congr_of_eventuallyEq
  exact Eventually.of_forall fun t=>by
    change boundedStateTaylorEntropy F K T (x+t • v)=_
    rw [bounded_state_taylor_line_exact F K T SK ST]
    unfold a b c
    ring

#print axioms bounded_state_taylor_actual_directional_derivative
end AdS4CFT3.DiskQES.Angular
