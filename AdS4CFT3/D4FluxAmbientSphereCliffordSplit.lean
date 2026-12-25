import Mathlib.Data.Complex.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic

/-! # Round unit-sphere Clifford decomposition in embedded coordinates
A tangent orthonormal frame need not be chosen: the projections Pe_i of
the eight constant ambient coordinate axes constitute a Parseval frame
for the seven-dimensional tangent space. With positive ambient γ²=1
the intrinsic Euclidean Clifford is γ(n)γ(Pe_i), its square negative.
These identities derive the -7/2 part of the round spin connection
without assuming a spherical Dirac eigenvalue. All equations extend
complex-linearly from the real unit normal. -/

noncomputable section
namespace AdS4CFT3.D4FluxAmbientSphereCliffordSplit
abbrev Axis:=Fin 8
abbrev X:=Axis→ℂ
variable {S:Type*} [AddCommGroup S] [Module ℂ S]
abbrev Gamma (S:Type*) [AddCommGroup S] [Module ℂ S]:=Axis→S→ₗ[ℂ] S
def full (G:Gamma S):Prop:=∀i j x,G i (G j x)+G j (G i x)=if i=j then (2:ℂ) • x else 0
def normal (G:Gamma S) (n:X):S→ₗ[ℂ] S:=∑i,n i • G i
theorem normal_apply (G:Gamma S) (n:X) (x:S):
    normal G n x=∑i,n i • G i x:=by simp [normal,LinearMap.sum_apply]
def unit (n:X):Prop:=(∑i,n i^2)=1
theorem anti_normal (G:Gamma S) (H:full G) (n:X) (i:Axis) (x:S):
    G i (normal G n x)+normal G n (G i x)=(2*n i) • x:=by
  classical
  simp only [normal_apply,map_sum,map_smul,←Finset.sum_add_distrib,←smul_add]
  have E:(∑j,n j • (G i (G j x)+G j (G i x)))=
      ∑j,n j • (if i=j then (2:ℂ) • x else 0):=by
    apply Finset.sum_congr rfl
    intro j _
    rw [H i j x]
  rw [E,Finset.sum_eq_single i]
  · simp [smul_smul,mul_comm]
  · intro b _ h; simp [Ne.symm h]
  · simp
theorem normal_square (G:Gamma S) (H:full G) (n:X) (hn:unit n) (x:S):
    normal G n (normal G n x)=x:=by
  have A:(∑i,n i • (G i (normal G n x)+normal G n (G i x)))=
      normal G n (normal G n x)+normal G n (normal G n x):=by
    simp only [smul_add,Finset.sum_add_distrib]
    congr 1
    calc
        (∑i,n i • normal G n (G i x))=(∑i,normal G n (n i • G i x)):=by simp [map_smul]
        _=normal G n (∑i,n i • G i x):=by rw [map_sum]
        _=normal G n (normal G n x):=by rw [normal_apply G n x]
  have B:(∑i,n i • ((2*n i) • x))=(2:ℂ) • x:=by
    simp only [smul_smul,show ∀z:ℂ,z*(2*z)=2*z^2 by intro z;ring]
    rw [←Finset.sum_smul,←Finset.mul_sum,hn,mul_one]
  rw [show (∑i,n i • (G i (normal G n x)+normal G n (G i x)))=
      ∑i,n i • ((2*n i) • x) by simp [anti_normal G H]] at A
  rw [B] at A
  have E:(2:ℂ) • (normal G n (normal G n x)-x)=0:=by
    rw [smul_sub,two_smul,←A,sub_self]
  exact sub_eq_zero.mp ((smul_eq_zero.mp E).resolve_left (by norm_num))
theorem ambient_square (G:Gamma S) (H:full G) (i:Axis) (x:S):G i (G i x)=x:=by
  have h:=H i i x;rw [if_pos rfl] at h
  have E:(2:ℂ) • (G i (G i x)-x)=0:=by
    rw [smul_sub,two_smul,h,sub_self]
  exact sub_eq_zero.mp ((smul_eq_zero.mp E).resolve_left (by norm_num))
/-- γ(Pe_i)=γ(e_i)-n_iγ(n). -/
def tangent (G:Gamma S) (n:X) (i:Axis):S→ₗ[ℂ] S:=
  G i-n i • normal G n
theorem tangent_apply (G:Gamma S) (n:X) (i:Axis) (x:S):
    tangent G n i x=G i x-n i • normal G n x:=rfl
theorem tangent_normal_anticommute (G:Gamma S) (H:full G) (n:X)
    (hn:unit n) (i:Axis) (x:S):
    tangent G n i (normal G n x)+normal G n (tangent G n i x)=0:=by
  have A:=anti_normal G H n i x
  simp only [tangent_apply,normal_square G H n hn,map_sub,map_smul]
  calc
    _=(G i (normal G n x)+normal G n (G i x))-(2*n i) • x:=by module
    _=0:=by rw [A,sub_self]
theorem tangent_square (G:Gamma S) (H:full G) (n:X)
    (hn:unit n) (i:Axis) (x:S):
    tangent G n i (tangent G n i x)=(1-n i^2) • x:=by
  simp only [tangent_apply,map_sub,map_smul,ambient_square G H,normal_square G H n hn]
  have A:=anti_normal G H n i x
  calc
    _=x-(n i) • (G i (normal G n x)+normal G n (G i x))+
        ((n i)^2) • x:=by module
    _=_:=by rw [A];module
def intrinsic (G:Gamma S) (n:X) (i:Axis):S→ₗ[ℂ] S:=
  (normal G n).comp (tangent G n i)
theorem intrinsic_apply (G:Gamma S) (n:X) (i:Axis) (x:S):
    intrinsic G n i x=normal G n (tangent G n i x):=rfl
theorem intrinsic_square (G:Gamma S) (H:full G) (n:X) (hn:unit n) (i:Axis) (x:S):
    intrinsic G n i (intrinsic G n i x)= -(1-n i^2) • x:=by
  simp only [intrinsic_apply]
  have A:=tangent_normal_anticommute G H n hn i (tangent G n i x)
  rw [eq_neg_iff_add_eq_zero.mpr A,map_neg,normal_square G H n hn,tangent_square G H n hn]
  module
theorem intrinsic_clifford_trace (G:Gamma S) (H:full G) (n:X) (hn:unit n) (x:S):
    (∑i,intrinsic G n i (intrinsic G n i x))=(-7:ℂ) • x:=by
  simp only [intrinsic_square G H n hn,←Finset.sum_smul,neg_sub,
    Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  rw [hn]
  norm_num
theorem tangent_weighted (G:Gamma S) (n:X) (hn:unit n) (x:S):
    (∑i,n i • tangent G n i x)=0:=by
  have hn':(∑i,n i^2)=1:=hn
  simp only [tangent_apply,smul_sub,Finset.sum_sub_distrib,←normal_apply,smul_smul,
    ←Finset.sum_smul,←pow_two,hn',one_smul,sub_self]
end AdS4CFT3.D4FluxAmbientSphereCliffordSplit
#print axioms AdS4CFT3.D4FluxAmbientSphereCliffordSplit.intrinsic_clifford_trace
