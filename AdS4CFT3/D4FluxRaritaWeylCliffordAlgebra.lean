import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Basic.Complex.Basic
import Mathlib.Tactic

/-! # Polynomial Weyl–Clifford identities underlying all RS levels

The generators are the eight coordinate multiplications X_i, their
derivatives ∂_i and the constant Clifford gamma matrices. The only
input relations are the standard coordinate derivative rule, constant
gamma commutation and the Euclidean anticommutator; in particular
no spectral or Fischer decomposition assumption is made here.
The derived Dirac identities will construct monogenic preimages of
the tangency map at every homogeneous degree. -/

noncomputable section
namespace AdS4CFT3.D4FluxRaritaWeylCliffordAlgebra
abbrev Axis:=Fin 8
variable {V:Type*} [AddCommGroup V] [Module ℂ V]
structure Ops (V:Type*) [AddCommGroup V] [Module ℂ V] where
  X:Axis→V→ₗ[ℂ] V
  deriv:Axis→V→ₗ[ℂ] V
  Γ:Axis→V→ₗ[ℂ] V
  dX:∀i j f,deriv i (X j f)=(if i=j then f else 0)+X j (deriv i f)
  dd:∀i j f,deriv i (deriv j f)=deriv j (deriv i f)
  XX:∀i j f,X i (X j f)=X j (X i f)
  dΓ:∀i j f,deriv i (Γ j f)=Γ j (deriv i f)
  XΓ:∀i j f,X i (Γ j f)=Γ j (X i f)
  ΓΓ:∀i j f,Γ i (Γ j f)+Γ j (Γ i f)=if i=j then (2:ℂ) • f else 0

def D (A:Ops V):V→ₗ[ℂ] V:=∑i,(A.Γ i).comp (A.deriv i)
def slash (A:Ops V):V→ₗ[ℂ] V:=∑i,(A.X i).comp (A.Γ i)
def Euler (A:Ops V):V→ₗ[ℂ] V:=∑i,(A.X i).comp (A.deriv i)
def radius2 (A:Ops V):V→ₗ[ℂ] V:=∑i,(A.X i).comp (A.X i)
def tangency (A:Ops V) (w:Axis→V):V:=∑i,A.X i (w i)
theorem D_apply (A:Ops V) (f:V):D A f=∑i,A.Γ i (A.deriv i f):=by simp [D,LinearMap.sum_apply]
theorem slash_apply (A:Ops V) (f:V):slash A f=∑i,A.X i (A.Γ i f):=by simp [slash,LinearMap.sum_apply]
theorem Euler_apply (A:Ops V) (f:V):Euler A f=∑i,A.X i (A.deriv i f):=by simp [Euler,LinearMap.sum_apply]
theorem radius2_apply (A:Ops V) (f:V):radius2 A f=∑i,A.X i (A.X i f):=by simp [radius2,LinearMap.sum_apply]
theorem gamma_square (A:Ops V) (i:Axis) (f:V):A.Γ i (A.Γ i f)=f:=by
  have E:=A.ΓΓ i i f
  rw [if_pos rfl] at E
  have z:(2:ℂ) • (A.Γ i (A.Γ i f)-f)=0:=by rw [smul_sub,two_smul,E,sub_self]
  exact sub_eq_zero.mp ((smul_eq_zero.mp z).resolve_left (by norm_num))
theorem D_X (A:Ops V) (i:Axis) (f:V):
    D A (A.X i f)=A.Γ i f+A.X i (D A f):=by
  simp only [D_apply,A.dX,map_add,Finset.sum_add_distrib,←A.XΓ]
  rw [←map_sum]
  congr 1
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj;simp [hj]
  · simp
theorem D_deriv (A:Ops V) (i:Axis) (f:V):D A (A.deriv i f)=A.deriv i (D A f):=by
  simp only [D_apply,map_sum,A.dΓ]
  apply Finset.sum_congr rfl;intro j _
  rw [A.dd]
theorem D_gamma (A:Ops V) (i:Axis) (f:V):
    D A (A.Γ i f)=(2:ℂ) • A.deriv i f-A.Γ i (D A f):=by
  simp only [D_apply,A.dΓ]
  have E (j:Axis):A.Γ j (A.Γ i (A.deriv j f))=
      (if j=i then (2:ℂ) • A.deriv j f else 0)-A.Γ i (A.Γ j (A.deriv j f)):=by
    rw [←A.ΓΓ j i (A.deriv j f)];abel
  simp_rw [E,Finset.sum_sub_distrib,←map_sum]
  rw [Finset.sum_eq_single i]
  · simp
  · intro b _ h;simp [h]
  · simp
theorem slash_D (A:Ops V) (f:V):
    D A (slash A f)=(8:ℂ) • f+(2:ℂ) • Euler A f-slash A (D A f):=by
  simp only [slash_apply,map_sum,D_X,gamma_square,D_gamma,map_sub,map_smul,
    Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.smul_sum,←Euler_apply]
  rw [show (∑i:Axis,f)=(8:ℂ) • f by
    rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,←Nat.cast_smul_eq_nsmul ℂ];norm_num]
  abel
theorem D_radius (A:Ops V) (f:V):
    D A (radius2 A f)=(2:ℂ) • slash A f+radius2 A (D A f):=by
  simp only [radius2_apply,map_sum,D_X,map_add,Finset.sum_add_distrib,←A.XΓ,←slash_apply]
  rw [two_smul];abel
theorem slash_square (A:Ops V) (f:V):slash A (slash A f)=radius2 A f:=by
  have E:slash A (slash A f)=∑i:Axis,∑j:Axis,A.X i (A.X j (A.Γ i (A.Γ j f))):=by
    simp only [slash_apply,map_sum,←A.XΓ]
    rw [Finset.sum_comm]
  have F:slash A (slash A f)=∑i:Axis,∑j:Axis,A.X i (A.X j (A.Γ j (A.Γ i f))):=by
    rw [E,Finset.sum_comm]
    apply Finset.sum_congr rfl;intro i _
    apply Finset.sum_congr rfl;intro j _
    rw [A.XX]
  have H:slash A (slash A f)+slash A (slash A f)=(2:ℂ) • radius2 A f:=by
    conv_lhs=>lhs;rw [E]
    conv_lhs=>rhs;rw [F]
    simp only [←Finset.sum_add_distrib,←map_add,A.ΓΓ]
    rw [radius2_apply,Finset.smul_sum]
    apply Finset.sum_congr rfl;intro i _
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ h;simp [Ne.symm h]
    · simp
  have Z:(2:ℂ) • (slash A (slash A f)-radius2 A f)=0:=by rw [smul_sub,two_smul,H,sub_self]
  exact sub_eq_zero.mp ((smul_eq_zero.mp Z).resolve_left (by norm_num))
end AdS4CFT3.D4FluxRaritaWeylCliffordAlgebra
#print axioms AdS4CFT3.D4FluxRaritaWeylCliffordAlgebra.slash_D
#print axioms AdS4CFT3.D4FluxRaritaWeylCliffordAlgebra.slash_square
