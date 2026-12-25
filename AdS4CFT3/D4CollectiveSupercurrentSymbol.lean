import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Basic.Complex.Basic
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Tactic

/-! # The first missing quartet: conserved rank-two derivative symbol

At N=2 a three-scalar replacement of the determinant vanishes.
A different two-body ansatz has exactly the right quantum numbers:
one differentiated scalar and one fermion, improved by moving the
derivative to the fermion. We work with the free on-shell principal
symbol in 3D spinor variables. For scalar and fermion momenta
λ⊗λ and μ⊗μ, a fermion polarization is μ. The symmetric three-spinor
currents are encoded by binary cubics, which are gamma-traceless
by construction. Conservation for every pair of waves fixes the
relative coefficients **3 : −1**; it is not an imposed conservation
axiom. This is not a proof of the interacting monopole supercurrent
or the precise identification of its dressed ABJM representative. -/
noncomputable section
namespace AdS4CFT3.D4CollectiveSupercurrentSymbol
open MvPolynomial
abbrev S := Fin 2→ℂ
abbrev P := MvPolynomial (Fin 2) ℂ
abbrev Cubic := homogeneousSubmodule (Fin 2) ℂ 3

def lin (u : S) : P := C (u 0)*X 0+C (u 1)*X 1
def bracket (u v : S) := u 0*v 1-u 1*v 0
def D (u : S) (p : P) : P := C (u 0)*pderiv 1 p-C (u 1)*pderiv 0 p

theorem skew (u v : S) : bracket u v= -bracket v u := by unfold bracket;ring
@[simp] theorem self (u : S) : bracket u u=0 := by unfold bracket;ring

theorem d_add (u : S) (p q : P) : D u (p+q)=D u p+D u q := by
  simp only [D,map_add];ring

theorem d_scalar (u : S) (c : ℂ) (p : P) : D u (C c*p)=C c*D u p := by
  simp only [D,pderiv_C_mul];ring

theorem d_lin (u v : S) : D u (lin v)=C (bracket u v) := by
  simp [D,lin,bracket,pderiv_C_mul,pderiv_X,Pi.single_apply]

theorem d_prod (u : S) (p q : P) : D u (p*q)=D u p*q+p*D u q := by
  simp only [D,pderiv_mul];ring

theorem d_constant (u : S) (c : ℂ) : D u (C c)=0 := by simp [D]

theorem d2_product (w u v : S) :
    D w (D w (lin u^2*lin v))=
      2*C (bracket w u)^2*lin v+4*C (bracket w u)*C (bracket w v)*lin u := by
  simp only [pow_two,d_prod,d_lin,d_add,d_constant,mul_zero,zero_mul,add_zero,zero_add]
  ring

theorem d2_cube (w u : S) :
    D w (D w (lin u^3))=6*C (bracket w u)^2*lin u := by
  rw [pow_succ,d2_product];ring

/-- The first term differentiates the scalar, the second the
fermion. Their spin-cubic projection has only these two independent
structures on non-collinear on-shell momenta. -/
def ansatz (A B : ℂ) (u v : S) := C A*(lin u^2*lin v)+C B*lin v^3

def conservation (u v : S) (p : P) := D u (D u p)+D v (D v p)

theorem ward (A B : ℂ) (u v : S) :
    conservation u v (ansatz A B u v)=C (2*A+6*B)*C (bracket u v)^2*lin v := by
  simp only [conservation,ansatz,d_add,d_scalar,d2_product,d2_cube,self,map_zero,
    zero_pow (by decide : 2≠0),mul_zero,zero_mul,zero_add,add_zero]
  rw [skew v u]; simp only [map_neg,map_add,map_mul,map_ofNat]
  ring

def up : S := ![1,0]
def down : S := ![0,1]

theorem detects (A B : ℂ) :
    eval down (conservation up down (ansatz A B up down))=2*A+6*B := by
  simp [ward,up,down,lin,bracket]

theorem improved_iff (A B : ℂ) :
    (∀ u v,conservation u v (ansatz A B u v)=0) ↔ A= -3*B := by
  constructor
  · intro e
    have z:=congrArg (eval down) (e up down)
    rw [detects,map_zero] at z
    linear_combination z/2
  · rintro rfl u v; rw [ward]; ring_nf; simp

def current (u v : S) := ansatz 3 (-1) u v

theorem conserved (u v : S) : conservation u v (current u v)=0 :=
  ((improved_iff 3 (-1)).mpr (by norm_num)) u v

theorem improvement_unique (A B : ℂ) (con : ∀ u v,conservation u v (ansatz A B u v)=0)
    (u v : S) : ansatz A B u v=C (-B)*current u v := by
  rw [(improved_iff A B).mp con];simp only [ansatz,current,map_mul,map_neg,map_ofNat,map_one];ring

theorem collinear (u : S) : current u u=2*lin u^3 := by
  simp only [current,ansatz,map_ofNat,map_neg,map_one];ring

theorem lin_homogeneous (u : S) : (lin u).IsHomogeneous 1 :=
  (isHomogeneous_C_mul_X (u 0) 0).add (isHomogeneous_C_mul_X (u 1) 1)

theorem cubic (A B : ℂ) (u v : S) : (ansatz A B u v).IsHomogeneous 3 := by
  have a:(lin u^2*lin v).IsHomogeneous 3:=((lin_homogeneous u).pow 2).mul (lin_homogeneous v)
  have b:(lin v^3).IsHomogeneous 3:=(lin_homogeneous v).pow 3
  change C A*(lin u^2*lin v)+C B*lin v^3∈Cubic
  apply Cubic.add_mem
  · rw [← MvPolynomial.smul_eq_C_mul];exact Cubic.smul_mem _ a
  · rw [← MvPolynomial.smul_eq_C_mul];exact Cubic.smul_mem _ b

/-- Binary-cubic coefficients in the 000,001,011,111 ordering.
Using commuting polarization variables automatically implements
full spin-index symmetrization, with binomial factors retained. -/
def fromCoefficients (c : Fin 4→ℂ) : P :=
  C (c 0)*X 0^3+C (c 1)*(X 0^2*X 1)+C (c 2)*(X 0*X 1^2)+C (c 3)*X 1^3

theorem coefficients_faithful : Function.Injective fromCoefficients := by
  intro a b e
  have test (u : S) := congrArg (eval u) e
  have z0:=test ![1,0]; have z1:=test ![0,1]
  have p:=test ![1,1]; have m:=test ![1,-1]
  simp [fromCoefficients] at z0 z1 p m
  funext i;fin_cases i
  · exact z0
  · change a 1=b 1; linear_combination (p-m)/2-z1
  · change a 2=b 2; linear_combination (p+m)/2-z0
  · exact z1

/-- The current is not merely a single highest-weight sample:
four explicit nonzero collinear on-shell configurations span every
spin-3/2 polarization. -/
theorem all_polarizations (a : Fin 4→ℂ) :
    ∃ c : Fin 4→ℂ,fromCoefficients a=
      C (c 0)*current up up+C (c 1)*current down down+
      C (c 2)*current ![1,1] ![1,1]+C (c 3)*current ![1,-1] ![1,-1] := by
  refine ⟨![a 0/2-a 2/6,a 3/2-a 1/6,(a 1+a 2)/12,(a 2-a 1)/12],?_⟩
  simp only [collinear]
  apply MvPolynomial.funext; intro z
  simp [fromCoefficients,lin,up,down] <;> ring

end AdS4CFT3.D4CollectiveSupercurrentSymbol
#print axioms AdS4CFT3.D4CollectiveSupercurrentSymbol.improved_iff
#print axioms AdS4CFT3.D4CollectiveSupercurrentSymbol.all_polarizations
