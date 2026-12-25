import AdS4CFT3.D4FluxRaritaPolynomialGrades

/-! # Clifford square and exact two-term harmonic spinor decomposition

The true Weyl-Clifford derivative algebra has a Euclidean
Dirac square equal to the component Laplacian. Prove this
from commuting derivatives and the checked anticommutator,
not by assuming a Dirac harmonic decomposition.

Consequently every homogeneous ambient spinor harmonic
of positive degree p+1 has an exact direct decomposition
into a monogenic spinor of degree p+1 and the normal slash
times a monogenic spinor of degree p. The inverse takes
the actual Dirac derivative divided by 8+2p. This is the
local angular intertwiner needed for products of scalar
harmonics with actual constant Killing spinors. It is not
a claim about the complete interacting supersymmetry
transformation of the eleven-dimensional fields.
-/
noncomputable section
namespace AdS4CFT3.D4FluxActualDiracLaplacianFischer
open D4FluxRaritaWeylCliffordAlgebra
open D4FluxRaritaPolynomialGrades
variable {V:Type*} [AddCommGroup V] [Module ℂ V]

def lap (A:Ops V) (f:V):V:=∑i:Axis,A.deriv i (A.deriv i f)

theorem dirac_square (A:Ops V) (f:V):D A (D A f)=lap A f:=by
  have E:D A (D A f)=∑i:Axis,∑j:Axis,A.Γ i (A.Γ j (A.deriv i (A.deriv j f))):=by
    simp only [D_apply,map_sum,A.dΓ]
    rw [Finset.sum_comm]
  have F:D A (D A f)=∑i:Axis,∑j:Axis,A.Γ j (A.Γ i (A.deriv i (A.deriv j f))):=by
    rw [E,Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [A.dd j i]
  have H:D A (D A f)+D A (D A f)=(2:ℂ) • lap A f:=by
    conv_lhs=>lhs;rw [E]
    conv_lhs=>rhs;rw [F]
    simp only [←Finset.sum_add_distrib,A.ΓΓ,lap,Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ h;simp [Ne.symm h]
    · simp
  have Z:(2:ℂ) • (D A (D A f)-lap A f)=0:=by
    rw [smul_sub,two_smul,H,sub_self]
  exact sub_eq_zero.mp ((smul_eq_zero.mp Z).resolve_left (by norm_num))

def harmonic (A:Ops V) (p:ℂ) (f:V):Prop:=hom A p f∧lap A f=0

def lower (A:Ops V) (p:ℂ) (f:V):V:=(8+2*p)⁻¹ • D A f
def upper (A:Ops V) (p:ℂ) (f:V):V:=f-slash A (lower A p f)

theorem lower_mono {A:Ops V} {p:ℂ} {f:V} (hf:harmonic A (p+1) f):
    mono A p (lower A p f):=by
  have G:=hom_D hf.1
  rw [show p+1-1=p by ring] at G
  refine ⟨hom_smul G _,?_⟩
  rw [lower,map_smul,dirac_square,hf.2,smul_zero]

theorem upper_mono {A:Ops V} {p:ℂ} {f:V} (hf:harmonic A (p+1) f)
    (hn:8+2*p≠0):mono A (p+1) (upper A p f):=by
  refine ⟨hom_sub hf.1 (hom_slash (lower_mono hf).1),?_⟩
  rw [upper,map_sub,slash_mono A (lower_mono hf),lower,smul_smul,mul_inv_cancel₀ hn,one_smul,sub_self]

theorem reconstructed (A:Ops V) (p:ℂ) (f:V):
    upper A p f+slash A (lower A p f)=f:=sub_add_cancel _ _

theorem split_unique {A:Ops V} {p:ℂ} {f u v:V}
    (hu:mono A (p+1) u) (hv:mono A p v) (he:f=u+slash A v)
    (hn:8+2*p≠0):upper A p f=u∧lower A p f=v:=by
  have E:lower A p f=v:=by
    unfold lower
    rw [he,map_add,hu.2,zero_add,slash_mono A hv,smul_smul,inv_mul_cancel₀ hn,one_smul]
  exact ⟨by rw [upper,E,he,add_sub_cancel_right],E⟩

theorem harmonic_from_pair {A:Ops V} {p:ℂ} {u v:V}
    (hu:mono A (p+1) u) (hv:mono A p v):harmonic A (p+1) (u+slash A v):=by
  refine ⟨hom_add hu.1 (hom_slash hv.1),?_⟩
  rw [←dirac_square,map_add,hu.2,zero_add,slash_mono A hv,map_smul,hv.2,smul_zero]

theorem exact_fischer {A:Ops V} {p:ℂ} {f:V}
    (hf:harmonic A (p+1) f) (hn:8+2*p≠0):
    ∃!uv:V×V,mono A (p+1) uv.1∧mono A p uv.2∧uv.1+slash A uv.2=f:=by
  refine ⟨(upper A p f,lower A p f),⟨upper_mono hf hn,lower_mono hf,reconstructed A p f⟩,?_⟩
  rintro ⟨u,v⟩ ⟨hu,hv,E⟩
  obtain ⟨U,V'⟩:=split_unique hu hv E.symm hn
  exact Prod.ext U.symm V'.symm

end D4FluxActualDiracLaplacianFischer
#print axioms AdS4CFT3.D4FluxActualDiracLaplacianFischer.dirac_square
#print axioms AdS4CFT3.D4FluxActualDiracLaplacianFischer.exact_fischer
