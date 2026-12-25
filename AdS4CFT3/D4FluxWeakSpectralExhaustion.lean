import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.InnerProductSpace.Orthogonal
import Mathlib.Basic.Complex.Basic

/-! # Dense finite ordinary eigenspaces exhaust every weak eigenvector

This functional-analytic step is independent of the PDE realization.
A family of finite-dimensional eigenspaces has dense total span,
and its distinct real eigenvalues obey the weak Green-symmetry
pairing. Any vector tested weakly against every eigenspace is either
zero or belongs to the unique eigenspace at its eigenvalue.
Projection onto that finite-dimensional subspace and orthogonality
to the dense total span prove the assertion. No selfadjointness
extension or exchange of an unbounded series with differentiation
is smuggled into the argument. -/
noncomputable section
namespace AdS4CFT3.D4FluxWeakSpectralExhaustion
open scoped InnerProductSpace
variable {H:Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable {I:Type*} (B:I→Submodule ℂ H) (e:I→ℝ)
def weak (lam:ℝ) (u:H):Prop:=
  ∀i,∀v∈B i,((lam:ℂ)-(e i:ℂ))*inner ℂ v u=0
theorem orthogonal_of_wrong (lam:ℝ) (u:H) (h:weak B e lam u) (i:I)
    (he:lam≠e i) (v:H) (hv:v∈B i):inner ℂ v u=0:=by
  exact (mul_eq_zero.mp (h i v hv)).resolve_left (sub_ne_zero.mpr (by exact_mod_cast he))
theorem dense_annihilator (hd:(⨆i,B i).topologicalClosure=⊤)
    (u:H) (h:∀i,∀v∈B i,inner ℂ v u=0):u=0:=by
  let T:Submodule ℂ H:=(ℂ∙u)ᗮ
  have Bsub:(⨆i,B i)≤T:=by
    apply iSup_le
    intro i v hv
    exact (Submodule.mem_orthogonal_singleton_iff_inner_left).mpr (h i v hv)
  have E:(⨆i,B i).topologicalClosure≤T:=
    Submodule.topologicalClosure_minimal _ Bsub (Submodule.isClosed_orthogonal _)
  rw [hd] at E
  have hu:u∈T:=E (Submodule.mem_top)
  exact inner_self_eq_zero.mp ((Submodule.mem_orthogonal_singleton_iff_inner_left).mp hu)
theorem no_eigenvalue (hd:(⨆i,B i).topologicalClosure=⊤)
    (lam:ℝ) (u:H) (h:weak B e lam u) (H:∀i,lam≠e i):u=0:=
  dense_annihilator B hd u fun i v hv=>orthogonal_of_wrong B e lam u h i (H i) v hv
theorem exact_eigenspace [∀i,FiniteDimensional ℂ (B i)]
    (hd:(⨆i,B i).topologicalClosure=⊤) (he:Function.Injective e)
    (symm:∀i,∀v∈B i,weak B e (e i) v)
    (i:I) (u:H) (h:weak B e (e i) u):u∈B i:=by
  let q: B i:=(B i).orthogonalProjectionOnto u
  have Q:(q:H)∈B i:=q.2
  have E:(u-(q:H))∈(B i)ᗮ:=Submodule.sub_starProjection_mem_orthogonal (K:=B i) u
  have Z:u-(q:H)=0:=by
    apply dense_annihilator B hd
    intro j v hv
    by_cases hj:j=i
    · subst j;exact Submodule.inner_right_of_mem_orthogonal hv E
    · have neq:e i≠e j:=fun h=>hj (he h).symm
      have z1:=orthogonal_of_wrong B e (e i) u h j neq v hv
      have z2:=orthogonal_of_wrong B e (e i) (q:H) (symm i _ Q) j neq v hv
      rw [inner_sub_right,z1,z2,sub_zero]
  rw [sub_eq_zero] at Z
  rw [Z];exact Q
theorem exhausted [∀i,FiniteDimensional ℂ (B i)]
    (hd:(⨆i,B i).topologicalClosure=⊤) (he:Function.Injective e)
    (symm:∀i,∀v∈B i,weak B e (e i) v)
    (lam:ℝ) (u:H) (h:weak B e lam u) (hne:u≠0):
    ∃i,lam=e i ∧u∈B i:=by
  by_cases E:∃i,lam=e i
  · obtain ⟨i,hi⟩:=E
    exact ⟨i,hi,exact_eigenspace B e hd he symm i u (hi ▸ h)⟩
  · exact False.elim (hne (no_eigenvalue B e hd lam u h (fun i hi=>E ⟨i,hi⟩)))
end D4FluxWeakSpectralExhaustion
#print axioms AdS4CFT3.D4FluxWeakSpectralExhaustion.exhausted
