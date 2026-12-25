import AdS4CFT3.M2DunklFiniteOperatorRows
/-! # The finite-rank spherical projector in the polynomial representation
Orbifold averaging is indispensable: an individual D_i is not a protected
spherical insertion. This file constructs the idempotent as the literal
S_N average on all polynomials and proves that its image is precisely
the Weyl-invariant sector, including N=1 and collision configurations.
It is not the M2 sphere functional or a choice of a Fermi vacuum. -/
noncomputable section
open scoped Classical
namespace AdS4CFT3.M2DunklFinite
open Finset MvPolynomial
variable {N : ℕ}
abbrev Weyl (N:ℕ) := Equiv.Perm (Fin N)
def averaged (N:ℕ) : Endo N :=
  ((Fintype.card (Weyl N):ℂ)⁻¹) • ∑g:Weyl N,(relabel g).toLinearMap

theorem averaged_apply (P:Wave N) :
    averaged N P=(Fintype.card (Weyl N):ℂ)⁻¹ • ∑g:Weyl N,relabel g P:=by
  simp [averaged,LinearMap.sum_apply]

theorem relabel_after (g h:Weyl N)(P:Wave N):
    relabel g (relabel h P)=relabel (g*h) P:=by
  simp only [relabel,MvPolynomial.rename_rename];rfl

theorem averaging_is_symmetric (P:Wave N):(averaged N P).IsSymmetric:=by
  intro g;change relabel g (averaged N P)=averaged N P
  rw [averaged_apply,map_smul,map_sum]
  simp only [relabel_after]
  exact congrArg ((Fintype.card (Weyl N):ℂ)⁻¹ • ·)
    (Equiv.sum_comp (Equiv.mulLeft g) (fun h=>relabel h P))

theorem cardinal_unit : (Fintype.card (Weyl N):ℂ)≠0:=by exact_mod_cast Fintype.card_ne_zero
theorem identity_on_bosons (P:Wave N)(hp:P.IsSymmetric):averaged N P=P:=by
  rw [averaged_apply]
  simp only [show ∀g:Weyl N,relabel g P=P from hp,Finset.sum_const,Finset.card_univ,
    ←Nat.cast_smul_eq_nsmul ℂ,smul_smul,inv_mul_cancel₀ cardinal_unit,one_smul]

theorem physical_fixed_iff (P:Wave N):averaged N P=P ↔ P.IsSymmetric:=by
  constructor
  · intro e;rw [←e];exact averaging_is_symmetric P
  · exact identity_on_bosons P

theorem spherical_idempotent : averaged N*averaged N=averaged N:=by
  apply LinearMap.ext;intro P;exact identity_on_bosons _ (averaging_is_symmetric P)

theorem true_projector_image (P:Wave N) :
    (∃F:Wave N,averaged N F=P) ↔ P.IsSymmetric:=by
  constructor
  · rintro ⟨F,rfl⟩;exact averaging_is_symmetric _
  · exact fun h=>⟨P,identity_on_bosons P h⟩

def WeylScalar (A:Endo N):Prop:=∀g:Weyl N,∀P:Wave N,relabel g (A P)=A (relabel g P)
def compressed (A:Endo N):Endo N:=averaged N*A*averaged N

theorem protected_image {A:Endo N}(inv:WeylScalar A)(P:Wave N)(sym:P.IsSymmetric):
    (A P).IsSymmetric:=by
  intro g;change relabel g (A P)=_
  rw [inv,show relabel g P=P from sym g]

theorem invariant_commutes_projector {A:Endo N}(inv:WeylScalar A):
    averaged N*A=A*averaged N:=by
  apply LinearMap.ext;intro P;change averaged N (A P)=A (averaged N P)
  calc
    _=(Fintype.card (Weyl N):ℂ)⁻¹ • ∑g:Weyl N,relabel g (A P):=averaged_apply _
    _=(Fintype.card (Weyl N):ℂ)⁻¹ • ∑g:Weyl N,A (relabel g P):=
      congrArg ((Fintype.card (Weyl N):ℂ)⁻¹ • ·) (Finset.sum_congr rfl (fun g _=>inv g P))
    _=_:=by rw [averaged_apply,map_smul,map_sum]

theorem spherical_insertion {A:Endo N}(inv:WeylScalar A)(P:Wave N)(sym:P.IsSymmetric):
    compressed A P=A P:=by
  change averaged N (A (averaged N P))=A P
  rw [identity_on_bosons _ sym,identity_on_bosons _ (protected_image inv P sym)]

theorem preserves_products {A B:Endo N}(a:WeylScalar A)(b:WeylScalar B):
    WeylScalar (A*B):=fun g P=>by
  change relabel g (A (B P))=A (B (relabel g P))
  rw [a,b]

theorem compressed_product {A B:Endo N}(b:WeylScalar B):
    compressed A*compressed B=compressed (A*B):=by
  unfold compressed
  calc
    _=averaged N*A*(averaged N*averaged N)*B*averaged N:=by noncomm_ring
    _=averaged N*A*(averaged N*B)*averaged N:=by rw [spherical_idempotent];noncomm_ring
    _=averaged N*A*B*(averaged N*averaged N):=by
      rw [invariant_commutes_projector b];noncomm_ring
    _=_:=by rw [spherical_idempotent];noncomm_ring

#print axioms true_projector_image
#print axioms compressed_product
end AdS4CFT3.M2DunklFinite
