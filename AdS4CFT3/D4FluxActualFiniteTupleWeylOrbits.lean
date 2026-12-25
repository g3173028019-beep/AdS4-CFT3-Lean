import Mathlib.Data.Sym.Card
import Mathlib.Data.Fintype.Fin
import Mathlib.Logic.Equiv.Basic
import Mathlib.Tactic

/-! # Exact row-list quotient by the finite Weyl group

For any finite alphabet the multiset of entries is the complete
invariant of an actual ordered row assignment under Weyl color
permutations. Equality of multisets gives an explicit family of
bijections of equal-letter fibers and hence a single actual Weyl
permutation. Repeated letters are neither assumed distinct nor
divided out incorrectly. Applied to the alphabet of mixed degree-p
four-flavor monomials this computes the protected orbit multiplicity.
-/
noncomputable section
namespace AdS4CFT3.D4FluxActualFiniteTupleWeylOrbits
open Function
variable {α:Type*} [Fintype α] [DecidableEq α] {n:ℕ}
def bag (f:Fin n→α):Sym α n:=⟨(List.ofFn f:Multiset α),by simp⟩
theorem bag_permute (π:Equiv.Perm (Fin n)) (f:Fin n→α):
    bag (f∘π)=bag f:=by
  apply Subtype.ext
  exact Quot.sound (π.ofFn_comp_perm f)
theorem bag_surjective:Surjective (bag (α:=α) (n:=n)):=by
  intro s
  obtain ⟨l,E⟩:=Quotient.exists_rep s.val
  change (l:Multiset α)=s.val at E
  have L:l.length=n:=by
    have H:=s.property
    rw [←E] at H
    exact H
  let f:Fin n→α:=fun i=>l.get (Fin.cast L.symm i)
  refine ⟨f,Subtype.ext ?_⟩
  change (List.ofFn f:Multiset α)=s.val
  rw [←E]
  congr 1
  apply List.ext_get
  · simpa using L.symm
  · intro i h₁ h₂
    simp [f]
theorem equal_fiber_card {f g:Fin n→α} (H:bag f=bag g) (a:α):
    Fintype.card {i:Fin n//f i=a}=Fintype.card {i:Fin n//g i=a}:=by
  have E:=congrArg (fun s:Sym α n=>Multiset.count a s.val) H
  simp only [bag,Multiset.coe_count] at E
  rw [List.count_ofFn,List.count_ofFn] at E
  simpa [Fintype.card_subtype] using E
theorem bag_fiber_permutation {f g:Fin n→α} (H:bag f=bag g):
    ∃π:Equiv.Perm (Fin n),f=g∘π:=by
  let e (a:α):{i:Fin n//f i=a}≃{i:Fin n//g i=a}:=
    Fintype.equivOfCardEq (equal_fiber_card H a)
  let π:=Equiv.ofFiberEquiv e
  refine ⟨π,?_⟩
  funext i
  exact (Equiv.ofFiberEquiv_map e i).symm
theorem actual_Weyl_orbit_iff (f g:Fin n→α):
    bag f=bag g ↔ ∃π:Equiv.Perm (Fin n),f=g∘π:=by
  constructor
  · exact bag_fiber_permutation
  · rintro ⟨π,rfl⟩;exact bag_permute π g
end AdS4CFT3.D4FluxActualFiniteTupleWeylOrbits
#print axioms AdS4CFT3.D4FluxActualFiniteTupleWeylOrbits.actual_Weyl_orbit_iff
