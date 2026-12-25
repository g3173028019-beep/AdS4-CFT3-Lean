import AdS4CFT3.M2CherednikQuantumTraceLift
import AdS4CFT3.M2CherednikPhysicalCarrier
/-! # From generating invariant symbols to the entire spherical operator algebra
Strict order descent terminates at the actual zero subspace. Generation
does not rely on algebraic independence of the mixed traces (which is
false at finite rank), on regular phase points only, or on choosing one
particular expression for the homogeneous top component. -/
noncomputable section
open scoped Classical
namespace AdS4CFT3.M2CherednikPBW
open Finset MvPolynomial
variable {N:ℕ}{I:Type*}

theorem remove_top_coefficient (P:Phase N){d:ℕ}(bd:momentumBound P d)(b:Exponent N)
    (high:d≤height b):(P-homogeneousComponent d P).coeff b=0:=by
  rw [MvPolynomial.coeff_sub,MvPolynomial.coeff_homogeneousComponent,←color_height_degree]
  by_cases same:height b=d
  · simp [same]
  · have absent:b∉P.support:=fun h=>same (le_antisymm (bd b h) high)
    simp [same,MvPolynomial.notMem_support_iff.mp absent]

theorem remove_top_in_true_filtration (c:ℂ)(P:Phase N){d:ℕ}(bd:momentumBound P d):
    normalizedMap N c (P-homogeneousComponent d P)∈strictlyBelow N c d:=by
  cases d with
  | zero=>
    have e:P-homogeneousComponent 0 P=0:=by
      apply MvPolynomial.ext;intro b;rw [remove_top_coefficient P bd b (Nat.zero_le _)]
      simp
    rw [e,map_zero];exact (strictlyBelow N c 0).zero_mem
  | succ k=>
    apply normalized_order c
    intro b hb
    by_contra! big
    exact MvPolynomial.mem_support_iff.mp hb (remove_top_coefficient P bd b (by omega))

theorem lift_top_of_invariant (c:ℂ)(V:Submodule ℂ (Op N))
    (prodClosed:∀U∈V,∀T∈V,U*T∈V)(unit:M2DunklFinite.averaged N∈V)
    (f:I→Phase N)(w:I→ℕ)(hom:∀i,(f i).IsHomogeneous (w i))
    (inv:∀i,phaseInvariant (f i))(primitive:∀i,represented c V (w i) (f i))
    (generates:∀Q:Phase N,phaseInvariant Q→Q∈Algebra.adjoin ℂ (Set.range f))
    (P:Phase N){d:ℕ}(s:phaseInvariant P)(bound:momentumBound P d):
    ∃T∈V,normalizedMap N c P-T∈strictlyBelow N c d:=by
  let Q:=homogeneousComponent d P
  have qs:phaseInvariant Q:=homogeneous_cut_invariant P s d
  have purity:Q.IsHomogeneous d:=homogeneousComponent_isHomogeneous d P
  obtain ⟨T,inside,lower⟩:=can_lift_every_homogeneous_trace c V prodClosed unit f w hom inv primitive
    Q d (generates Q qs) purity
  refine ⟨T,inside,?_⟩
  have first:=remove_top_in_true_filtration c P bound
  have iden:normalizedMap N c P-T=normalizedMap N c (P-Q)-(T-normalizedMap N c Q):=by
    rw [map_sub];abel
  rw [iden];exact (strictlyBelow N c d).sub_mem first lower

/-- Any physically closed space containing the unit and correct lifts of
all generating symbols equals the entire true eHe. Physicality of V is
what guarantees that the subtraction at each step is **itself** a sphere
operator, so it admits unique polynomial PBW coordinates of lower order. -/
theorem full_generation_from_symbols (c:ℂ)(V:Submodule ℂ (Op N))(physical:V≤physicalCarrier N c)
    (prodClosed:∀U∈V,∀T∈V,U*T∈V)(unit:M2DunklFinite.averaged N∈V)
    (f:I→Phase N)(w:I→ℕ)(hom:∀i,(f i).IsHomogeneous (w i))
    (inv:∀i,phaseInvariant (f i))(primitive:∀i,represented c V (w i) (f i))
    (generates:∀Q:Phase N,phaseInvariant Q→Q∈Algebra.adjoin ℂ (Set.range f)):
    V=physicalCarrier N c:=by
  have all(d:ℕ):∀P:Phase N,phaseInvariant P→momentumBound P d→normalizedMap N c P∈V:=by
    induction d with
    | zero=>
      intro P sym bounded
      obtain ⟨T,ht,small⟩:=lift_top_of_invariant c V prodClosed unit f w hom inv primitive generates P sym bounded
      have e:normalizedMap N c P=T:=sub_eq_zero.mp (show normalizedMap N c P-T=0 from small)
      rwa [e]
    | succ k ih=>
      intro P sym bounded
      obtain ⟨T,ht,small⟩:=lift_top_of_invariant c V prodClosed unit f w hom inv primitive generates P sym bounded
      have residual:normalizedMap N c P-T∈physicalCarrier N c:=
        (physicalCarrier N c).sub_mem (normalized_physical c P sym) (physical ht)
      obtain ⟨R,⟨r,eq⟩,_⟩:=(exact_normalized_physical_carrier c _).mp residual
      have within:normalizedMap N c R∈ofOrder N c k:=by rw [eq];exact small
      have done:=ih R r ((normalized_order_iff c R k).mp within)
      rw [eq] at done
      simpa only [sub_add_cancel] using V.add_mem done ht
  apply le_antisymm physical;intro T inside
  obtain ⟨P,⟨invP,eq⟩,_⟩:=(exact_normalized_physical_carrier c T).mp inside
  rw [←eq];exact all (P.support.sup height) P invP (fun _ hb=>Finset.le_sup hb)

#print axioms full_generation_from_symbols
end AdS4CFT3.M2CherednikPBW
