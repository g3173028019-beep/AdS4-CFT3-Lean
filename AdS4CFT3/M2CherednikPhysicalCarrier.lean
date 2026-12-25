import AdS4CFT3.M2CherednikStrictOrderCalc
/-! # The physical spherical carrier and its filtered PBW inverse
The unit of eHe is e, not the identity on the full labelled wave space.
We model its carrier as a complex submodule of End(C[x]) fixed by the
compression, then prove that the *normalized* invariant-polynomial
coordinates detect exact order in both directions. -/
noncomputable section
open scoped Classical
namespace AdS4CFT3.M2CherednikPBW
open MvPolynomial
open M2DunklFinite (averaged compressed relabel)
variable {N:ℕ}

def compressionMap (N:ℕ):Op N→ₗ[ℂ]Op N where
  toFun:=compressed
  map_add' T U:=by simp [compressed,mul_add,add_mul]
  map_smul' z T:=by simp [compressed,mul_smul_comm,smul_mul_assoc]

def physicalCarrier (N:ℕ)(c:ℂ):Submodule ℂ (Op N):=
  (cherednikImage N c).toSubmodule ⊓ LinearMap.ker (compressionMap N-LinearMap.id)

theorem carrier_iff (c:ℂ)(T:Op N):
    T∈physicalCarrier N c ↔ T∈cherednikImage N c ∧ compressed T=T:=by
  change (T∈cherednikImage N c ∧ compressed T-T=0) ↔ _;simp only [sub_eq_zero]

theorem physical_composition (c:ℂ){T U:Op N}(t:T∈physicalCarrier N c)(u:U∈physicalCarrier N c):
    T*U∈physicalCarrier N c:=by
  obtain ⟨tg,tf⟩:=(carrier_iff c _).mp t
  obtain ⟨ug,uf⟩:=(carrier_iff c _).mp u
  refine (carrier_iff c _).mpr ⟨(cherednikImage N c).mul_mem tg ug,(compressed_iff_bifixed _).mpr ⟨?_,?_⟩⟩
  · intro g;rw [mul_assoc,((compressed_iff_bifixed U).mp uf).1 g]
  · intro g;rw [←mul_assoc,((compressed_iff_bifixed T).mp tf).2 g]

theorem scale_invariant (z:ℂ)(P:Phase N)(h:phaseInvariant P):phaseInvariant (z • P):=by
  intro g b;simp only [MvPolynomial.coeff_smul,h g b,map_smul]

theorem normalized_physical (c:ℂ)(P:Phase N)(h:phaseInvariant P):
    normalizedMap N c P∈physicalCarrier N c:=by
  apply (physicalCarrier N c).smul_mem
  apply (carrier_iff c _).mpr
  exact ⟨ordered_implies_generated c ⟨_,rfl⟩,
    (physical_pbw_criterion c _).mpr ⟨uniform_saturated P,h⟩⟩

theorem undo_normalization (c:ℂ)(P:Phase N):
    (Fintype.card (Group N):ℂ) • normalizedMap N c P=phaseQuantize c P:=by
  change (Fintype.card (Group N):ℂ) • ((Fintype.card (Group N):ℂ)⁻¹ • phaseQuantize c P)=_
  rw [smul_smul,mul_inv_cancel₀ M2DunklFinite.cardinal_unit,one_smul]

theorem normalized_coordinates_injective (c:ℂ):Function.Injective (normalizedMap N c):=by
  intro P Q h;apply uniform_injective;apply faithful_normal_order c
  exact (undo_normalization c P).symm.trans ((congrArg ((Fintype.card (Group N):ℂ) • ·) h).trans
    (undo_normalization c Q))

theorem exact_normalized_physical_carrier (c:ℂ)(T:Op N):
    T∈physicalCarrier N c ↔ ∃!P:Phase N,phaseInvariant P∧normalizedMap N c P=T:=by
  constructor
  · intro h;obtain ⟨P,⟨inv,e⟩,_⟩:=(classify_spherical c T).mp ((carrier_iff c T).mp h)
    let Q:Phase N:=(Fintype.card (Group N):ℂ) • P
    have eq:normalizedMap N c Q=T:=by unfold Q;rw [map_smul,undo_normalization,e]
    exact ⟨Q,⟨scale_invariant _ _ inv,eq⟩,fun R hr=>normalized_coordinates_injective c (hr.2.trans eq.symm)⟩
  · rintro ⟨P,⟨inv,rfl⟩,_⟩;exact normalized_physical c P inv

theorem normalized_order_iff (c:ℂ)(P:Phase N)(d:ℕ):
    normalizedMap N c P∈ofOrder N c d ↔ momentumBound P d:=by
  constructor
  · intro h;have e:=(ofOrder N c d).smul_mem (Fintype.card (Group N):ℂ) h
    rw [undo_normalization,phaseQuantize,read_order] at e
    intro b hb
    have inside:((1:Group N),b)∈(uniform P).support:=Finset.mem_product.mpr ⟨Finset.mem_univ _,hb⟩
    exact e _ inside
  · exact normalized_order c P

#print axioms exact_normalized_physical_carrier
#print axioms normalized_order_iff
end AdS4CFT3.M2CherednikPBW
