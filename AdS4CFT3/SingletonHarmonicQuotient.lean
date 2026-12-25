import AdS4CFT3.SingletonPairTrace
import Mathlib.LinearAlgebra.Isomorphisms
/-! Finite bidegree dictionary for the **whole** free commuting
scalar harmonic flavor subquotient. The domain and tests are from
oscillator words and ordinary pair contraction; the codomain consists
of actual descended functions on the geometric lens. The quotient
forgets precisely equality of commuting scalar symbols. -/
noncomputable section
namespace AdS4CFT3.SingletonHarmonicQuotient
open SingletonKets SingletonTensorStates SingletonScalarSymbol SingletonScalarRange SingletonPairTrace ABJM
set_option backward.isDefEq.respectTransparency false

def traceless (p q:ℕ):Submodule ℂ (Ket (Labels (word p q))):=LinearMap.ker (freeTrace (word p q))
theorem trace_formula (p q:ℕ) (x:Ket (Labels (word p q))) : freeTrace (word p q) x=mixedTrace (symbol (word p q) x) :=
  LinearMap.congr_fun (trace_intertwiner _).symm x

def toHarmonic (p q:ℕ):traceless p q→ₗ[ℂ]harmonicBiforms p q:=
  ((reduction p q).comp (traceless p q).subtype).codRestrict _ (fun x=>by
    change mixedTrace (symbol (word p q) x.val)=0;rw [←trace_formula];exact x.property)
@[simp] theorem harmonic_value (p q:ℕ) (x:traceless p q) :
    (toHarmonic p q x).val.val=symbol (word p q) x.val:=rfl

theorem harmonic_onto (p q:ℕ):Function.Surjective (toHarmonic p q):=by
  intro y;obtain ⟨v,hv⟩:=onto p q y.val
  have e:symbol (word p q) v=y.val.val:=congrArg Subtype.val hv
  have ht:v∈traceless p q:=by change freeTrace (word p q) v=0;rw [trace_formula,e];exact y.property
  refine ⟨⟨v,ht⟩,Subtype.ext (Subtype.ext e)⟩

/-- Impose the actual charge g^(p−q) carried by every word. -/
def gaugeOnly (k p q:ℕ):Submodule ℂ (Ket (Labels (word p q))) where
  carrier:={x|∀ g:residual k,SingletonOrbifold.multiplier g.val (word p q) • x=x}
  zero_mem':=by intro g;rw [smul_zero]
  add_mem':=by intro x y hx hy g;rw [smul_add,hx g,hy g]
  smul_mem':=by intro c x hx g;rw [smul_comm, hx g]

private theorem fixed_nonzero {Z:Type*} [AddCommGroup Z] [Module ℂ Z] (v:Z) (nz:v≠0) (c:ℂ) (hv:c • v=v):c=1:=by
  have e:(c-1) • v=0:=by rw [sub_smul,hv,one_smul,sub_self]
  exact sub_eq_zero.mp ((smul_eq_zero.mp e).resolve_right nz)

theorem gauge_iff (k p q:ℕ) [NeZero k] (v:Ket (Labels (word p q))):v∈gaugeOnly k p q ↔ (k:ℤ)∣((p:ℤ)-q) ∨ v=0 := by
  constructor
  · intro hv;by_cases hz:v=0
    · exact Or.inr hz
    · left;apply (residual_int_character_iff k _).mp;intro g
      have e:=hv g;rw [SingletonOrbifold.character] at e
      exact fixed_nonzero v hz _ e
  · rintro (h|rfl)
    · intro g;rw [SingletonOrbifold.character,(residual_int_character_iff k _).2 h g,one_smul]
    · exact Submodule.zero_mem _

def gaugeFixed (k p q:ℕ):Submodule ℂ (Ket (Labels (word p q))):=traceless p q ⊓ gaugeOnly k p q
def forget (k p q:ℕ):gaugeFixed k p q→ₗ[ℂ]traceless p q:=Submodule.inclusion inf_le_left

def descend (k p q:ℕ) [NeZero k] : gaugeFixed k p q→ₗ[ℂ]invariantBiforms k p q :=
  ((toHarmonic p q).comp (forget k p q)).codRestrict _ (fun x=>by
    rcases (gauge_iff k p q x.val).mp x.property.2 with h|h
    · rw [mixed_orbifold_sector,if_pos h];exact Submodule.mem_top
    · have hz:forget k p q x=0:=Subtype.ext h
      change toHarmonic p q (forget k p q x)∈_;rw [hz,map_zero];exact Submodule.zero_mem _)

theorem descend_onto (k p q:ℕ) [NeZero k]:Function.Surjective (descend k p q):=by
  intro y;by_cases h:(k:ℤ)∣((p:ℤ)-q)
  · obtain ⟨v,hv⟩:=harmonic_onto p q y.val
    exact ⟨⟨v.val,⟨v.property,(gauge_iff k p q v.val).mpr (Or.inl h)⟩⟩,Subtype.ext hv⟩
  · have bot:invariantBiforms k p q=⊥:=(mixed_orbifold_sector k p q).trans (if_neg h)
    have e:y.val=0:=(Submodule.mem_bot ℂ).mp (bot.le y.property)
    use 0;rw [map_zero];exact Subtype.ext e.symm

@[reducible] instance fixed_hasQuotient (k p q:ℕ) : HasQuotient ↥(gaugeFixed k p q) (Submodule ℂ ↥(gaugeFixed k p q)) :=
  @Submodule.hasQuotient ℂ (gaugeFixed k p q) _ _ _

def toLens (k p q:ℕ) [NeZero k] : gaugeFixed k p q→ₗ[ℂ](Gravity.Lens k→ℂ):=
  (mixedLensRestriction k p q).comp (descend k p q)
theorem exact_range (k p q:ℕ) [NeZero k] : LinearMap.range (toLens k p q)=LinearMap.range (mixedLensRestriction k p q) := by
  apply le_antisymm
  · rintro _ ⟨x,rfl⟩;exact ⟨descend k p q x,rfl⟩
  · rintro _ ⟨y,rfl⟩;obtain ⟨v,rfl⟩:=descend_onto k p q y;exact ⟨v,rfl⟩

private def rangeEquiv {X Y:Type*} [AddCommGroup X] [AddCommGroup Y] [Module ℂ X] [Module ℂ Y]
    (f:X→ₗ[ℂ]Y) (t:Submodule ℂ Y) (h:LinearMap.range f=t) : (X ⧸ LinearMap.ker f)≃ₗ[ℂ]t :=
  f.quotKerEquivRange.trans (LinearEquiv.ofEq _ _ h)
private theorem mk_equiv {X Y:Type*} [AddCommGroup X] [AddCommGroup Y] [Module ℂ X] [Module ℂ Y]
    (f:X→ₗ[ℂ]Y) (x y:X) : (Submodule.Quotient.mk x:X ⧸ LinearMap.ker f)=Submodule.Quotient.mk y ↔ f x=f y := by
  rw [←f.quotKerEquivRange.injective.eq_iff];change (⟨f x,LinearMap.mem_range_self f x⟩:LinearMap.range f)=⟨f y,LinearMap.mem_range_self f y⟩ ↔ _
  exact Subtype.ext_iff

abbrev BoundaryModes (k p q:ℕ) [NeZero k]:=gaugeFixed k p q ⧸ LinearMap.ker (toLens k p q)
set_option backward.isDefEq.respectTransparency true in
def dictionary (k p q:ℕ) [NeZero k] :=
  @rangeEquiv ↥(gaugeFixed k p q) (Gravity.Lens k→ℂ) _ _ _ _ (toLens k p q) (LinearMap.range (mixedLensRestriction k p q)) (exact_range k p q)

theorem same_symbol (k p q:ℕ) [NeZero k] (x y:gaugeFixed k p q):
    (Submodule.Quotient.mk x:BoundaryModes k p q)=Submodule.Quotient.mk y ↔
      symbol (word p q) x.val=symbol (word p q) y.val := by
  rw [mk_equiv (toLens k p q) x y];change mixedLensRestriction k p q (descend k p q x)=mixedLensRestriction k p q (descend k p q y) ↔ _
  rw [(mixedLensRestriction_injective _ _ _).eq_iff]
  constructor
  · intro h;exact congrArg (fun z:invariantBiforms k p q=>z.val.val.val) h
  · intro h;exact Subtype.ext (Subtype.ext (Subtype.ext h))

theorem all_flavor_multiplicities (k p q:ℕ) [NeZero k] :
    Module.finrank ℂ (BoundaryModes k p q)=
      if (k:ℤ)∣((p:ℤ)-q) then (p+3).choose 3*(q+3).choose 3-(p+2).choose 3*(q+2).choose 3 else 0 := by
  have e:=(dictionary k p q).finrank_eq.trans (mixed_lens_harmonic_count k p q);with_reducible exact e

end AdS4CFT3.SingletonHarmonicQuotient
#print axioms AdS4CFT3.SingletonHarmonicQuotient.dictionary
#print axioms AdS4CFT3.SingletonHarmonicQuotient.all_flavor_multiplicities
