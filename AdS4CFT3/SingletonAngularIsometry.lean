import AdS4CFT3.SingletonScalarResolution
/-! The scalar super-singleton word subquotient and the true geometric
lens harmonic carry independently constructed inner products. Their
identified highest and descendant scalar flavor modes differ in norm
by a single, explicit degree factor. This is a free/KK comparison and
does not assert anything about dynamical ABJM wavefunction renormalization. -/
noncomputable section
namespace AdS4CFT3.SingletonAngularIsometry
open SingletonKets SingletonScalarSymbol SingletonTensorStates SingletonHarmonicQuotient KetUnitary
open ABJM MvPolynomial HarmonicFischer SingletonScalarResolution HarmonicNorm MeasureTheory
open scoped ComplexConjugate
set_option backward.isDefEq.respectTransparency false

def representative {k a b:ℕ} [NeZero k] (p:invariantBiforms k a b):gaugeFixed k a b:=by
  let v:=lift a b p.val.val.val
  refine ⟨v,?_,?_⟩
  · change SingletonPairTrace.freeTrace _ v=0
    rw [trace_formula,section_symbol _ _ p.val.val.property];exact p.val.property
  · apply (gauge_iff k a b v).mpr;by_cases h:(k:ℤ)∣((a:ℤ)-b)
    · exact Or.inl h
    · right;have bot:invariantBiforms k a b=⊥:=(mixed_orbifold_sector k a b).trans (if_neg h)
      have h0:p.val=0:=(Submodule.mem_bot ℂ).mp (bot.le p.property)
      have e:p.val.val.val=0:=congrArg (fun z:harmonicBiforms a b=>z.val.val) h0
      change lift a b p.val.val.val=0;rw [e,map_zero]

theorem image {k a b:ℕ} [NeZero k] (p:invariantBiforms k a b):
    toLens k a b (representative p)=mixedLensRestriction k a b p:=by
  apply congrArg (mixedLensRestriction k a b)
  exact Subtype.ext (Subtype.ext (Subtype.ext (section_symbol a b p.val.val.property)))

def freeState {k a b:ℕ} [NeZero k] (p:invariantBiforms k a b):Space (Labels (word a b)):=toDomain _ (representative p).val

theorem least_norm {k a b:ℕ} [NeZero k] (p:invariantBiforms k a b) (v:gaugeFixed k a b)
    (he:(Submodule.Quotient.mk v:BoundaryModes k a b)=Submodule.Quotient.mk (representative p)):
    ‖toDomain _ v.val‖^2=‖freeState p‖^2+‖toDomain _ v.val-freeState p‖^2:=by
  have e:= (same_symbol k a b v (representative p)).mp he
  have hz:symbol (word a b) (v.val-(representative p).val)=0:=by rw [map_sub,e,sub_self]
  have hz':inner ℂ (freeState p) (toDomain _ v.val-freeState p)=0:=by
    unfold freeState;rw [←map_sub,inner_image]
    exact orthogonal a b _ _ hz
  have h:=norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ hz'
  simpa only [add_sub_cancel,pow_two] using h

/-- Uniform normalization ratio for the whole scalar flavor space.
The free-state representatives are the orthogonal, minimum-norm lifts
of their commuting-scalar quotient classes. -/
theorem exact_gram {k a b:ℕ} [NeZero k] (p q:invariantBiforms k a b):
    (∫ x,toLens k a b (representative p) x*conj (toLens k a b (representative q) x) ∂lensProbability k)=
      (6*(a.factorial:ℂ)*b.factorial/(a+b+3).factorial)*inner ℂ (freeState q) (freeState p):=by
  rw [image,image,HarmonicFischer.lens,←HarmonicFischer.explicit,←free_gram a b p.val.val.property]
  unfold freeState;rw [inner_image];change _=_ * pair (lift a b q.val.val.val) (lift a b p.val.val.val)
  ring

end AdS4CFT3.SingletonAngularIsometry
#print axioms AdS4CFT3.SingletonAngularIsometry.exact_gram
#print axioms AdS4CFT3.SingletonAngularIsometry.least_norm

