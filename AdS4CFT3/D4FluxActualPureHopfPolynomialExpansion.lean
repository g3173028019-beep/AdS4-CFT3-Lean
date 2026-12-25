import AdS4CFT3.D4FluxActualHolomorphicModeLensSelection
import AdS4CFT3.D4FluxActualScalarChargeCubicDictionary
import AdS4CFT3.D4FluxActualSpinDeckProjection

/-! # Direct coefficient proof of completeness at the highest Hopf edge

In inverse physical null coordinates a homogeneous scalar
of charge +n has only exponents of bidegree (n,0).
Each transformed monomial is literally one of the genuine
holomorphic modes checked differentially above. Expanding
actual finite polynomial support gives a constructive
complete span, avoiding the deep tensor shell finrank
transport. This is the genuine full continuous charge edge,
not the whole lens layer containing other congruent charges. -/
noncomputable section
namespace AdS4CFT3.D4FluxActualPureHopfPolynomialExpansion
open MvPolynomial
open D4FluxActualAmbientExteriorForms (P)
open D4FluxAmbientFormOscillator (Axis)
open D4FluxActualComplexPlaneRadialEuler (Ex)
open D4FluxActualIndependentComplexPhaseWeights (mode coordinate)
open D4FluxActualHolomorphicModesHarmonic (mode_hom genuine_scalar_harmonic)
open D4FluxActualHolomorphicModeLensSelection (coordinate_null exact_mode_hopf)
open D4FluxActualNullCoframeTransform (polynomialInverse polynomialTransform poly_right poly_X poly_C nullX evenAxis oddAxis)
open D4FluxActualSpinDeckProjection (inverse_hom)
open D4FluxActualScalarChargeCubicDictionary (exact_actual_charge WeightSupport)
open D4FluxActualScalarCubicHopfSelection (Charged)
open D4FluxActualScalarNullBidegreeCount (Ex8 ExDegree4 split join bidegrees eo)
open D4FluxRaritaActualEulerHomogeneity (homogeneous_iff)
open D4FluxActualTensorPolynomialTT (scalarHarmonic)
open D4FluxActualTensorHaarHarmonicLayers (scalarRep scalarHaar_rep)
open D4FluxActualNullFormBasisCharge (polynomialWeight)
theorem pure_bidegree {n:ℕ} (e:Ex8) (H:e.degree=n) (Q:polynomialWeight e=n):
    (split e).1.degree=n∧(split e).2=0:=by
  have Z:=bidegrees (a:=n) (b:=0) e (by simpa using H) (by simpa using Q)
  exact ⟨Z.1,(Finsupp.degree_eq_zero_iff _).mp Z.2⟩
theorem pure_transform_monomial (e:Ex8) (c:ℂ) (H:(split e).2=0):
    polynomialTransform (monomial e c)=c • mode true (split e).1:=by
  have O(a:Fin 4):e (oddAxis a)=0:=by
    have E:=congrArg (fun q:Ex=>q a) H
    simpa [split] using E
  rw [monomial_eq,Finsupp.prod_fintype _ _ (fun _=>pow_zero _),map_mul,poly_C,map_prod,←smul_eq_C_mul]
  apply congrArg (fun v:P=>c • v)
  rw [←Equiv.prod_comp eo (fun i:Axis=>polynomialTransform (X i^e i)),Fintype.prod_sum_type]
  simp only [eo,Equiv.coe_fn_mk,Sum.elim_inl,Sum.elim_inr,map_pow,poly_X,O,pow_zero,Finset.prod_const_one,mul_one]
  simp [mode,split,coordinate_null]
theorem coefficient_bidegree {n:ℕ} {f:P} (hf:f.IsHomogeneous n) (hq:Charged n f)
    (e:Ex8) (he:e∈(polynomialInverse f).support):
      (split e).1.degree=n∧(split e).2=0:=by
  have H:(polynomialInverse f).coeff e≠0:=mem_support_iff.mp he
  exact pure_bidegree e (by rw [Finsupp.degree_eq_weight_one]; exact inverse_hom hf H) ((exact_actual_charge _ _).mp hq e H)
theorem constructive_expansion {n:ℕ} {f:P} (hf:f.IsHomogeneous n) (hq:Charged n f):
    f=∑e∈(polynomialInverse f).support,(polynomialInverse f).coeff e • mode true (split e).1:=by
  calc
    f=polynomialTransform (polynomialInverse f):=(poly_right f).symm
    _=polynomialTransform (∑e∈(polynomialInverse f).support,monomial e ((polynomialInverse f).coeff e)):=by
      rw [support_sum_monomial_coeff]
    _=_:=by
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro e he
      exact pure_transform_monomial e _ (coefficient_bidegree hf hq e he).2
theorem complete_polynomial_span {n:ℕ} {f:P} (hf:scalarHarmonic n f) (hq:Charged n f):
    f∈Submodule.span ℂ (Set.range (fun e:ExDegree4 n=>mode true e.val)):=by
  have H: f.IsHomogeneous n:=(homogeneous_iff _ _).mp hf.1
  rw [constructive_expansion H hq]
  apply Submodule.sum_mem
  intro e he
  apply Submodule.smul_mem
  apply Submodule.subset_span
  exact ⟨⟨(split e).1,(coefficient_bidegree H hq e he).1⟩,rfl⟩
theorem genuine_mode_packet (n:ℕ) (e:ExDegree4 n):
    scalarHarmonic n (mode true e.val) ∧ Charged n (mode true e.val):=by
  constructor
  · simpa only [e.property] using genuine_scalar_harmonic true e.val
  · intro t
    simpa only [e.property] using exact_mode_hopf e.val t
end AdS4CFT3.D4FluxActualPureHopfPolynomialExpansion
#print axioms AdS4CFT3.D4FluxActualPureHopfPolynomialExpansion.complete_polynomial_span
