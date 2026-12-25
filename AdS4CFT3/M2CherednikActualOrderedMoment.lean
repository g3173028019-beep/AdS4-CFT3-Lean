import AdS4CFT3.M2CherednikActualTraceCoords
import AdS4CFT3.M2CherednikStrictOrderCalc
/-! # Literal ordered spherical mixed moments
Normalization of the phase-space monomial agrees with position
multiplication followed by the commuting Dunkl momenta and the actual
orbifold projector. The invariant moment is therefore the finite brane
sum of the genuine operators x_i^a D_i^b e, not a symbolic lift chosen
after the PBW theorem. -/
noncomputable section
open scoped Classical
namespace AdS4CFT3.M2CherednikPBW
open Finset MvPolynomial
open M2DunklFinite (averaged D)
variable {N:ℕ}

theorem quantized_single_mode (c:ℂ)(b:Exponent N)(f:State N):
    normalizedMap N c (monomial b f)=posOp f*momenta c (colorList b)*averaged N:=by
  change (Fintype.card (Group N):ℂ)⁻¹ • normalAction N c (uniform (monomial b f))=
    (posOp f*momenta c (colorList b))*((Fintype.card (Group N):ℂ)⁻¹ • ∑g:Group N,permOp g)
  rw [uniform_monomial,map_sum,mul_smul_comm,Finset.mul_sum]
  simp only [one_label];rfl

theorem exponent_repeated_color (i:Fin N)(r:ℕ):
    exponentOf (List.replicate r i)=Finsupp.single i r:=by
  induction r with
  | zero=>simp [exponent_nil]
  | succ r ih=>rw [List.replicate_succ,exponent_cons,ih,←Finsupp.single_add];congr 1;omega

theorem one_color_momentum (c:ℂ)(i:Fin N)(r:ℕ):
    momenta c (colorList (Finsupp.single i r))=(D c i)^r:=by
  calc _=momenta c (List.replicate r i):=by
          rw [←exponent_repeated_color i r];exact reorder_colors c (canonical_reorders _)
       _=_:=by
         induction r with
         | zero=>simp [momenta]
         | succ r ih=>rw [List.replicate_succ,momenta,ih,pow_succ']

theorem position_power (i:Fin N)(a:ℕ):posOp ((X i:State N)^a)=posOp (X i)^a:=by
  induction a with
  | zero=>rw [pow_zero,pow_zero,pos_one]
  | succ a ih=>rw [pow_succ,pos_product,ih,pow_succ]

def braneMoment (N:ℕ)(c:ℂ)(a b:ℕ):Op N:=∑i:Fin N,posOp (X i)^a*(D c i)^b*averaged N

theorem quantized_literal_mixed_trace (c:ℂ)(a b:ℕ):
    normalizedMap N c (GeometricTrace.moment N (a,b))=braneMoment N c a b:=by
  unfold GeometricTrace.moment braneMoment;rw [map_sum]
  apply Finset.sum_congr rfl;intro i _
  rw [MvPolynomial.C_mul_X_pow_eq_monomial,quantized_single_mode,one_color_momentum,position_power]

theorem moment_is_diagonal_invariant (a b:ℕ):
    phaseInvariant (GeometricTrace.moment N (a,b)):=by
  rw [←GeometricTrace.moment_is_trace N (a,b)]
  apply (invariant_iff_polynomial_fixed _).mpr
  intro g;rw [GeometricTrace.diagonal_intertwines];apply congrArg (GeometricTrace.phaseEquiv N)
  have h(i:Fin N):GeometricTrace.originalAction g (M2HiggsMixedTrace.particle i (a,b))=
      M2HiggsMixedTrace.particle (g i) (a,b):=by
    simp only [GeometricTrace.originalAction,M2HiggsMixedTrace.particle,map_mul,map_pow,MvPolynomial.rename_X]
  rw [M2HiggsMixedTrace.mixedTrace,map_sum];simp_rw [h]
  exact Equiv.sum_comp g (fun i:Fin N=>M2HiggsMixedTrace.particle i (a,b))

#print axioms quantized_literal_mixed_trace
#print axioms moment_is_diagonal_invariant
end AdS4CFT3.M2CherednikPBW
