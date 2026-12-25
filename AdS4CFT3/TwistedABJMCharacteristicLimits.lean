import AdS4CFT3.TwistedABJMCharacteristicBethePolynomials
import Mathlib.Topology.Algebra.MvPolynomial
/-! # Monic quotient equations preserve every Weyl-root multiplicity
Compute the two monic remainders in a universal multivariate ring.
Their coefficients specialize to the actual remainder coefficients
at arbitrary numerical holonomies, since division by a monic
polynomial commutes with every ring homomorphism. Consequently
every coefficient varies polynomially in the gauge roots and
chemical fugacities. Every genuine distinct-root Bethe family
has zero remainder, and even at a repeated-root limit the *entire*
characteristic polynomial (with multiplicities) divides the
limiting cleared row polynomial. -/
noncomputable section
open scoped Classical Polynomial Topology
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Finset Filter Polynomial
variable {J:Type*}[Fintype J]
variable {ι:Type*}{F:Filter ι}[NeBot F]

abbrev RootVar(J:Type*):=Fin 4⊕(J⊕J)
abbrev ParamRing(J:Type*):=MvPolynomial (RootVar J) ℂ
def varY(a:Fin 4):ParamRing J:=MvPolynomial.X (.inl a)
def varX(i:J):ParamRing J:=MvPolynomial.X (.inr (.inl i))
def varZ(j:J):ParamRing J:=MvPolynomial.X (.inr (.inr j))
def rootAssignment(Y:Flavors)(x y:J→ℂ):RootVar J→ℂ:=Sum.elim Y (Sum.elim x y)

theorem specialize_varY(Y:Flavors)(x y:J→ℂ):
    (MvPolynomial.eval (rootAssignment Y x y))∘(varY (J:=J))=Y:=by
  funext a;simp [rootAssignment,varY]
theorem specialize_varX(Y:Flavors)(x y:J→ℂ):
    (MvPolynomial.eval (rootAssignment Y x y))∘varX=x:=by
  funext i;simp [rootAssignment,varX]
theorem specialize_varZ(Y:Flavors)(x y:J→ℂ):
    (MvPolynomial.eval (rootAssignment Y x y))∘varZ=y:=by
  funext j;simp [rootAssignment,varZ]

theorem lower_remainder_coefficient_polynomial(k:ℕ)(Y:Flavors)(x y:J→ℂ)(n:ℕ):
    (lowerRemainder k Y x y).coeff n=
      MvPolynomial.eval (rootAssignment Y x y)
        ((lowerRemainder k (varY (J:=J)) varX varZ).coeff n):=by
  have H:=lowerRemainder_map (MvPolynomial.eval (rootAssignment Y x y)) k (varY (J:=J)) varX varZ
  rw [specialize_varY,specialize_varX,specialize_varZ] at H
  rw [←H,Polynomial.coeff_map]

theorem upper_remainder_coefficient_polynomial(k:ℕ)(τ:ℂ)(Y:Flavors)(x y:J→ℂ)(n:ℕ):
    (upperRemainder k τ Y x y).coeff n=
      MvPolynomial.eval (rootAssignment Y x y)
        ((upperRemainder k (MvPolynomial.C τ) (varY (J:=J)) varX varZ).coeff n):=by
  have H:=upperRemainder_map (MvPolynomial.eval (rootAssignment Y x y)) k
    (MvPolynomial.C τ) (varY (J:=J)) varX varZ
  rw [specialize_varY,specialize_varX,specialize_varZ,MvPolynomial.eval_C] at H
  rw [←H,Polynomial.coeff_map]

theorem assignment_limit {Y₀:Flavors}(Y:ι→Flavors)(HY:Tendsto Y F (𝓝 Y₀))
    (x y:ι→J→ℂ)(ξ η:J→ℂ)(NX:∀i,Tendsto (fun t=>x t i) F (𝓝 (ξ i)))
    (NZ:∀j,Tendsto (fun t=>y t j) F (𝓝 (η j))):
    Tendsto (fun t=>rootAssignment (Y t) (x t) (y t)) F (𝓝 (rootAssignment Y₀ ξ η)):=by
  apply tendsto_pi_nhds.mpr
  rintro (a|(i|j))
  · exact ((continuous_apply a).continuousAt.tendsto).comp HY
  · exact NX i
  · exact NZ j

theorem exact_lower_remainder_limit(k:ℕ){Y₀:Flavors}(Y:ι→Flavors)(HY:Tendsto Y F (𝓝 Y₀))
    (x y:ι→J→ℂ)(ξ η:J→ℂ)(NX:∀i,Tendsto (fun t=>x t i) F (𝓝 (ξ i)))
    (NZ:∀j,Tendsto (fun t=>y t j) F (𝓝 (η j)))(n:ℕ):
    Tendsto (fun t=>(lowerRemainder k (Y t) (x t) (y t)).coeff n) F
      (𝓝 ((lowerRemainder k Y₀ ξ η).coeff n)):=by
  simp_rw [lower_remainder_coefficient_polynomial]
  exact (MvPolynomial.continuous_eval _).continuousAt.tendsto.comp (assignment_limit Y HY x y ξ η NX NZ)

theorem exact_upper_remainder_limit(k:ℕ)(τ:ℂ){Y₀:Flavors}(Y:ι→Flavors)(HY:Tendsto Y F (𝓝 Y₀))
    (x y:ι→J→ℂ)(ξ η:J→ℂ)(NX:∀i,Tendsto (fun t=>x t i) F (𝓝 (ξ i)))
    (NZ:∀j,Tendsto (fun t=>y t j) F (𝓝 (η j)))(n:ℕ):
    Tendsto (fun t=>(upperRemainder k τ (Y t) (x t) (y t)).coeff n) F
      (𝓝 ((upperRemainder k τ Y₀ ξ η).coeff n)):=by
  simp_rw [upper_remainder_coefficient_polynomial]
  exact (MvPolynomial.continuous_eval _).continuousAt.tendsto.comp (assignment_limit Y HY x y ξ η NX NZ)

theorem true_limit_preserves_full_remainders(k:ℕ)(τ:ℂ){Y₀:Flavors}(Y:ι→Flavors)(HY:Tendsto Y F (𝓝 Y₀))
    (x y:ι→J→ℂ)(ξ η:J→ℂ)(NX:∀i,Tendsto (fun t=>x t i) F (𝓝 (ξ i)))
    (NZ:∀j,Tendsto (fun t=>y t j) F (𝓝 (η j)))
    (S:∀ᶠt in F,solutions k τ (Y t) (x t) (y t))
    (R:∀ᶠt in F,configurationRegular (Y t) (x t) (y t))
    (D:∀ᶠt in F,Function.Injective (x t)∧Function.Injective (y t)):
    lowerRemainder k Y₀ ξ η=0∧upperRemainder k τ Y₀ ξ η=0:=by
  have E:∀ᶠt in F,lowerRemainder k (Y t) (x t) (y t)=0∧upperRemainder k τ (Y t) (x t) (y t)=0:=by
    filter_upwards [S,R,D] with t s r d
    exact true_original_vacuum_remainders d.1 d.2 r s
  constructor
  · ext n
    rw [coeff_zero]
    have T: (fun t=>(lowerRemainder k (Y t) (x t) (y t)).coeff n)=ᶠ[F](fun _=>0):=
      E.mono (fun t h=>by change (lowerRemainder k (Y t) (x t) (y t)).coeff n=0;rw [h.1,coeff_zero])
    exact tendsto_nhds_unique (exact_lower_remainder_limit k Y HY x y ξ η NX NZ n)
      (tendsto_const_nhds.congr' T.symm)
  · ext n
    rw [coeff_zero]
    have T: (fun t=>(upperRemainder k τ (Y t) (x t) (y t)).coeff n)=ᶠ[F](fun _=>0):=
      E.mono (fun t h=>by change (upperRemainder k τ (Y t) (x t) (y t)).coeff n=0;rw [h.2,coeff_zero])
    exact tendsto_nhds_unique (exact_upper_remainder_limit k τ Y HY x y ξ η NX NZ n)
      (tendsto_const_nhds.congr' T.symm)

theorem true_limit_characteristic_divisibility(k:ℕ)(τ:ℂ){Y₀:Flavors}(Y:ι→Flavors)(HY:Tendsto Y F (𝓝 Y₀))
    (x y:ι→J→ℂ)(ξ η:J→ℂ)(NX:∀i,Tendsto (fun t=>x t i) F (𝓝 (ξ i)))
    (NZ:∀j,Tendsto (fun t=>y t j) F (𝓝 (η j)))
    (S:∀ᶠt in F,solutions k τ (Y t) (x t) (y t))
    (R:∀ᶠt in F,configurationRegular (Y t) (x t) (y t))
    (D:∀ᶠt in F,Function.Injective (x t)∧Function.Injective (y t)):
    characteristic ξ∣lowerRowPolynomial k Y₀ η∧characteristic η∣upperRowPolynomial k τ Y₀ ξ:=by
  obtain ⟨L,U⟩:=true_limit_preserves_full_remainders k τ Y HY x y ξ η NX NZ S R D
  exact ⟨(Polynomial.modByMonic_eq_zero_iff_dvd (characteristic_monic ξ)).mp L,
    (Polynomial.modByMonic_eq_zero_iff_dvd (characteristic_monic η)).mp U⟩

#print axioms true_limit_characteristic_divisibility
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
