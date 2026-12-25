import AdS4CFT3.TwistedABJMStarMatterScale
/-! # Actual chiral and Cartan factorization at arbitrary finite rank
The rank-two factorization is universal: the full Cartan monomial
cancels its pairwise contribution exactly, leaving the physical
quadratic vector-Weyl product and the complete relative quartets.
The phase (-1)^(N²) of the original universal genus-three handle
is retained. No on-shell or regularity cancellation of Weyl zeros. -/
noncomputable section
open scoped Classical Matrix
namespace AdS4CFT3.Twisted.CyclicSector.Star.OddChain
open Finset Complex Matrix
variable {J:Type*}[Fintype J][DecidableEq J]

theorem arbitrary_rank_cartan_removed (a b t:ℂ)(x y:J→ℂ)
    (nx:∀i,x i≠0)(ny:∀j,y j≠0):
    chiralNumerator (pairedMass a b t) x y=
      cartanWeight x y^2*(∏i:J,∏j:J,relativeChiral a b t (y j/x i)):=by
  have E(i j:J):fourChirals (pairedMass a b t) (x i) (y j)=
      (x i*y j)^2*relativeChiral a b t (y j/x i):=by
    change (y j-a*x i)*(y j-b*x i)*(x i-a⁻¹*Complex.exp t*y j)*
      (x i-b⁻¹*Complex.exp (-t)*y j)=_
    unfold relativeChiral
    field_simp [nx i,ny j]
  simp only [chiralNumerator,E,prod_mul_distrib]
  have C:(∏i:J,∏j:J,(x i*y j)^2)=cartanWeight x y^2:=by
    calc
      _=(∏i:J,(x i)^ (2*Fintype.card J))*(∏i:J,(y i)^(2*Fintype.card J)):=by
        simp only [mul_pow,prod_mul_distrib,prod_const,card_univ,←pow_mul]
        rw [←Finset.prod_pow];simp only [←pow_mul]
      _=_:=by
        simp only [cartanWeight,mul_pow,prod_mul_distrib,←Finset.prod_pow,←pow_mul]
        rw [Nat.mul_comm 2 (Fintype.card J)]

  rw [C]

theorem arbitrary_rank_original_handle {k:ℕ}{τ a b t:ℂ}(x y:J→ℂ)
    (nx:∀i,x i≠0)(ny:∀i,y i≠0)(S:solutions k τ (pairedMass a b t) x y):
    handleElement k τ (pairedMass a b t) x y=
      (-1:ℂ)^((Fintype.card J)^2)*
      (originalLogJacobian (k:ℂ) (pairedMass a b t) x y).det^2*
      (∏i:J,∏j:J,relativeChiral a b t (y j/x i))/(vectorWeyl x*vectorWeyl y)^2:=by
  have nz:cartanWeight x y≠0:=prod_ne_zero_iff.mpr
    (fun i _=>pow_ne_zero _ (mul_ne_zero (nx i) (ny i)))
  rw [handleElement,original_on_solutions S,arbitrary_rank_cartan_removed a b t x y nx ny,
      fullDenominator,mul_pow]
  by_cases E:vectorWeyl x*vectorWeyl y=0
  · simp [E]
  · field_simp [nz,E] <;>ring

theorem vector_weyl_nonzero_of_distinct (x:J→ℂ)(X:Function.Injective x)(N:∀i,x i≠0):
    vectorWeyl x≠0:=by
  unfold vectorWeyl
  apply prod_ne_zero_iff.mpr
  intro i hi
  apply prod_ne_zero_iff.mpr
  intro j hj
  unfold vectorEntry
  by_cases E:i=j
  · simp [E]
  · have H:1-x j/x i≠0:=by
      intro z
      have Z:x j/x i=1:=(sub_eq_zero.mp z).symm
      have Q:x j=x i:=by simpa using (div_eq_iff (N i)).mp Z
      exact E ((X Q).symm)
    simp [E,Ne.symm E,H]

#print axioms arbitrary_rank_original_handle
#print axioms vector_weyl_nonzero_of_distinct
end AdS4CFT3.Twisted.CyclicSector.Star.OddChain

