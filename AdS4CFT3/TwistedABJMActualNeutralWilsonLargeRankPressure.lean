import AdS4CFT3.TwistedABJMActualNeutralWilsonDualNorm
/-! # Large-rank optimal pointwise-normalized neutral Wilson pressure

The exact finite localized dual maximum reads the absolute physical
sum. At fixed positive k the verified genuine support entropy is
subleading at N^{3/2}. Consequently a rank-dependent sequence of
actual center-neutral, pointwise-unit Wilson polynomials can read the
leading pressure of the largest genuine active orbital modulus. We
do not restrict polynomial degree or coefficients uniformly, and
this is not a result for any fixed Wilson loop, the uninserted index,
or a particular proposed large-N saddle family.
-/
noncomputable section
open scoped Classical Topology
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Finset Filter
theorem actual_neutral_wilson_optimal_pressure_negligible
    {k:ℕ}(hk:0<k)(τ:ℕ→ℂ)(Y H:ℕ→Flavors)
    (ny:∀N a,Y N a≠0)(B:∀N,balanced (Y N))(L:∀N,PhysicalHalfLift (Y N) (H N))
    (g:ℕ→ℕ)(n:ℕ→Fin 4→ℤ)(Bn:∀N,∑a:Fin 4,n N a=2*(1-(g N:ℤ)))
    (o:∀N,Quotient (activeWeylSetoid N k (τ N) (Y N)))
    (M:∀(N:ℕ)(q:Quotient (activeWeylSetoid N k (τ N) (Y N))),
      ‖physicalWeylOrbitalWeight (g N) (n N) (Bn N) (ny N) (B N) (H N) q‖≤
      ‖physicalWeylOrbitalWeight (g N) (n N) (Bn N) (ny N) (B N) (H N) (o N)‖):
    ∃P:∀N:ℕ,ActualSignedTracePolynomial N,
      (∀N d,(P N).coeff d≠0→(k:ℤ)∣signedWindingMonomialCharge d)∧
      (∀N (q:Quotient (activeWeylSetoid N k (τ N) (Y N))),
        ‖actualSignedTraceEvaluation (P N) q‖=1)∧
      Tendsto (fun N:ℕ=>(Real.log ‖actualAllGenusInsertedIndex (N:=N) (k:=k) (τ:=τ N)
          (g N) (n N) (Bn N) (ny N) (B N) (H N) (actualSignedTraceEvaluation (P N))‖-
        Real.log ‖physicalWeylOrbitalWeight (g N) (n N) (Bn N) (ny N) (B N) (H N) (o N)‖)/
        ((N:ℝ)*Real.sqrt N)) atTop (𝓝 0):=by
  have E(N:ℕ):=actual_neutral_wilson_attains_absolute_sum (N:=N) (k:=k) (τ:=τ N)
    hk (g N) (n N) (Bn N) (ny N) (B N) (L N)
  choose P HP U V using E
  refine ⟨P,HP,U,?_⟩
  have Q(N:ℕ):
      ‖actualAllGenusInsertedIndex (N:=N) (k:=k) (τ:=τ N) (g N) (n N) (Bn N) (ny N) (B N)
          (H N) (actualSignedTraceEvaluation (P N))‖=
        actualAllGenusAbsoluteSum (g N) (n N) (Bn N) N k (τ N) (ny N) (B N) (H N):=by
    rw [V,Complex.norm_real,Real.norm_of_nonneg]
    unfold actualAllGenusAbsoluteSum
    exact sum_nonneg fun _ _=>norm_nonneg _
  simp_rw [Q]
  exact actual_all_genus_absolute_pressure_gap_negligible k τ Y H ny B L g n Bn o M

#print axioms actual_neutral_wilson_optimal_pressure_negligible
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
