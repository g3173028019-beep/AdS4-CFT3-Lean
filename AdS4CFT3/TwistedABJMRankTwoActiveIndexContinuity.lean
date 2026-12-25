import AdS4CFT3.TwistedABJMFiniteBranchWeightedSum
import AdS4CFT3.TwistedABJMRankTwoResidualWeight
/-! # Conditional full signed active-index continuity at rank two
For genus at least two on the positive principal finite-box
nonresonant locus, impose the precise additional exclusion of a
matter-regular quotient zero with nonzero determinant and same-node
multiple roots. Every base active Weyl orbit persists uniquely.
Every additional active weight tends uniformly to zero, and the
uniform genuine finite cardinality bound controls their full signed
sum. This gives local continuity of the complete original active
index, not a claim at arbitrary rank or genus zero, and not an
unconditional exclusion of pure-Weyl quotient boundary zeros. -/
noncomputable section
open scoped Classical Topology
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Filter Finset

theorem principal_rank_two_active_index_continuous(g:ℕ)(hg:2≤g)
    (n:Fin 4→ℤ)(Bn:∑a:Fin 4,n a=2*(1-(g:ℤ)))
    {k:ℕ}(hk:0<k){τ:ℂ}(nt:τ≠0)(θ₀:PrincipalAnglePoint)
    (NR:¬boundedDegreeResonance (phaseFugacity θ₀.val) τ k 2)
    (No:pureWeylBoundaryExcluded k τ (phaseFugacity θ₀.val)):
    ContinuousAt (principalActiveIndex g n 2 k τ) θ₀:=by
  let A:=PrincipalActivePoint 2 k τ θ₀
  letI:Fintype A:=@Fintype.ofFinite _ (finite_active_quotient_spectrum 2 k τ (phaseFugacity θ₀.val))
  choose G G₀ Gc GM GT GU using fun a:A=>principal_active_branch_weight_limit g n Bn θ₀ a
  have I:∀ᶠθ in 𝓝 θ₀,Function.Injective (fun a:A=>G a θ):=by
    have pair:∀ᶠθ in 𝓝 θ₀,∀a b:A,a≠b→G a θ≠G b θ:=by
      apply eventually_all.mpr;intro a
      apply eventually_all.mpr;intro b
      by_cases eq:a=b
      · exact .of_forall (fun _ h=>False.elim (h eq))
      · have D:ContinuousAt (fun θ:PrincipalAnglePoint=>G a θ-G b θ) θ₀:=(Gc a).sub (Gc b)
        have nonzero:G a θ₀-G b θ₀≠0:=by
          rw [G₀ a,G₀ b]
          exact sub_ne_zero.mpr (fun h=>eq (Subtype.ext h))
        exact (D.eventually_ne nonzero).mono (fun θ h _ eq=>h (sub_eq_zero.mpr eq))
    filter_upwards [pair] with θ h
    intro a b eq
    by_contra ne
    exact h a b ne eq
  have R:=rank_two_residual_orbital_weights_vanish g hg n Bn hk nt θ₀ NR No G GU
  have T:=finite_moving_signed_sum_limit (principalActiveFinset 2 k τ)
    G (principalCoefficientWeight g n 2 k τ)
    (fun a:A=>principalCoefficientWeight g n 2 k τ θ₀ a.val)
    ((universalDegreeBox 2 k τ)^(2*2)) I (eventually_all.mpr GM)
    (.of_forall (principalActiveFinset_card 2 k τ)) GT R
  have E:principalActiveIndex g n 2 k τ θ₀=∑a:A,principalCoefficientWeight g n 2 k τ θ₀ a.val:=by
    unfold principalActiveIndex principalActiveFinset
    rw [sum_map]
    rfl
  unfold ContinuousAt
  rw [E]
  exact T

theorem original_active_principal_rank_two_continuous(g:ℕ)(hg:2≤g)
    (n:Fin 4→ℤ)(Bn:∑a:Fin 4,n a=2*(1-(g:ℤ)))
    {k:ℕ}(hk:0<k){τ:ℂ}(nt:τ≠0)(θ₀:PrincipalAnglePoint)
    (NR:¬boundedDegreeResonance (phaseFugacity θ₀.val) τ k 2)
    (No:pureWeylBoundaryExcluded k τ (phaseFugacity θ₀.val)):
    ContinuousAt (fun θ:PrincipalAnglePoint=>originalActiveAllGenusIndex g n Bn 2 k τ
      (phaseFugacity_nonzero θ.val) (phaseFugacity_balanced θ.property)
      (principalHalfFugacity θ.val)) θ₀:=by
  simp_rw [←principal_active_index_is_original g n Bn 2 k τ]
  exact principal_rank_two_active_index_continuous g hg n Bn hk nt θ₀ NR No

#print axioms original_active_principal_rank_two_continuous
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
