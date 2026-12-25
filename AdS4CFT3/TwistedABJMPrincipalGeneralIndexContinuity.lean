import AdS4CFT3.TwistedABJMFiniteBranchWeightedSum
import AdS4CFT3.TwistedABJMPrincipalGeneralResidualWeight
/-! # Conditional continuity of the full original signed active index at any rank
For g≥2, bounded physical annulus, actual finite chiral exclusion,
and absence of nonzero-determinant matter-regular repeated-root
quotient zeros, every regular base orbit persists and every
remaining orbital weight tends uniformly to zero. The existing
true fixed-rank uniform count bound controls their entire
complex sum. This generalizes the previously verified rank-two
continuity theorem while exposing the exact physical boundary
conditions still to be solved at higher rank. -/
noncomputable section
open scoped Classical Topology
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Filter Finset

theorem principal_general_active_index_continuous(g:ℕ)(hg:2≤g)
    (n:Fin 4→ℤ)(Bn:∑a:Fin 4,n a=2*(1-(g:ℤ)))
    {N k:ℕ}(hN:0<N)(hk:0<k){τ:ℂ}(nt:τ≠0)(θ₀:PrincipalAnglePoint)
    (NR:¬boundedDegreeResonance (phaseFugacity θ₀.val) τ k N)
    (Ch:PrincipalFiniteChiralExcluded N k τ θ₀.val)
    (No:pureWeylBoundaryExcludedAtRank N k τ (phaseFugacity θ₀.val)):
    ContinuousAt (principalActiveIndex g n N k τ) θ₀:=by
  let A:=PrincipalActivePoint N k τ θ₀
  letI:Fintype A:=@Fintype.ofFinite _ (finite_active_quotient_spectrum N k τ (phaseFugacity θ₀.val))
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
  have R:=general_residual_orbital_weights_vanish g hg n Bn hN hk nt θ₀ NR Ch No G GU
  have T:=finite_moving_signed_sum_limit (principalActiveFinset N k τ)
    G (principalCoefficientWeight g n N k τ)
    (fun a:A=>principalCoefficientWeight g n N k τ θ₀ a.val)
    ((universalDegreeBox N k τ)^(2*N)) I (eventually_all.mpr GM)
    (.of_forall (principalActiveFinset_card N k τ)) GT R
  have E:principalActiveIndex g n N k τ θ₀=∑a:A,principalCoefficientWeight g n N k τ θ₀ a.val:=by
    unfold principalActiveIndex principalActiveFinset
    rw [sum_map]
    rfl
  unfold ContinuousAt
  rw [E]
  exact T

theorem original_active_principal_general_continuous(g:ℕ)(hg:2≤g)
    (n:Fin 4→ℤ)(Bn:∑a:Fin 4,n a=2*(1-(g:ℤ)))
    {N k:ℕ}(hN:0<N)(hk:0<k){τ:ℂ}(nt:τ≠0)(θ₀:PrincipalAnglePoint)
    (NR:¬boundedDegreeResonance (phaseFugacity θ₀.val) τ k N)
    (Ch:PrincipalFiniteChiralExcluded N k τ θ₀.val)
    (No:pureWeylBoundaryExcludedAtRank N k τ (phaseFugacity θ₀.val)):
    ContinuousAt (fun θ:PrincipalAnglePoint=>originalActiveAllGenusIndex g n Bn N k τ
      (phaseFugacity_nonzero θ.val) (phaseFugacity_balanced θ.property)
      (principalHalfFugacity θ.val)) θ₀:=by
  simp_rw [←principal_active_index_is_original g n Bn N k τ]
  exact principal_general_active_index_continuous g hg n Bn hN hk nt θ₀ NR Ch No

#print axioms original_active_principal_general_continuous
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
