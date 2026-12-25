import AdS4CFT3.TwistedABJMPrincipalGeneralStrictSpectrum
import AdS4CFT3.TwistedABJMFiniteBranchWeightedSum
/-! # Strict boundary continuity of the full original active index at every genus and rank
At any positive N with actual finite chiral exclusion and finite-box
nonescape, strict matter-regular quotient boundary exclusion
makes every base active orbit persist uniquely and exhausts
the nearby spectrum. Hence the finite active orbit count is
locally constant and the complete original complex signed sum
is continuous at every genus with arbitrary balanced integral
twist. This includes g=0 and g=1 under the precise stronger
boundary condition, without claiming their continuity from
the weaker g≥2 determinant suppression argument. -/
noncomputable section
open scoped Classical Topology
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Finset Filter

theorem strict_general_active_card_locally_constant
    {N k:ℕ}(hN:0<N)(hk:0<k){τ:ℂ}(nt:τ≠0)(θ₀:PrincipalAnglePoint)
    (NR:¬boundedDegreeResonance (phaseFugacity θ₀.val) τ k N)
    (Ch:PrincipalFiniteChiralExcluded N k τ θ₀.val)
    (No:strictPhysicalBoundaryExcludedAtRank N k τ (phaseFugacity θ₀.val)):
    ∀ᶠθ in 𝓝 θ₀,(principalActiveFinset N k τ θ).card=(principalActiveFinset N k τ θ₀).card:=by
  let A:=PrincipalActivePoint N k τ θ₀
  letI:Fintype A:=@Fintype.ofFinite _ (finite_active_quotient_spectrum N k τ (phaseFugacity θ₀.val))
  obtain ⟨G,G₀,Gc,H⟩:=general_strict_local_active_spectrum hN hk nt θ₀ NR Ch No
  filter_upwards [H] with θ hi
  have E:principalActiveFinset N k τ θ=(univ:Finset A).image (fun a=>G a θ):=by
    ext c
    constructor
    · intro C
      obtain ⟨a,E⟩:=hi.2.2 c C
      exact mem_image.mpr ⟨a,mem_univ _,E⟩
    · intro C
      obtain ⟨a,_,rfl⟩:=mem_image.mp C
      exact hi.2.1 a
  rw [E,card_image_of_injective _ hi.1,card_univ]
  unfold principalActiveFinset
  rw [card_map,card_univ]

theorem strict_general_original_active_sum_continuous
    (g:ℕ)(n:Fin 4→ℤ)(Bn:∑a:Fin 4,n a=2*(1-(g:ℤ)))
    {N k:ℕ}(hN:0<N)(hk:0<k){τ:ℂ}(nt:τ≠0)(θ₀:PrincipalAnglePoint)
    (NR:¬boundedDegreeResonance (phaseFugacity θ₀.val) τ k N)
    (Ch:PrincipalFiniteChiralExcluded N k τ θ₀.val)
    (No:strictPhysicalBoundaryExcludedAtRank N k τ (phaseFugacity θ₀.val)):
    ContinuousAt (fun θ:PrincipalAnglePoint=>originalActiveAllGenusIndex g n Bn N k τ
      (phaseFugacity_nonzero θ.val) (phaseFugacity_balanced θ.property)
      (principalHalfFugacity θ.val)) θ₀:=by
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
  have NoExtra:=general_strict_no_additional_orbit hN hk nt θ₀ NR Ch No G GU
  have H:∀ᶠθ in 𝓝 θ₀,principalActiveFinset N k τ θ=(univ:Finset A).image (fun a=>G a θ):=by
    filter_upwards [eventually_all.mpr GM,NoExtra] with θ M N
    ext c
    constructor
    · intro hc
      obtain ⟨a,e⟩:=N c hc
      exact mem_image.mpr ⟨a,mem_univ _,e⟩
    · intro hc
      obtain ⟨a,_,rfl⟩:=mem_image.mp hc
      exact M a
  have T:Tendsto (fun θ=>∑a:A,principalCoefficientWeight g n N k τ θ (G a θ)) (𝓝 θ₀)
      (𝓝 (∑a:A,principalCoefficientWeight g n N k τ θ₀ a.val)):=
    tendsto_finsetSum univ (fun a _=>GT a)
  have E:∀ᶠθ in 𝓝 θ₀,principalActiveIndex g n N k τ θ=∑a:A,principalCoefficientWeight g n N k τ θ (G a θ):=by
    filter_upwards [H,I] with θ h i
    unfold principalActiveIndex
    rw [h,sum_image (fun a _ b _ e=>i e)]
  have E₀:principalActiveIndex g n N k τ θ₀=∑a:A,principalCoefficientWeight g n N k τ θ₀ a.val:=by
    unfold principalActiveIndex principalActiveFinset
    rw [sum_map]
    rfl
  simp_rw [←principal_active_index_is_original g n Bn N k τ]
  change Tendsto (principalActiveIndex g n N k τ) (𝓝 θ₀) (𝓝 (principalActiveIndex g n N k τ θ₀))
  rw [E₀]
  exact T.congr' (E.mono (fun θ e=>e.symm))

theorem strict_general_genus_one_zero_flux_index_locally_constant
    {N k:ℕ}(hN:0<N)(hk:0<k){τ:ℂ}(nt:τ≠0)(θ₀:PrincipalAnglePoint)
    (NR:¬boundedDegreeResonance (phaseFugacity θ₀.val) τ k N)
    (Ch:PrincipalFiniteChiralExcluded N k τ θ₀.val)
    (No:strictPhysicalBoundaryExcludedAtRank N k τ (phaseFugacity θ₀.val)):
    ∀ᶠθ in 𝓝 θ₀,principalActiveIndex 1 (fun _=>0) N k τ θ=
      principalActiveIndex 1 (fun _=>0) N k τ θ₀:=by
  filter_upwards [strict_general_active_card_locally_constant hN hk nt θ₀ NR Ch No] with θ h
  rw [genus_one_active_orbit_zero_flux_count,genus_one_active_orbit_zero_flux_count,h]

#print axioms strict_general_original_active_sum_continuous
#print axioms strict_general_genus_one_zero_flux_index_locally_constant
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
