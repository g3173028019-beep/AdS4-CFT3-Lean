import AdS4CFT3.TwistedABJMRankThreeFiveActiveShape
import AdS4CFT3.TwistedABJMRankThreeRepeatedSquareEitherBase
import AdS4CFT3.TwistedABJMRankThreeAllActiveConnected
/-! # All generic rank-three five-active finite chiral limits are impossible
The actual five-active incidence classification gives an oriented
four-flavor square, one repeated exterior label, and the opposite
fully regular exterior row. Same-doublet reorientation preserves
the original moving regular solutions; generic principal chemistry
provides the true unit, balanced, distinct flavor data. Therefore
the actual repeated-row derivative phase contradiction applies
at either gauge node and either base. This excludes the entire
five-active simultaneous Weyl/chiral degeneration at any positive
level and finite-order topological fugacity. Together with the
all-six connected component obstruction it leaves exactly four
active vertices in any generic finite nonzero singular limit. -/
noncomputable section
open scoped Classical Topology
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Filter Finset

theorem generic_oriented_square_flavors_regular
    {θ:Angles}(P:principalAngles θ)(A:integerIndependent θ)(l u:Bool):
    SquareFlavorRegular (orientDoublets (phaseFugacity θ) l u):=by
  let V:=orientDoublets (phaseFugacity θ) l u
  have P':principalAngles (orientDoublets θ l u):=orientDoublets_principal P l u
  have D:=generic_principal_doublets_distinct P A
  have DD:V 0≠V 1∧V 2≠V 3:=by
    unfold V
    cases l<;>cases u<;>simp [orientDoublets,D.1,D.1.symm,D.2,D.2.symm]
  change orientDoublets (phaseFugacity θ) l u 0≠orientDoublets (phaseFugacity θ) l u 1∧
    orientDoublets (phaseFugacity θ) l u 2≠orientDoublets (phaseFugacity θ) l u 3 at DD
  rw [←orientDoublets_phase θ l u] at DD
  rw [←orientDoublets_phase θ l u]
  exact square_flavor_regular_of_principal_distinct P' DD

variable {ι:Type*}{F:Filter ι}[NeBot F]
theorem real_rank_three_five_active_boundary_impossible
    {θ:Angles}(P:principalAngles θ)(A:integerIndependent θ)
    (Y:ι→Flavors)(x y:ι→Fin 3→ℂ)(ξ η:Fin 3→ℂ)
    (nx:∀i,ξ i≠0)(nz:∀j,η j≠0)
    (HY:Tendsto Y F (𝓝 (phaseFugacity θ)))
    (NX:∀i,Tendsto (fun t=>x t i) F (𝓝 (ξ i)))(NZ:∀j,Tendsto (fun t=>y t j) F (𝓝 (η j)))
    (B:∀ᶠt in F,balanced (Y t)∧∀a,Y t a≠0)
    (W:∀ᶠt in F,Function.Injective (x t)∧Function.Injective (y t))
    (R:∀ᶠt in F,configurationRegular (Y t) (x t) (y t))
    {k r:ℕ}(hk:0<k)(hr:0<r){τ:ℂ}(T:τ^r=1)(S:∀ᶠt in F,solutions k τ (Y t) (x t) (y t))
    (singular:∃i j,¬regularEdge (phaseFugacity θ) (ξ i) (η j))
    (C:(chiralActiveSet (phaseFugacity θ) ξ η).card=5):False:=by
  have nt:τ≠0:=by intro E;rw [E,zero_pow (Nat.ne_of_gt hr)] at T;exact zero_ne_one T
  have Rows:=true_finite_limit_rows k τ Y HY x y ξ η NX NZ S R
  obtain ⟨L,e,f,l,u,E,G,pattern,shape⟩:=generic_rank_three_five_active_oriented_shape P A nt Rows nx nz singular C
  let V₀:=orientDoublets (phaseFugacity θ) l u
  let V:ι→Flavors:=fun t=>orientDoublets (Y t) l u
  have Q:SquareFlavorRegular V₀:=generic_oriented_square_flavors_regular P A l u
  have U:∀a,‖V₀ a‖=1:=chemical_unit_orient (fun a=>by
    simp [phaseFugacity,Complex.norm_exp,Complex.mul_re,Complex.mul_im]) l u
  have M:BalancedMonomialOnly V₀:=orientDoublets_balanced_monomial_only
    (generic_principal_balanced_monomial_only P A) l u
  have HV:Tendsto V F (𝓝 V₀):=(orientDoublets_continuous l u).continuousAt.tendsto.comp HY
  have BV:∀ᶠt in F,balanced (V t)∧∀a,V t a≠0:=B.mono (fun t H=>
    ⟨orientDoublets_balanced H.1 l u,orientDoublets_nonzero H.2 l u⟩)
  have RV:∀ᶠt in F,configurationRegular (V t) (x t) (y t):=
    R.mono (fun t H=>(orientDoublets_original_regular (Y t) l u (x t) (y t)).mpr H)
  have SV:∀ᶠt in F,solutions k τ (V t) (x t) (y t):=
    S.mono (fun t H=>(orientDoublets_original_solutions k τ (Y t) l u (x t) (y t)).mpr H)
  have shape':((ξ e=ξ L.x∨ξ e=ξ L.y)∧∀i,regularEdge V₀ (ξ i) (η f))∨
      ((η f=η L.u∨η f=η L.v)∧∀j,regularEdge V₀ (ξ e) (η j)):=by
    simpa only [V₀,orientDoublets_edge_regular] using shape
  exact rank_three_repeated_either_base_impossible Q U M V x y ξ η nx nz HV NX NZ BV W RV hk hr T SV L pattern E G shape'

theorem actual_generic_rank_three_finite_singularity_four_active
    {θ:Angles}(P:principalAngles θ)(A:integerIndependent θ)
    (Y:ι→Flavors)(x y:ι→Fin 3→ℂ)(ξ η:Fin 3→ℂ)
    (nx:∀i,ξ i≠0)(nz:∀j,η j≠0)
    (HY:Tendsto Y F (𝓝 (phaseFugacity θ)))
    (NX:∀i,Tendsto (fun t=>x t i) F (𝓝 (ξ i)))(NZ:∀j,Tendsto (fun t=>y t j) F (𝓝 (η j)))
    (B:∀ᶠt in F,balanced (Y t)∧∀a,Y t a≠0)
    (W:∀ᶠt in F,Function.Injective (x t)∧Function.Injective (y t))
    (R:∀ᶠt in F,configurationRegular (Y t) (x t) (y t))
    {k r:ℕ}(hk:0<k)(hr:0<r){τ:ℂ}(T:τ^r=1)(S:∀ᶠt in F,solutions k τ (Y t) (x t) (y t))
    (singular:∃i j,¬regularEdge (phaseFugacity θ) (ξ i) (η j)):
    (chiralActiveSet (phaseFugacity θ) ξ η).card=4:=by
  have nt:τ≠0:=by intro E;rw [E,zero_pow (Nat.ne_of_gt hr)] at T;exact zero_ne_one T
  have Rows:=true_finite_limit_rows k τ Y HY x y ξ η NX NZ S R
  obtain ⟨Q⟩:=generic_rank_three_actual_chiral_square P A nt Rows nx nz singular
  have L:=card_le_card Q.vertices_active
  rw [Q.vertices_card] at L
  have U:(chiralActiveSet (phaseFugacity θ) ξ η).card≤6:=by
    simpa using card_le_univ (chiralActiveSet (phaseFugacity θ) ξ η)
  by_contra C
  have V:(chiralActiveSet (phaseFugacity θ) ξ η).card=5∨
      (chiralActiveSet (phaseFugacity θ) ξ η).card=6:=by omega
  rcases V with V|V
  · exact real_rank_three_five_active_boundary_impossible P A Y x y ξ η nx nz HY NX NZ B W R hk hr T S singular V
  · have det:(∏i:Fin 3,ξ i)^k=τ^3*(∏j:Fin 3,η j)^k:=by
      simpa using true_finite_limit_cartan_det k τ Y x y ξ η NX NZ S
    exact generic_rank_three_all_active_impossible P A hk hr T Rows nx nz det singular V

#print axioms real_rank_three_five_active_boundary_impossible
#print axioms actual_generic_rank_three_finite_singularity_four_active
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
