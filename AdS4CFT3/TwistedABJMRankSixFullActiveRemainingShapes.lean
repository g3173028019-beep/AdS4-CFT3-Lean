import AdS4CFT3.TwistedABJMTwoSmallSideComponentsExclusion
/-! # True rank-six completely active finite boundaries: exact remaining shapes

Finite-box Cartan nonresonance and the all-active component
budget allow exactly two components at rank six. Their opposite
imbalance δ is positive, and since both smaller sides each
have at least two labels, δ is at most two. The shape with
δ=2 has counts (4,2)+(2,4), excluded by the actual repeated
simple-pair phase mechanism. Thus only the shapes
(3,2)+(3,4) or (4,3)+(2,3) can remain in a true generic
principal rank-six completely active finite limit. No
assertion is made that either remaining branch exists. -/
noncomputable section
open scoped Classical Topology
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Filter Finset
variable {J:Type*}[Fintype J][DecidableEq J][Nonempty J]

theorem two_component_imbalance_totals
    {Y:Flavors}{ξ η:J→ℂ}(nx:∀i,ξ i≠0)(nz:∀j,η j≠0)
    {c d:Component Y ξ η}(ne:c≠d)(All:∀v:Component Y ξ η,v=c∨v=d)
    (L:(upperComponent Y ξ η c).card<(lowerComponent Y ξ η c).card)
    (U:(lowerComponent Y ξ η d).card<(upperComponent Y ξ η d).card):
    ∃δ:ℕ,0<δ∧
      (lowerComponent Y ξ η c).card=(upperComponent Y ξ η c).card+δ∧
      (upperComponent Y ξ η d).card=(lowerComponent Y ξ η d).card+δ∧
      (upperComponent Y ξ η c).card+(lowerComponent Y ξ η d).card+δ=Fintype.card J:=by
  have X:activeLower ξ=univ:=by ext i;simp [activeLower,nx]
  have Z:activeUpper η=univ:=by ext i;simp [activeUpper,nz]
  have LS:(∑v:Component Y ξ η,(lowerComponent Y ξ η v).card)=Fintype.card J:=by
    rw [lower_component_card,X,card_univ]
  have US:(∑v:Component Y ξ η,(upperComponent Y ξ η v).card)=Fintype.card J:=by
    rw [upper_component_card,Z,card_univ]
  have un:({c,d}:Finset (Component Y ξ η))=univ:=by
    apply eq_univ_of_forall
    intro v;simpa using All v
  rw [←un,sum_pair ne] at LS US
  let δ:=(lowerComponent Y ξ η c).card-(upperComponent Y ξ η c).card
  refine ⟨δ,?_,?_,?_,?_⟩ <;>dsimp [δ] <;>omega

variable {ι:Type*}{F:Filter ι}[NeBot F]
theorem actual_generic_rank_six_all_active_remaining_shapes
    {θ:Angles}(P:principalAngles θ)(A:integerIndependent θ)
    (Y:ι→Flavors)(x y:ι→Fin 6→ℂ)(ξ η:Fin 6→ℂ)
    (nx:∀i,ξ i≠0)(nz:∀j,η j≠0)
    (HY:Tendsto Y F (𝓝 (phaseFugacity θ)))
    (NX:∀i,Tendsto (fun t=>x t i) F (𝓝 (ξ i)))
    (NZ:∀j,Tendsto (fun t=>y t j) F (𝓝 (η j)))
    (B:∀ᶠt in F,balanced (Y t)∧∀a,Y t a≠0)
    (W:∀ᶠt in F,Function.Injective (x t)∧Function.Injective (y t))
    (R:∀ᶠt in F,configurationRegular (Y t) (x t) (y t))
    {k r:ℕ}(hk:0<k)(hr:0<r){τ:ℂ}(T:τ^r=1)
    (S:∀ᶠt in F,solutions k τ (Y t) (x t) (y t))
    (Act:∀v:Fin 6⊕Fin 6,activeChiralVertex (phaseFugacity θ) ξ η v):
    let Y₀:=phaseFugacity θ
    ∃c d:Component Y₀ ξ η,c≠d∧(∀v:Component Y₀ ξ η,v=c∨v=d)∧
    (((lowerComponent Y₀ ξ η c).card=3∧(upperComponent Y₀ ξ η c).card=2∧
      (lowerComponent Y₀ ξ η d).card=3∧(upperComponent Y₀ ξ η d).card=4)∨
     ((lowerComponent Y₀ ξ η c).card=4∧(upperComponent Y₀ ξ η c).card=3∧
      (lowerComponent Y₀ ξ η d).card=2∧(upperComponent Y₀ ξ η d).card=3)):=by
  dsimp only
  let Y₀:=phaseFugacity θ
  have nt:τ≠0:=by intro E;rw [E,zero_pow hr.ne'] at T;exact zero_ne_one T
  have Rows:=true_finite_limit_rows k τ Y HY x y ξ η NX NZ S R
  have det:=true_finite_limit_cartan_det k τ Y x y ξ η NX NZ S
  have NR:=generic_principal_finite_order_box_nonresonance P A hk hr T (Fintype.card (Fin 6))
  have C:=all_active_nonresonant_component_rank_budget P nt Rows nx nz Act det NR
  have CN:Fintype.card (Component (phaseFugacity θ) ξ η)=2:=by
    rw [Fintype.card_fin] at C;omega
  obtain ⟨⟨c,L⟩,⟨d,U⟩⟩:=finite_nonresonant_opposite_component_imbalances (phaseFugacity_nonzero θ) nx nz det NR
  have ne:c≠d:=by intro E;rw [E] at L;omega
  have un:({c,d}:Finset (Component (phaseFugacity θ) ξ η))=univ:=by
    apply eq_of_subset_of_card_le (subset_univ _)
    rw [card_univ,card_pair ne,CN]
  have All:∀v:Component (phaseFugacity θ) ξ η,v=c∨v=d:=by
    intro v
    have H:v∈({c,d}:Finset (Component (phaseFugacity θ) ξ η)):=by rw [un];simp
    simpa using H
  obtain ⟨δ,dp,Lc,Ud,total⟩:=two_component_imbalance_totals nx nz ne All L U
  have Lmin:=all_active_components_minimum_rank P nt Rows nx nz Act c
  have Umin:=all_active_components_minimum_rank P nt Rows nx nz Act d
  rw [Fintype.card_fin] at total
  have D:δ=1:=by
    by_contra E
    have D2:δ=2:=by omega
    have Ul:(upperComponent (phaseFugacity θ) ξ η c).card=2:=by omega
    have Ll:(lowerComponent (phaseFugacity θ) ξ η d).card=2:=by omega
    have LC:(lowerComponent (phaseFugacity θ) ξ η c).card=2+δ:=by rw [Lc,Ul]
    have UD:(upperComponent (phaseFugacity θ) ξ η d).card=2+δ:=by rw [Ud,Ll]
    exact actual_two_small_side_components_impossible (by decide) P A Y x y ξ η nx nz HY NX NZ B W R hk hr T S Act ne All dp Ul Ll LC UD
  refine ⟨c,d,ne,All,?_⟩
  by_cases H:(upperComponent (phaseFugacity θ) ξ η c).card=2
  · left;exact ⟨by omega,H,by omega,by omega⟩
  · right;exact ⟨by omega,by omega,by omega,by omega⟩

#print axioms two_component_imbalance_totals
#print axioms actual_generic_rank_six_all_active_remaining_shapes
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
