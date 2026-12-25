import AdS4CFT3.TwistedABJMRankFiveAnchoredRelativePhase
import AdS4CFT3.TwistedABJMRankFiveRepeatedAnchorChoice
import AdS4CFT3.TwistedABJMGenericSimpleChiralRepeatedPhases
/-! # True generic principal rank-five completely active boundary exclusion

At finite nonzero limits of genuine regular, Weyl-distinct
moving ABJM Bethe solutions, all-active rank five has exactly
two components with counts (3,2) and (2,3). The opposite
imbalances force repeated roots on both larger sides.
Global Cartan fixes the relative amplitude of these actual
repeated anchors through a degree-four divisor monomial;
unit physical chemistry and finite-order τ imply their common
radius, hence the common radius of every label. The genuine
repeated-root polynomial derivatives and their exterior links
then make the anchor CS powers real. Their phases contradict
generic monomial rigidity. This excludes all fully active
rank-five finite nonzero boundaries on this principal generic
domain, without a limiting Weyl assumption or comparable
collision-rate hypothesis. Partially active boundaries and
larger rank remain open. -/
noncomputable section
open scoped Classical Topology
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Filter Finset Complex
variable {J:Type*}[Fintype J][DecidableEq J][Nonempty J]

theorem two_component_equal_anchor_radii_all
    {θ:Angles}{ξ η:J→ℂ}(nx:∀i,ξ i≠0)(nz:∀j,η j≠0)
    {c d:Component (phaseFugacity θ) ξ η}
    (H:∀v:Component (phaseFugacity θ) ξ η,v=c∨v=d)
    {i j:J}(hi:i∈lowerComponent (phaseFugacity θ) ξ η c)
    (hj:j∈upperComponent (phaseFugacity θ) ξ η d)(E:‖ξ i‖=‖η j‖):
    (∀a,‖ξ a‖=‖η j‖)∧∀b,‖η b‖=‖ξ i‖:=by
  let Y:=phaseFugacity θ
  have C:=principal_component_lower_norm θ ξ η hi
  have D:=principal_component_upper_norm θ ξ η hj
  constructor
  · intro a
    rcases H (component Y ξ η (.inl a)) with A|A
    · have M:=principal_component_lower_norm θ ξ η ((component_mem_lower_iff nx).mpr A)
      exact M.trans (C.symm.trans E)
    · have M:=principal_component_lower_norm θ ξ η ((component_mem_lower_iff nx).mpr A)
      exact M.trans D.symm
  · intro b
    rcases H (component Y ξ η (.inr b)) with A|A
    · have M:=principal_component_upper_norm θ ξ η ((component_mem_upper_iff nz).mpr A)
      exact M.trans C.symm
    · have M:=principal_component_upper_norm θ ξ η ((component_mem_upper_iff nz).mpr A)
      exact M.trans (D.symm.trans E.symm)

variable {ι:Type*}{F:Filter ι}[NeBot F]
theorem actual_generic_rank_five_all_active_finite_limit_impossible
    {θ:Angles}(P:principalAngles θ)(A:integerIndependent θ)
    (Y:ι→Flavors)(x y:ι→Fin 5→ℂ)(ξ η:Fin 5→ℂ)
    (nx:∀i,ξ i≠0)(nz:∀j,η j≠0)
    (HY:Tendsto Y F (𝓝 (phaseFugacity θ)))
    (NX:∀i,Tendsto (fun t=>x t i) F (𝓝 (ξ i)))
    (NZ:∀j,Tendsto (fun t=>y t j) F (𝓝 (η j)))
    (B:∀ᶠt in F,balanced (Y t)∧∀a,Y t a≠0)
    (W:∀ᶠt in F,Function.Injective (x t)∧Function.Injective (y t))
    (R:∀ᶠt in F,configurationRegular (Y t) (x t) (y t))
    {k r:ℕ}(hk:0<k)(hr:0<r){τ:ℂ}(T:τ^r=1)
    (S:∀ᶠt in F,solutions k τ (Y t) (x t) (y t))
    (Act:∀v:Fin 5⊕Fin 5,activeChiralVertex (phaseFugacity θ) ξ η v):False:=by
  have ny:=phaseFugacity_nonzero θ
  have nt:τ≠0:=by intro E;rw [E,zero_pow hr.ne'] at T;exact zero_ne_one T
  have ut:‖τ‖=1:=complex_positive_power_norm_one hr (by simpa only [norm_pow,norm_one] using congrArg norm T)
  have Rows:=true_finite_limit_rows k τ Y HY x y ξ η NX NZ S R
  have det:=true_finite_limit_cartan_det k τ Y x y ξ η NX NZ S
  have NR:=generic_principal_finite_order_box_nonresonance P A hk hr T (Fintype.card (Fin 5))
  obtain ⟨c,d,ne,All,Lc,Uc,Ld,Ud⟩:=actual_rank_five_all_active_component_shape P nt Rows nx nz Act det NR (by decide)
  obtain ⟨i,hi,i',hi',ine,ieq⟩:=generic_two_upper_component_repeated_lower P A nt Rows nx nz Uc
    (by rw [Lc]; decide) (fun i _=>Act (.inl i))
  obtain ⟨j,hj,j',hj',jne,jeq⟩:=generic_two_lower_component_repeated_upper P A nt Rows nx nz Ld
    (by rw [Ud]; decide) (fun j _=>Act (.inr j))
  obtain ⟨e,ed,E⟩:=rank_five_relative_anchored_power ny nx nz ne All Lc Uc Ld Ud (by decide) hi hj det
  have Same:=principal_rank_five_anchored_same_radius hk (nz j) ut E
  obtain ⟨RX,RZ⟩:=two_component_equal_anchor_radii_all nx nz All hi hj Same
  obtain ⟨u,v,uv,Nu,Du,Re⟩:=active_lower_row_two_upper_component_simple P nt Rows nx nz Uc hi (Act (.inl i))
  obtain ⟨a,b,ab,Na,Da,Rf⟩:=active_upper_row_two_lower_component_simple P nt Rows nx nz Ld hj (Act (.inr j))
  obtain ⟨PD,QD⟩:=actual_finite_repeated_derivatives_every_orientation k τ ny (phaseFugacity_balanced P)
    Y x y ξ η HY NX NZ B W R S
  have LP:=generic_repeated_lower_simple_common_radius_phase P A (nx i) RZ uv Nu Du Re (PD i i' ine ieq)
  have UP:=generic_repeated_upper_simple_common_radius_phase P A (nz j) nx RX ab Na Da Rf (QD j j' jne jeq)
  exact rank_five_anchored_real_phases_impossible P A (nz j) hk hr T ed E LP UP

#print axioms actual_generic_rank_five_all_active_finite_limit_impossible
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
