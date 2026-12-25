import AdS4CFT3.TwistedABJMTwoComponentAnchoredRelativePhase
import AdS4CFT3.TwistedABJMRankFiveAllActiveExclusion
/-! # True generic principal two-component boundaries with two small sides fail

At arbitrary positive rank, suppose the true fully active
finite nonzero boundary consists of two opposite-imbalance
components whose smaller sides both have exactly two labels.
Both larger sides have more than two labels and therefore
contain repeated roots by the actual mixed-product orientation
rigidity. Each repeated anchor sees precisely one zero and
one pole neighbor, exterior links regular. The original
global Cartan product fixes their relative amplitude and
forces a common radius. The genuine repeated-root derivatives
make both anchor CS powers real, contradicting the nonzero
degree chemical phase of the exact anchored ratio. This
generalizes the rank-five mechanism and excludes in particular
the rank-six (4,2)+(2,4) fully active shape. The rank-six
opposite-imbalance shapes with a three-label smaller side
are not excluded by this argument. -/
noncomputable section
open scoped Classical Topology
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Filter Finset Complex
variable {ι:Type*}{F:Filter ι}[NeBot F]

theorem actual_two_small_side_components_impossible
    {N:ℕ}(hN:0<N){θ:Angles}(P:principalAngles θ)(A:integerIndependent θ)
    (Y:ι→Flavors)(x y:ι→Fin N→ℂ)(ξ η:Fin N→ℂ)
    (nx:∀i,ξ i≠0)(nz:∀j,η j≠0)
    (HY:Tendsto Y F (𝓝 (phaseFugacity θ)))
    (NX:∀i,Tendsto (fun t=>x t i) F (𝓝 (ξ i)))
    (NZ:∀j,Tendsto (fun t=>y t j) F (𝓝 (η j)))
    (B:∀ᶠt in F,balanced (Y t)∧∀a,Y t a≠0)
    (W:∀ᶠt in F,Function.Injective (x t)∧Function.Injective (y t))
    (R:∀ᶠt in F,configurationRegular (Y t) (x t) (y t))
    {k r:ℕ}(hk:0<k)(hr:0<r){τ:ℂ}(T:τ^r=1)
    (S:∀ᶠt in F,solutions k τ (Y t) (x t) (y t))
    (Act:∀v:Fin N⊕Fin N,activeChiralVertex (phaseFugacity θ) ξ η v)
    {c d:Component (phaseFugacity θ) ξ η}(ne:c≠d)(All:∀v:Component (phaseFugacity θ) ξ η,v=c∨v=d)
    {δ:ℕ}(hd:0<δ)
    (Uc:(upperComponent (phaseFugacity θ) ξ η c).card=2)
    (Ld:(lowerComponent (phaseFugacity θ) ξ η d).card=2)
    (Lc:(lowerComponent (phaseFugacity θ) ξ η c).card=2+δ)
    (Ud:(upperComponent (phaseFugacity θ) ξ η d).card=2+δ):False:=by
  letI:Nonempty (Fin N):=⟨⟨0,hN⟩⟩
  let Y₀:=phaseFugacity θ
  have ny:=phaseFugacity_nonzero θ
  have nt:τ≠0:=by intro E;rw [E,zero_pow hr.ne'] at T;exact zero_ne_one T
  have ut:‖τ‖=1:=complex_positive_power_norm_one hr (by simpa only [norm_pow,norm_one] using congrArg norm T)
  have Rows:=true_finite_limit_rows k τ Y HY x y ξ η NX NZ S R
  have det:=true_finite_limit_cartan_det k τ Y x y ξ η NX NZ S
  have Z:activeUpper η=univ:=by ext j;simp [activeUpper,nz]
  have total:(∑v:Component (phaseFugacity θ) ξ η,(upperComponent (phaseFugacity θ) ξ η v).card)=N:=by
    rw [upper_component_card,Z,card_univ,Fintype.card_fin]
  have un:({c,d}:Finset (Component (phaseFugacity θ) ξ η))=univ:=by
    apply eq_univ_of_forall
    intro v;simpa using All v
  rw [←un,sum_pair ne,Uc,Ud] at total
  have Hδ:δ<Fintype.card (Fin N):=by rw [Fintype.card_fin];omega
  obtain ⟨i,hi,i',hi',ine,ieq⟩:=generic_two_upper_component_repeated_lower P A nt Rows nx nz Uc
    (by rw [Lc];omega) (fun i _=>Act (.inl i))
  obtain ⟨j,hj,j',hj',jne,jeq⟩:=generic_two_lower_component_repeated_upper P A nt Rows nx nz Ld
    (by rw [Ud];omega) (fun j _=>Act (.inr j))
  have LC:(lowerComponent (phaseFugacity θ) ξ η c).card=(upperComponent (phaseFugacity θ) ξ η c).card+δ:=by rw [Lc,Uc]
  have UD:(upperComponent (phaseFugacity θ) ξ η d).card=(lowerComponent (phaseFugacity θ) ξ η d).card+δ:=by rw [Ud,Ld]
  obtain ⟨e,ed,E⟩:=true_two_component_anchored_relative_power ny nx nz ne All LC UD hi hj det
  have Same:=principal_two_component_anchors_same_radius hk hd (nz j) ut E
  obtain ⟨RX,RZ⟩:=two_component_equal_anchor_radii_all nx nz All hi hj Same
  obtain ⟨u,v,uv,Nu,Du,Re⟩:=active_lower_row_two_upper_component_simple P nt Rows nx nz Uc hi (Act (.inl i))
  obtain ⟨a,b,ab,Na,Da,Rf⟩:=active_upper_row_two_lower_component_simple P nt Rows nx nz Ld hj (Act (.inr j))
  obtain ⟨PD,QD⟩:=actual_finite_repeated_derivatives_every_orientation k τ ny (phaseFugacity_balanced P)
    Y x y ξ η HY NX NZ B W R S
  have LP:=generic_repeated_lower_simple_common_radius_phase P A (nx i) RZ uv Nu Du Re (PD i i' ine ieq)
  have UP:=generic_repeated_upper_simple_common_radius_phase P A (nz j) nx RX ab Na Da Rf (QD j j' jne jeq)
  exact principal_two_component_anchor_real_phase_impossible P A (nz j) hk hr Hδ T ed E LP UP

#print axioms actual_two_small_side_components_impossible
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
