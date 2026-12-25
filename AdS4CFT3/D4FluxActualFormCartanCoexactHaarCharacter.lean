import AdS4CFT3.D4FluxActualFormCartanHaarPlaneAction
import AdS4CFT3.D4FluxActualCoexactFormLayers

/-! # Exact physical coexact Haar Cartan character iff

For an original genuine joint closed/coclosed source,
its true radial construction on the real sphere is
faithful. The independent plane Haar rotations
intertwine this actual form and original radial
contraction. Thus carrying the full Cartan rotation
character on the actual geometric Haar three-/p-form
field is equivalent to its original source lying in
the true four-generator joint character space.
-/ 
noncomputable section
namespace AdS4CFT3.D4FluxActualFormCartanCoexactHaarCharacter
open D4FluxActualFormCartanHaarPlaneAction (planeHaarTurn actual_planeTurn_restrict actual_Cartan_Haar_character)
open D4FluxActualFormCartanPlaneCharacter (genuine_full_form_Cartan_iff true_form_plane_commute actual_plane_form_d)
open D4FluxActualFormCartanPlanePullback (planeFormPullback)
open D4FluxActualFormCartanGenerator (formCartan true_form_cartan_map plane_radial plane_euler plane_degree)
open D4FluxActualCoexactFormLayers (Source sourceRep sourceRep_apply radial_source source_inverse weight weight_ne)
open D4FluxAmbientTangentialHarmonicFormLift (tangent_mem)
open D4FluxActualHaarFormHilbertRestriction (restrict restrict_injective_hom)
open D4FluxActualFormCircleCharacter (phase)
open D4FluxActualAmbientExteriorForms (Form actual)
open D4FluxAmbientFormOscillator (radial exterior euler degree)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 120000

theorem coexact_Haar_full_Cartan_iff (n p:ℕ) (q:Fin 4→ℤ) (T:Source n p):
    T.val∈formCartan q↔∀a:Fin 4,∀t:ℝ,planeHaarTurn p a t (sourceRep n p T)=phase (q a) t • sourceRep n p T:=by
  have D:=((tangent_mem actual _ _ _).mp (radial_source T.2)).1.1
  constructor
  · intro Q a t
    rw [sourceRep_apply]
    exact actual_Cartan_Haar_character p q D.2 (true_form_cartan_map plane_radial Q) a t
  · intro Q
    have R:radial actual T.val∈formCartan q:=by
      apply (genuine_full_form_Cartan_iff _ _).mpr
      intro a t
      have E:=Q a t
      rw [sourceRep_apply,actual_planeTurn_restrict p a t D.2,←map_smul] at E
      have A:euler actual (planeFormPullback a t (radial actual T.val))=((n+1:ℕ):ℂ) • planeFormPullback a t (radial actual T.val):=by
        rw [←true_form_plane_commute a t _ plane_euler,D.1,map_smul]
      have B:degree actual (planeFormPullback a t (radial actual T.val))=(p:ℂ) • planeFormPullback a t (radial actual T.val):=by
        rw [←true_form_plane_commute a t _ plane_degree,D.2,map_smul]
      have C:euler actual (phase (q a) t • radial actual T.val)=((n+1:ℕ):ℂ) • (phase (q a) t • radial actual T.val):=by
        rw [map_smul,D.1,smul_comm]
      have W:degree actual (phase (q a) t • radial actual T.val)=(p:ℂ) • (phase (q a) t • radial actual T.val):=by
        rw [map_smul,D.2,smul_comm]
      exact restrict_injective_hom (n+1) p A C B W E
    apply (genuine_full_form_Cartan_iff _ _).mpr
    intro a t
    have E:=congrArg (exterior actual) ((genuine_full_form_Cartan_iff _ _).mp R a t)
    rw [←actual_plane_form_d,source_inverse T.2,map_smul,map_smul,source_inverse T.2,smul_comm (phase (q a) t)] at E
    exact (smul_right_injective Form (weight_ne n p)) E

end D4FluxActualFormCartanCoexactHaarCharacter
#print axioms AdS4CFT3.D4FluxActualFormCartanCoexactHaarCharacter.coexact_Haar_full_Cartan_iff
