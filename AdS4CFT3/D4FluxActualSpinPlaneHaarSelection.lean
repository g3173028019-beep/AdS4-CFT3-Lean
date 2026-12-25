import AdS4CFT3.D4FluxActualSpinPlaneCoefficientAction
import AdS4CFT3.D4FluxActualSpinHopfReflectionHaar
import AdS4CFT3.D4FluxActualScalarCubicHopfSelection

/-! # True four-plane angular orthogonality of actual Weyl fields

Act by the real single-plane sphere rotation, with the actual
Fock spin half-angle phase. Both operations preserve the true
Haar Hermitian form, as does their product. Unequal independent
Cartan weights are therefore genuinely orthogonal in the
geometric angular Hilbert space even if their total Hopf sums
agree, giving the sharper selection rule than diagonal lens
charge alone. No interaction/OPE normalization is asserted.
-/
noncomputable section
namespace AdS4CFT3.D4FluxActualSpinPlaneHaarSelection
open D4FluxActualFockPlaneWeights (spinPlaneWeight2)
open D4FluxActualFockPlaneSpinTurn (halfPhase spinPlaneTurn true_spin_plane_turn)
open D4FluxActualSpinPlaneCoefficientAction (planeAction exact_plane_character halfPhase_as_phase halfPhase_add halfPhase_distinguishes)
open D4FluxActualSpinPlanePolynomialCharge (PlaneCharged TorusCharged)
open D4FluxActualScalarPlaneRotation (planePoly planePoint plane_poly_pull)
open D4FluxActualNullCoframeTransform (evenAxis oddAxis)
open D4FluxActualSpinNullCharacter (toNull)
open D4FluxActualScalarCubicHopfSelection (phase_star)
open D4FluxActualFormCircleCharacter (phase phase_zero_charge)
open D4FluxActualRealScalarSpinGradientNorm (Field fieldPair)
open D4FluxActualScalarSpinNormIntertwiner (evaluated)
open D4FluxRealSphereRotationalGreen (pull pair rotation_pair)
open D4FluxActualHaarAmbientGradientEnergy (pairing_smul_left pairing_smul_right)
open D4FluxActualOrdinaryHaarRankFromFischer (continuousHaar)
open D4FluxActualHolomorphicFockPhysicalFischer (continuousHaar_pair)
open D4FluxRealSpherePolynomialDensity (evalPoly)
open D4FluxRaritaActualPolynomialOps (F)
open D4FluxEightCliffordChiralRealization (Ket)
open scoped InnerProductSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 120000

def planeFieldTurn (b:Bool) (a:Fin 4) (t:ℝ) (v:Field):Field:=
  fun s=>halfPhase (spinPlaneWeight2 b s a) t • pull (evenAxis a) (oddAxis a) t (v s)

theorem actual_field_turn_eval (b:Bool) (a:Fin 4) (t:ℝ) (f:F):
    evaluated b (planeAction a t f)=planeFieldTurn b a t (evaluated b f):=by
  funext s
  unfold planeAction planeFieldTurn evaluated
  rw [map_smul,plane_poly_pull]

theorem halfPhase_star (q:ℤ) (t:ℝ):star (halfPhase q t)=halfPhase (-q) t:=by
  simp only [halfPhase_as_phase]
  exact phase_star q (t/2)
theorem halfPhase_norm (q:ℤ) (t:ℝ):star (halfPhase q t)*halfPhase q t=1:=by
  rw [halfPhase_star,←halfPhase_add,neg_add_cancel,halfPhase_as_phase,phase_zero_charge]

theorem actual_plane_unitary (b:Bool) (a:Fin 4) (t:ℝ) (u v:Field):
    fieldPair (planeFieldTurn b a t u) (planeFieldTurn b a t v)=fieldPair u v:=by
  unfold fieldPair planeFieldTurn
  apply Finset.sum_congr rfl
  intro s _
  rw [pairing_smul_left,pairing_smul_right,←mul_assoc,halfPhase_norm,one_mul,rotation_pair]

theorem eval_scaled (b:Bool) (q:ℂ) (f:F):evaluated b (q • f)=q • evaluated b f:=by
  funext s
  exact map_smul evalPoly q (f b s)

theorem fieldPair_scale (x y:ℂ) (u v:Field):
    fieldPair (x • u) (y • v)=star x*y*fieldPair u v:=by
  unfold fieldPair
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s _
  rw [Pi.smul_apply,Pi.smul_apply,pairing_smul_left,pairing_smul_right,←mul_assoc]

theorem unequal_true_plane_orthogonal {b:Bool} {a:Fin 4} {q r:ℤ} {f g:F}
    (H:PlaneCharged a q (toNull f)) (K:PlaneCharged a r (toNull g)) (N:q≠r):
    fieldPair (evaluated b f) (evaluated b g)=0:=by
  by_contra E
  apply N
  have P:∀t:ℝ,halfPhase (-q+r) t=halfPhase 0 t:=by
    intro t
    have U:=actual_plane_unitary b a t (evaluated b f) (evaluated b g)
    rw [←actual_field_turn_eval,←actual_field_turn_eval,
      (exact_plane_character a q f).mp H t,(exact_plane_character a r g).mp K t,
      eval_scaled,eval_scaled,fieldPair_scale,halfPhase_star,←halfPhase_add] at U
    apply mul_right_cancel₀ E
    simpa [halfPhase_as_phase,phase_zero_charge] using U
  have Z:=halfPhase_distinguishes _ _ P
  omega

theorem true_torus_Haar_orthogonal {b:Bool} {q r:Fin 4→ℤ} {f g:F}
    (H:TorusCharged q (toNull f)) (K:TorusCharged r (toNull g)) (N:q≠r):
    inner ℂ (continuousHaar (evaluated b f)) (continuousHaar (evaluated b g))=0:=by
  classical
  have A:∃a:Fin 4,q a≠r a:=by
    by_contra no
    push_neg at no
    exact N (funext no)
  rcases A with ⟨a,E⟩
  rw [continuousHaar_pair]
  exact unequal_true_plane_orthogonal (H a) (K a) E

end D4FluxActualSpinPlaneHaarSelection
#print axioms AdS4CFT3.D4FluxActualSpinPlaneHaarSelection.actual_plane_unitary
#print axioms AdS4CFT3.D4FluxActualSpinPlaneHaarSelection.true_torus_Haar_orthogonal
