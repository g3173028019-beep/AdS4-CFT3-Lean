import AdS4CFT3.D4FluxActualSpinVectorSlotCoordinates
import AdS4CFT3.D4FluxActualOrdinaryHaarRankFromFischer
import AdS4CFT3.D4FluxActualSpinDeckFieldAction

/-! # Actual normal-transformed transverse spinor-vector deck selection

Normal multiplication of the true ambient vector-spinor
on the unit sphere is the evaluated polynomial slash on each
vector component. The physical null vector slot read commutes
with the true Cartesian Clifford operations, because its
constant coframe coefficients are scalars. Thus the same
geometric vector deck character is selected before and after
the actual normal multiplication. The converse uses true
monogenicity and D slash=(8+2p)id on each actual component.
-/
noncomputable section
namespace AdS4CFT3.D4FluxActualSpinVectorNormalDeck
open D4FluxActualSpinVectorSlotCoordinates (readSlots physicalVectorSelected vector_selected_iff spinVectorTurn)
open D4FluxActualSpinDeckDiracCovariance (slash_physical dirac_physical)
open D4FluxActualSpinHarmonicDeckRank (selectedField selected_smul)
open D4FluxActualOrdinaryRankFromScalarFischer (MS MS_mem)
open D4FluxActualTransverseRankFromScalarFischer (MonoVector values)
open D4FluxActualSpinVectorSlotCoordinates (mono_read_formula readMono)
open D4FluxActualScalarSpinNormIntertwiner (evaluated)
open D4FluxActualOrdinaryHaarRankFromFischer (slash_evaluation)
open D4FluxActualRealScalarSpinGradientNorm (Field normalLift)
open D4FluxActualFermionCentralCharacter (fockWeight)
open D4FluxActualFormCircleCharacter (phase)
open D4FluxActualFormHopfPullback (hopf polyRotate_eval)
open D4FluxActualTensorHighestHopfCharacter (vTurn rotEntry)
open D4FluxRaritaWeylCliffordAlgebra (Axis D slash)
open D4FluxRaritaActualPolynomialOps (F actual)
open D4FluxRaritaPolynomialGrades (slash_mono)
open D4FluxRaritaHomogeneousSphereRestriction (Sphere complexify)
open D4FluxRealSpherePolynomialDensity (evalPoly eval_apply)
open D4FluxEightCliffordChiralRealization (Ket)
open MvPolynomial
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 130000

theorem read_slash (w:Axis→F) (i:Axis):
    readSlots (fun a=>slash actual (w a)) i=slash actual (readSlots w i):=by
  simp only [readSlots,map_sum,map_smul]

theorem normal_character_iff (b:Bool) (p k:ℕ) (hk:0<k) (m:ℤ) (w:MonoVector b p):
    physicalVectorSelected k m (fun i=>slash actual (values b p w i))↔
      physicalVectorSelected k m (values b p w):=by
  rw [vector_selected_iff,vector_selected_iff]
  constructor
  · intro H i
    have E:=H i
    rw [read_slash] at E
    have U:=dirac_physical hk E
    have Q:readSlots (values b p w) i∈MS b p:=by
      rw [←mono_read_formula]
      exact (readMono b p w i).2
    have M:=(MS_mem b p _).mp Q
    rw [slash_mono actual M.1] at U
    have Z:=selected_smul U (8+2*(p:ℂ))⁻¹
    have NZ:(8+2*(p:ℂ))≠0:=by exact_mod_cast (by omega:8+2*p≠0)
    rw [smul_smul,inv_mul_cancel₀ NZ,one_smul] at Z
    exact Z
  · intro H i
    rw [read_slash]
    exact slash_physical hk (H i)

theorem actual_normal_evaluation (b:Bool) (w:Axis→F):
    (fun i=>normalLift b (evaluated (!b) (w i)))=
      fun i=>evaluated b (slash actual (w i)):=by
  funext i
  exact (slash_evaluation b (w i)).symm

/-- Genuine sphere field vector turn combines the measured scalar Hopf
homeomorphism and the actual real ambient vector rotation with Fock lift. -/
def vectorFieldTurn (b:Bool) (t:ℝ) (v:Axis→Field) (i:Axis) (n:Sphere) (s:Ket):ℂ:=
  phase (fockWeight b s) t*∑a:Axis,rotEntry t i a*v a s (hopf t n)

theorem physical_turn_evaluation (b:Bool) (t:ℝ) (w:Axis→F) (i:Axis) (n:Sphere) (s:Ket):
    evaluated b (spinVectorTurn t w i) s n=
      vectorFieldTurn b t (fun a=>evaluated b (w a)) i n s:=by
  unfold evaluated spinVectorTurn vectorFieldTurn vTurn
  rw [map_smul,ContinuousMap.smul_apply,smul_eq_mul,map_sum,ContinuousMap.sum_apply]
  simp only [map_mul,ContinuousMap.mul_apply,eval_apply,eval_C,polyRotate_eval]

end D4FluxActualSpinVectorNormalDeck
#print axioms AdS4CFT3.D4FluxActualSpinVectorNormalDeck.normal_character_iff
#print axioms AdS4CFT3.D4FluxActualSpinVectorNormalDeck.physical_turn_evaluation
