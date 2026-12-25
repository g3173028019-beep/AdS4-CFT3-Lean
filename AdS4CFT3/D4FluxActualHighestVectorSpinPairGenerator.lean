import AdS4CFT3.D4FluxActualHighestScalarCoordinateLift
import AdS4CFT3.D4FluxActualVectorSpinContinuousCharge
import AdS4CFT3.D4FluxActualSpinVectorDeckTangency

/-! # Explicit genuine highest-charge transverse pair generator

For any actual highest-Hopf scalar parent f of degree n and two
distinct positive complex planes a,b, put z_b f in vector slot a
and −z_a f in vector slot b, with the actual common fully
occupied Weyl ket. Both raised slot fields are monogenic; their
actual Cartesian tangency vanishes because it is the true null
coordinate contraction z_a z_b f−z_b z_a f. Thus this constructs
a nonzero actual transverse spinor-vector of degree n+1 and total
full Hopf charge n+4, not just a formal count or an assumed state.
Its physical lens selection is then fixed by the true deck phase.
-/
noncomputable section
namespace AdS4CFT3.D4FluxActualHighestVectorSpinPairGenerator
open D4FluxActualHighestScalarCoordinateLift (raisedKet raised_charge)
open D4FluxActualHighestSpinHopfEdge (topKet)
open D4FluxActualPureFockDiracSelection (ketField)
open D4FluxActualScalarChargeCubicDictionary (WeightSupport)
open D4FluxActualVectorSpinContinuousCharge (vectorCharged vector_charge_iff all_deck_iff)
open D4FluxActualSpinVectorSlotCoordinates (readSlots writeSlots readMono writeMono mono_write_formula mono_read_formula mono_read_write read_write)
open D4FluxActualSpinVectorDeckTangency (tangency_null)
open D4FluxActualSpinNullCharacter (toCart)
open D4FluxActualSpinDeckDiracCovariance (lift_agrees)
open D4FluxActualTransverseRankFromScalarFischer (MonoVector values Kernel)
open D4FluxActualOrdinaryRankFromScalarFischer (MS)
open D4FluxActualSpinContinuousSpectrumCharge (totalCharged)
open D4FluxActualNullCoframeTransform (evenAxis plane plane_even weight_even weight)
open D4FluxActualFormCircleCharacter (phase angle deck_phase_iff)
open D4FluxActualSpinVectorSlotCoordinates (physicalVectorSelected spinVectorTurn)
open D4FluxRaritaHopfPolynomialProjection (nullTangent)
open D4FluxRaritaHopfPolynomialDirac (liftSubst lift_injective)
open D4FluxRaritaActualPolynomialOps (P F actual)
open D4FluxRaritaWeylCliffordAlgebra (Axis tangency)
open MvPolynomial
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 130000

def pairSlots {n:ℕ} (f:P) (H:f.IsHomogeneous n) (Q:WeightSupport n f)
    (a b:Fin 4):MonoVector false (n+1):=
  fun i=>(if i=evenAxis a then raisedKet f H Q b else 0)-
    (if i=evenAxis b then raisedKet f H Q a else 0)

def pairNull (f:P) (a b:Fin 4) (i:Axis):F:=
  (if i=evenAxis a then ketField false topKet (X (evenAxis b)*f) else 0)-
    (if i=evenAxis b then ketField false topKet (X (evenAxis a)*f) else 0)

def pairVector {n:ℕ} (f:P) (H:f.IsHomogeneous n) (Q:WeightSupport n f) (a b:Fin 4):
    MonoVector false (n+1):=writeMono false (n+1) (pairSlots f H Q a b)

theorem actual_pair_coordinates {n:ℕ} (f:P) (H:f.IsHomogeneous n) (Q:WeightSupport n f) (a b:Fin 4):
    values false (n+1) (pairVector f H Q a b)=writeSlots (fun i=>toCart (pairNull f a b i)):=by
  rw [pairVector,mono_write_formula]
  apply congrArg writeSlots
  funext i
  change ((if i=evenAxis a then raisedKet f H Q b else 0)-
    (if i=evenAxis b then raisedKet f H Q a else 0):MS false (n+1)).val=_
  rw [Submodule.coe_sub,pairNull,map_sub]
  congr 1
  · by_cases E:i=evenAxis a <;>simp [E,raisedKet,lift_agrees]
  · by_cases E:i=evenAxis b <;>simp [E,raisedKet,lift_agrees]

theorem delta_sum (i:Axis) (f:P):
    (∑j:Axis,X j*(if j=i then f else 0))=X i*f:=by
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ h;simp [h]
  · simp

theorem pair_null_tangent (f:P) (a b:Fin 4):nullTangent (pairNull f a b)=0:=by
  funext c s
  unfold nullTangent pairNull
  simp only [Pi.sub_apply,Finset.sum_sub_distrib,mul_sub]
  by_cases H:c=false∧s=topKet
  · simp only [ketField,if_pos H,ite_apply,Pi.zero_apply,delta_sum]
    ring
  · have E1 (i:Axis):(if i=evenAxis a then ketField false topKet (X (evenAxis b)*f) else 0) c s=0:=by
      by_cases J:i=evenAxis a <;>simp [J,ketField,H]
    have E2 (i:Axis):(if i=evenAxis b then ketField false topKet (X (evenAxis a)*f) else 0) c s=0:=by
      by_cases J:i=evenAxis b <;>simp [J,ketField,H]
    simp only [E1,E2,mul_zero,Finset.sum_const_zero,sub_zero]
    rfl

theorem actual_pair_tangent {n:ℕ} (f:P) (H:f.IsHomogeneous n) (Q:WeightSupport n f) (a b:Fin 4):
    tangency actual (values false (n+1) (pairVector f H Q a b))=0:=by
  rw [actual_pair_coordinates,tangency_null,pair_null_tangent,map_zero]

def actual_pair_kernel {n:ℕ} (f:P) (H:f.IsHomogeneous n) (Q:WeightSupport n f) (a b:Fin 4):
    Kernel false (n+1):=
  ⟨pairVector f H Q a b,Subtype.ext (actual_pair_tangent f H Q a b)⟩

theorem pair_slots_charged {n:ℕ} (f:P) (H:f.IsHomogeneous n) (Q:WeightSupport n f) (a b:Fin 4) (i:Axis):
    totalCharged ((n:ℤ)+4-weight i) (pairSlots f H Q a b i).val:=by
  let u:F:=((if i=evenAxis a then raisedKet f H Q b else 0):MS false (n+1)).val
  let v:F:=((if i=evenAxis b then raisedKet f H Q a else 0):MS false (n+1)).val
  have Hu:totalCharged ((n:ℤ)+4-weight i) u:=by
    dsimp only [u]
    by_cases E:i=evenAxis a
    · rw [if_pos E,E,weight_even,show (n:ℤ)+4-1=(n:ℤ)+3 by ring]
      exact raised_charge f H Q b
    · rw [if_neg E]
      intro t c s
      simp
  have Hv:totalCharged ((n:ℤ)+4-weight i) v:=by
    dsimp only [v]
    by_cases E:i=evenAxis b
    · rw [if_pos E,E,weight_even,show (n:ℤ)+4-1=(n:ℤ)+3 by ring]
      exact raised_charge f H Q a
    · rw [if_neg E]
      intro t c s
      simp
  intro t c s
  change D4FluxActualFormHopfPullback.polyRotate t (u c s-v c s)=_ • (u c s-v c s)
  rw [map_sub,Hu t c s,Hv t c s,smul_sub]

theorem actual_pair_charge {n:ℕ} (f:P) (H:f.IsHomogeneous n) (Q:WeightSupport n f) (a b:Fin 4):
    vectorCharged ((n:ℤ)+4) (values false (n+1) (pairVector f H Q a b)):=by
  apply (vector_charge_iff _ _).mpr
  intro i
  rw [←mono_read_formula,pairVector,mono_read_write]
  exact pair_slots_charged f H Q a b i

theorem raisedKet_nonzero {n:ℕ} (f:P) (H:f.IsHomogeneous n) (Q:WeightSupport n f)
    (a:Fin 4) (N:f≠0):(raisedKet f H Q a).val≠0:=by
  intro E
  change liftSubst (ketField false topKet (X (evenAxis a)*f))=0 at E
  rw [←map_zero liftSubst,lift_injective.eq_iff] at E
  have T:=congrFun (congrFun E false) topKet
  have U:X (evenAxis a)*f=0:=by simpa [ketField] using T
  exact N ((mul_eq_zero.mp U).resolve_left (MvPolynomial.X_ne_zero _))

theorem pairVector_nonzero {n:ℕ} (f:P) (H:f.IsHomogeneous n) (Q:WeightSupport n f)
    (a b:Fin 4) (N:f≠0) (J:a≠b):pairVector f H Q a b≠0:=by
  intro E
  have Z:=congrArg (readMono false (n+1)) E
  rw [pairVector,mono_read_write,map_zero] at Z
  have T:=congrArg (fun u:MonoVector false (n+1)=>(u (evenAxis a)).val) Z
  have U:evenAxis a≠evenAxis b:=by
    intro W
    have R:=congrArg plane W
    rw [plane_even,plane_even] at R
    exact J R
  have W:(raisedKet f H Q b).val=0:=by simpa [pairSlots,U] using T
  exact raisedKet_nonzero f H Q b N W

theorem actual_pair_lens_selection {n:ℕ} (f:P) (H:f.IsHomogeneous n) (Q:WeightSupport n f)
    (a b:Fin 4) (N:f≠0) (J:a≠b) {k:ℕ} (hk:0<k) (m:ℤ):
    physicalVectorSelected k m (values false (n+1) (pairVector f H Q a b))↔
      (k:ℤ)∣(n:ℤ)+4-m:=by
  let w:=values false (n+1) (pairVector f H Q a b)
  have S:physicalVectorSelected k ((n:ℤ)+4) w:=
    (all_deck_iff _ _).mp (actual_pair_charge f H Q a b) k hk
  have NZ:w≠0:=by
    intro E
    apply pairVector_nonzero f H Q a b N J
    funext i
    apply Subtype.ext
    exact congrFun E i
  unfold physicalVectorSelected at S ⊢
  change spinVectorTurn (angle k) w=phase m (angle k) • w ↔_
  rw [S,←deck_phase_iff hk]
  exact ⟨fun E=>smul_left_injective ℂ NZ E,fun E=>by rw [E]⟩

end D4FluxActualHighestVectorSpinPairGenerator
#print axioms AdS4CFT3.D4FluxActualHighestVectorSpinPairGenerator.actual_pair_kernel
#print axioms AdS4CFT3.D4FluxActualHighestVectorSpinPairGenerator.actual_pair_lens_selection
