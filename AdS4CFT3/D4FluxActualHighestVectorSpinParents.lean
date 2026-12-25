import AdS4CFT3.D4FluxActualHighestVectorSpinPairGenerator
import AdS4CFT3.D4FluxActualPureHopfPolynomialExpansion

/-! # Every true maximal vector-spinor has only four scalar parents

The actual full coefficient charge bound for a degree-n ordinary
spinor is n+2. At total vector-spinor charge n+3, negative complex
vector slots would require n+4 and therefore vanish. Each positive
slot is the previously proved maximal ordinary spinor edge and
hence has exactly one scalar highest-Hopf parent and the full
occupied Weyl ket. Reading the actual physical coframe gives these
four scalar parents, without any assumed highest transverse
multiplicity. Their tangency constraint is literally the exact
four positive-coordinate polynomial sum.
-/
noncomputable section
namespace AdS4CFT3.D4FluxActualHighestVectorSpinParents
open D4FluxActualHighestSpinHopfEdge (topKet highest_null_factorization polynomial_upper fock_upper)
open D4FluxActualPureFockDiracSelection (ketField)
open D4FluxActualSpinContinuousSpectrumCharge (totalCharged coefficient_character)
open D4FluxActualVectorSpinContinuousCharge (vectorCharged vector_charge_iff)
open D4FluxActualSpinVectorSlotCoordinates (readSlots writeSlots readMono mono_read_formula write_read)
open D4FluxActualSpinVectorDeckTangency (tangency_null)
open D4FluxActualTransverseRankFromScalarFischer (MonoVector values Kernel)
open D4FluxActualOrdinaryRankFromScalarFischer (MS MS_mem)
open D4FluxActualSpinNullCharacter (toNull toCart cart_null null_cart)
open D4FluxActualSpinDeckProjection (toNull_hom)
open D4FluxActualScalarChargeCubicDictionary (WeightSupport)
open D4FluxActualNullCoframeTransform (weight positive evenAxis oddAxis plane positive_even positive_odd plane_even axis_cases weight_even)
open D4FluxActualScalarNullBidegreeCount (eo)
open D4FluxActualFermionCentralCharacter (character fockWeight)
open D4FluxRaritaActualEulerHomogeneity (actual_hom_iff)
open D4FluxRaritaActualPolynomialOps (P F actual)
open D4FluxRaritaWeylCliffordAlgebra (Axis tangency)
open D4FluxRaritaPolynomialGrades (hom)
open D4FluxRaritaHopfPolynomialProjection (nullTangent)
open D4FluxEightCliffordChiralRealization (Ket)
open MvPolynomial
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 130000

theorem excess_ordinary_charge_zero {n:ℕ} {q:ℤ} {f:F}
    (H:hom actual (n:ℂ) f) (Q:totalCharged q f) (h:(n:ℤ)+2<q):f=0:=by
  have N:=toNull_hom H
  have C:= (coefficient_character _ _).mp Q
  have Z:toNull f=0:=by
    funext b s
    apply MvPolynomial.ext
    intro e
    change (toNull f b s).coeff e=0
    by_contra T
    have E:e.degree=n:=by
      rw [Finsupp.degree_eq_weight_one]
      exact (actual_hom_iff _ _).mp N b s T
    have W:=polynomial_upper e
    have R:=fock_upper b s
    have S:=C b s e T
    unfold character at S
    rw [E] at W
    omega
  rw [←cart_null f,Z,map_zero]

def readParent (n:ℕ) (w:MonoVector false n) (a:Fin 4):P:=
  toNull (readSlots (values false n w) (evenAxis a)) false topKet

theorem actual_read_hom (n:ℕ) (w:MonoVector false n) (i:Axis):
    hom actual (n:ℂ) (readSlots (values false n w) i):=by
  rw [←mono_read_formula]
  exact ((MS_mem false n _).mp (readMono false n w i).2).1.1

theorem parent_properties (n:ℕ) (w:MonoVector false n)
    (Q:vectorCharged ((n:ℤ)+3) (values false n w)) (a:Fin 4):
    (readParent n w a).IsHomogeneous n∧WeightSupport n (readParent n w a):=by
  have H:=toNull_hom (actual_read_hom n w (evenAxis a))
  have C:=(vector_charge_iff _ _).mp Q (evenAxis a)
  rw [weight_even,show (n:ℤ)+3-1=(n:ℤ)+2 by ring] at C
  have E:=highest_null_factorization H ((coefficient_character _ _).mp C)
  exact ⟨(actual_hom_iff _ _).mp H false topKet,E.2⟩

def parentSlots (n:ℕ) (w:MonoVector false n) (i:Axis):F:=
  if positive i then ketField false topKet (readParent n w (plane i)) else 0

theorem exact_parent_slots (n:ℕ) (w:MonoVector false n)
    (Q:vectorCharged ((n:ℤ)+3) (values false n w)) (i:Axis):
    toNull (readSlots (values false n w) i)=parentSlots n w i:=by
  have H:=actual_read_hom n w i
  have C:=(vector_charge_iff _ _).mp Q i
  by_cases J:positive i=true
  · rw [parentSlots,if_pos J,readParent]
    have E:evenAxis (plane i)=i:=by simpa [J] using axis_cases i
    rw [E]
    have S:(n:ℤ)+3-weight i=(n:ℤ)+2:=by simp [weight,J];ring
    rw [S] at C
    exact (highest_null_factorization (toNull_hom H) ((coefficient_character _ _).mp C)).1
  · rw [parentSlots,if_neg J]
    have S:(n:ℤ)+3-weight i=(n:ℤ)+4:=by simp [weight,J];ring
    rw [S] at C
    rw [excess_ordinary_charge_zero H C (by omega),map_zero]

theorem actual_parent_reconstruction (n:ℕ) (w:MonoVector false n)
    (Q:vectorCharged ((n:ℤ)+3) (values false n w)):
    values false n w=writeSlots (fun i=>toCart (parentSlots n w i)):=by
  have E: (fun i=>toCart (parentSlots n w i))=readSlots (values false n w):=by
    funext i
    rw [←exact_parent_slots n w Q i,cart_null]
  rw [E,write_read]

theorem parent_null_tangency (n:ℕ) (w:Kernel false n)
    (Q:vectorCharged ((n:ℤ)+3) (values false n w.val)):
    (∑a:Fin 4,X (evenAxis a)*readParent n w.val a)=0:=by
  have Z:tangency actual (values false n w.val)=0:=congrArg Subtype.val w.2
  rw [actual_parent_reconstruction n w.val Q,tangency_null] at Z
  have E:=congrArg toNull Z
  rw [null_cart,map_zero] at E
  have H:=congrFun (congrFun E false) topKet
  unfold nullTangent at H
  rw [←Equiv.sum_comp eo (fun i:Axis=>X i*parentSlots n w.val i false topKet),
    Fintype.sum_sum_type] at H
  simp only [eo,Equiv.coe_fn_mk,Sum.elim_inl,Sum.elim_inr,parentSlots,
    positive_even,positive_odd,if_true,Bool.false_eq_true,if_false,plane_even,ketField,
    true_and,mul_zero,Finset.sum_const_zero,add_zero,Pi.zero_apply] at H
  exact H

end D4FluxActualHighestVectorSpinParents
#print axioms AdS4CFT3.D4FluxActualHighestVectorSpinParents.actual_parent_reconstruction
#print axioms AdS4CFT3.D4FluxActualHighestVectorSpinParents.parent_null_tangency
