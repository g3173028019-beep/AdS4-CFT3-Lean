import AdS4CFT3.D4FluxActualHighestVectorSpinSlots
import AdS4CFT3.D4FluxActualSpinVectorDeckTangency
import AdS4CFT3.D4FluxActualPositiveTransverseHaarRank

/-! # Actual maximal full-Hopf transverse RS angle from the four-variable syzygy

In the true null vector coframe, the maximal vector-spinor charge
n+3 has only the four positive vector slots. Their scalar parents
are highest null polynomials and their common spin polarization is
the fully occupied even Weyl ket. The previously proved actual
Cartesian tangency/null contraction intertwiner shows the transverse
constraint is exactly the four-variable summation Σ z_a f_a = 0.

Transport the independent positive-coordinate tangency kernel
through the actual vector-spinor linear equivalence and then
through the actual coexact finite-source equivalence and true
negative/positive Haar restrictions. This is an explicit extremal
transverse branch, with multiplicity from the genuine Euler right
inverse rather than an SO(8) representation branching table.
-/
noncomputable section
namespace AdS4CFT3.D4FluxActualHighestTransverseSpinEdge
open D4FluxActualHighestVectorSpinTangentAlgebra (nullTop tangent mulPositive exact_tangent_kernel_rank nullTop_rank)
open D4FluxActualHighestVectorSpinSlots (vectorTopSource vectorTopSource_mem vectorParentEquiv vector_top_rank slots assembleTop readTop assemble_read read_assemble ketLift)
open D4FluxActualHighestSpinHopfEdge (topKet)
open D4FluxActualPureFockDiracSelection (ketField)
open D4FluxActualSpinVectorSlotCoordinates (writeSlots writeMono mono_write_formula)
open D4FluxActualSpinVectorDeckTangency (tangency_null)
open D4FluxActualSpinNullCharacter (toCart toNull cart_null)
open D4FluxActualSpinDeckDiracCovariance (lift_agrees)
open D4FluxActualNullCoframeTransform (positive evenAxis oddAxis plane positive_even positive_odd plane_even)
open D4FluxActualScalarNullBidegreeCount (eo)
open D4FluxActualTransverseRankFromScalarFischer (MonoVector values tangentMap Kernel coexactEquiv)
open D4FluxActualCubicSpinorRank (Cube)
open D4FluxActualAllDegreeRaritaHaarProjection (Hilbert TTmap TTmap_inj)
open D4FluxActualPositiveTransverseHaarRank (positiveTTmap positiveTTmap_inj)
open D4FluxActualVectorSpinContinuousCharge (vectorCharged)
open D4FluxActualOrdinaryRankFromScalarFischer (MS)
open D4FluxRaritaHopfPolynomialProjection (nullTangent)
open D4FluxRaritaHopfPolynomialDirac (liftSubst)
open D4FluxRaritaActualPolynomialOps (P F actual)
open D4FluxRaritaWeylCliffordAlgebra (Axis tangency)
open MvPolynomial
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 160000

def nullSlots (n:ℕ) (u:Fin 4→nullTop n) (i:Axis):F:=
  if positive i then ketField false topKet (u (plane i)).val else 0

theorem actual_slots (n:ℕ) (u:Fin 4→nullTop n):
    values false n (assembleTop n u).val=writeSlots (fun i=>toCart (nullSlots n u i)):=by
  change values false n (writeMono false n (slots n u))=_
  rw [mono_write_formula]
  apply congrArg writeSlots
  funext i
  by_cases H:positive i=true
  · change ((if positive i then ketLift n (u (plane i)) else 0):MS false n).val=
      toCart (if positive i then ketField false topKet (u (plane i)).val else 0)
    rw [if_pos H,if_pos H]
    exact lift_agrees _
  · change ((if positive i then ketLift n (u (plane i)) else 0):MS false n).val=
      toCart (if positive i then ketField false topKet (u (plane i)).val else 0)
    rw [if_neg H,if_neg H,map_zero]
    rfl

theorem tangent_val (n:ℕ) (u:Fin 4→nullTop n):
    (tangent n u).val=∑a:Fin 4,X (evenAxis a)*(u a).val:=by
  change ((∑a:Fin 4,mulPositive n a (u a)):nullTop (n+1)).val=_
  rw [Submodule.coe_sum]
  rfl

theorem exact_null_tangency (n:ℕ) (u:Fin 4→nullTop n):
    nullTangent (nullSlots n u)=ketField false topKet (tangent n u).val:=by
  funext c s
  unfold nullTangent
  rw [←Equiv.sum_comp eo (fun i:Axis=>X i*nullSlots n u i c s),Fintype.sum_sum_type]
  simp only [eo,Equiv.coe_fn_mk,Sum.elim_inl,Sum.elim_inr,nullSlots,
    positive_even,positive_odd,if_true,Bool.false_eq_true,if_false,plane_even]
  by_cases H:c=false∧s=topKet
  · simp [ketField,H,tangent_val]
  · simp [ketField,H]

theorem actual_tangency_identity (n:ℕ) (u:Fin 4→nullTop n):
    tangency actual (values false n (assembleTop n u).val)=
      toCart (ketField false topKet (tangent n u).val):=by
  rw [actual_slots,tangency_null,exact_null_tangency]

def vectorTangent (n:ℕ):vectorTopSource n→ₗ[ℂ]Cube false n:=
  (tangentMap false n).comp (Submodule.subtype (vectorTopSource n))

theorem exact_tangency_kernels (n:ℕ) (u:Fin 4→nullTop n):
    vectorTangent n (assembleTop n u)=0↔tangent n u=0:=by
  constructor
  · intro H
    have W:=congrArg (fun z:Cube false n=>z.val) H
    change tangency actual (values false n (assembleTop n u).val)=0 at W
    rw [actual_tangency_identity] at W
    have Q:=congrArg toNull W
    rw [D4FluxActualSpinNullCharacter.null_cart,map_zero] at Q
    apply Subtype.ext
    have T:=congrFun (congrFun Q false) topKet
    simpa [ketField] using T
  · intro H
    apply Subtype.ext
    change tangency actual (values false n (assembleTop n u).val)=0
    rw [actual_tangency_identity,H]
    have E:ketField false topKet (0:P)=0:=by funext c s;simp [ketField]
    change toCart (ketField false topKet (0:P))=0
    rw [E,map_zero]

abbrev transversalTop (n:ℕ):=LinearMap.ker (vectorTangent n)

def actualKernelEquiv (n:ℕ):LinearMap.ker (tangent n)≃ₗ[ℂ]transversalTop n where
  toFun u:=⟨assembleTop n u.val,(exact_tangency_kernels n u.val).mpr u.2⟩
  invFun w:=⟨readTop n w.val,by
    apply (exact_tangency_kernels n (readTop n w.val)).mp
    rw [assemble_read]
    exact w.2⟩
  left_inv u:=Subtype.ext (read_assemble n u.val)
  right_inv w:=Subtype.ext (assemble_read n w.val)
  map_add' u v:=Subtype.ext (map_add (assembleTop n) _ _)
  map_smul' a u:=Subtype.ext (map_smul (assembleTop n) _ _)

theorem exact_highest_transverse_count (n:ℕ):
    Module.finrank ℂ (transversalTop n)=4*(n+3).choose 3-(n+4).choose 3:=by
  have H:=exact_tangent_kernel_rank n
  rw [←(actualKernelEquiv n).finrank_eq]
  omega

def actualKernelMap (n:ℕ):transversalTop n→ₗ[ℂ]Kernel false n where
  toFun w:=⟨w.val.val,w.2⟩
  map_add' u v:=Subtype.ext rfl
  map_smul' a u:=Subtype.ext rfl

theorem actualKernel_inj (n:ℕ):Function.Injective (actualKernelMap n):=by
  intro u v E
  apply Subtype.ext
  apply Subtype.ext
  exact congrArg (fun w:Kernel false n=>w.val) E

def actualPhysicalSource (n:ℕ):
    transversalTop n→ₗ[ℂ]D4FluxActualVectorSpinFiniteSource.transverseSource false n:=
  (coexactEquiv false n).symm.toLinearMap.comp (actualKernelMap n)

def actualNegativeHaar (n:ℕ):transversalTop n→ₗ[ℂ]Hilbert:=
  (TTmap false n).comp (actualPhysicalSource n)
def actualPositiveHaar (n:ℕ):transversalTop n→ₗ[ℂ]Hilbert:=
  (positiveTTmap true n).comp (actualPhysicalSource n)

theorem negative_inj (n:ℕ):Function.Injective (actualNegativeHaar n):=
  (TTmap_inj false n).comp ((coexactEquiv false n).symm.injective.comp (actualKernel_inj n))
theorem positive_inj (n:ℕ):Function.Injective (actualPositiveHaar n):=
  (positiveTTmap_inj true n).comp ((coexactEquiv false n).symm.injective.comp (actualKernel_inj n))

theorem actual_signed_highest_Haar_rank (n:ℕ):
    Module.finrank ℂ (LinearMap.range (actualNegativeHaar n))=
      4*(n+3).choose 3-(n+4).choose 3∧
    Module.finrank ℂ (LinearMap.range (actualPositiveHaar n))=
      4*(n+3).choose 3-(n+4).choose 3:=by
  rw [LinearMap.finrank_range_of_inj (negative_inj n),LinearMap.finrank_range_of_inj (positive_inj n),exact_highest_transverse_count]

end D4FluxActualHighestTransverseSpinEdge
#print axioms AdS4CFT3.D4FluxActualHighestTransverseSpinEdge.actual_signed_highest_Haar_rank
