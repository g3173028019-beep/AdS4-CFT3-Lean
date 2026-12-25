import AdS4CFT3.D4FluxActualHighestTransverseFourParentsWrite
import AdS4CFT3.D4FluxActualPositiveTransverseHaarRank

/-! # Exact actual highest transverse RS kernel and signed Haar rank

The two true geometric highest-parent maps are inverse: read the
physical vector null coframe, recover the four scalar parents and
rename to four variables; write those variables back, insert the
unique top Weyl ket, and apply the actual physical vector coframe.
This supplies the actual linear equivalence with the independently
kernel-checked four-variable tangency algebra. Transfer its exact
rank through the already established real monogenic/coexact source
equivalence and both actual signed physical Haar embeddings.
The complete highest angular charge edge is thus obtained without
assuming an SO(8) character multiplicity.
-/
noncomputable section
namespace AdS4CFT3.D4FluxActualHighestTransverseFourParentsEquiv
open D4FluxActualHighestTransverseFourParentsMap (actualHighest actualHighest_mem readFour actualToFour)
open D4FluxActualHighestTransverseFourParentsWrite (writeFour fourNull writeFour_values actualFromFour)
open D4FluxActualHighestScalarPositiveRename (include4 read4 read_include rename_fixes_highest)
open D4FluxActualFourVariableTangencyRankCore (space tangent exact_kernel_rank)
open D4FluxActualFourVariableTangencyKoszul (tangentKernel)
open D4FluxActualHighestVectorSpinParents (readParent parentSlots parent_properties actual_parent_reconstruction)
open D4FluxActualPureFockDiracSelection (ketField)
open D4FluxActualHighestSpinHopfEdge (topKet)
open D4FluxActualSpinVectorSlotCoordinates (readSlots writeSlots read_write)
open D4FluxActualSpinNullCharacter (toCart toNull null_cart)
open D4FluxActualNullCoframeTransform (weight positive evenAxis plane positive_even plane_even)
open D4FluxActualTransverseRankFromScalarFischer (values MonoVector Kernel coexactEquiv)
open D4FluxActualVectorSpinFiniteSource (transverseSource)
open D4FluxActualAllDegreeRaritaHaarProjection (Hilbert TTmap TTmap_inj)
open D4FluxActualPositiveTransverseHaarRank (positiveTTmap positiveTTmap_inj)
open D4FluxRaritaActualPolynomialOps (F)
open D4FluxRaritaWeylCliffordAlgebra (Axis)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 120000

theorem read_after_write (n:ℕ) (u:tangentKernel n):
    actualToFour n (actualFromFour n u)=u:=by
  apply Subtype.ext
  funext a
  apply Subtype.ext
  change read4 (readParent n (writeFour n u.val) a)=(u.val a).val
  unfold readParent
  rw [writeFour_values,read_write,null_cart,fourNull,if_pos (positive_even a),plane_even]
  simp [ketField,read_include]

theorem write_after_read (n:ℕ) (w:actualHighest n):
    actualFromFour n (actualToFour n w)=w:=by
  have Q: D4FluxActualVectorSpinContinuousCharge.vectorCharged ((n:ℤ)+3) (values false n w.val.val):=
    (actualHighest_mem n _).mp w.2
  have E:values false n (writeFour n (readFour n w))=values false n w.val.val:=by
    rw [writeFour_values,actual_parent_reconstruction n w.val.val Q]
    apply congrArg writeSlots
    funext i
    unfold fourNull parentSlots
    by_cases H:positive i=true
    · rw [if_pos H,if_pos H]
      change toCart (ketField false topKet (include4 (read4 (readParent n w.val.val (plane i)))))=_
      have T:=parent_properties n w.val.val Q (plane i)
      rw [rename_fixes_highest T.1 T.2]
    · rw [if_neg H,if_neg H]
  apply Subtype.ext
  apply Subtype.ext
  funext i
  apply Subtype.ext
  exact congrFun E i

def actualFourEquiv (n:ℕ):actualHighest n≃ₗ[ℂ]tangentKernel n:=
  LinearEquiv.ofLinear (actualToFour n) (actualFromFour n)
    (LinearMap.ext (read_after_write n)) (LinearMap.ext (write_after_read n))

theorem exact_actual_highest_rank (n:ℕ):
    Module.finrank ℂ (actualHighest n)=4*(n+3).choose 3-(n+4).choose 3:=by
  rw [(actualFourEquiv n).finrank_eq]
  exact exact_kernel_rank n

def highestSource (n:ℕ):actualHighest n→ₗ[ℂ]transverseSource false n:=
  (coexactEquiv false n).symm.toLinearMap.comp (Submodule.subtype (actualHighest n))

theorem highestSource_inj (n:ℕ):Function.Injective (highestSource n):=
  (coexactEquiv false n).symm.injective.comp Subtype.val_injective

def actualNegativeHighest (n:ℕ):actualHighest n→ₗ[ℂ]Hilbert:=
  (TTmap false n).comp (highestSource n)
def actualPositiveHighest (n:ℕ):actualHighest n→ₗ[ℂ]Hilbert:=
  (positiveTTmap true n).comp (highestSource n)

theorem negative_highest_inj (n:ℕ):Function.Injective (actualNegativeHighest n):=
  (TTmap_inj false n).comp (highestSource_inj n)
theorem positive_highest_inj (n:ℕ):Function.Injective (actualPositiveHighest n):=
  (positiveTTmap_inj true n).comp (highestSource_inj n)

theorem actual_signed_highest_rank (n:ℕ):
    Module.finrank ℂ (LinearMap.range (actualNegativeHighest n))=
      4*(n+3).choose 3-(n+4).choose 3∧
    Module.finrank ℂ (LinearMap.range (actualPositiveHighest n))=
      4*(n+3).choose 3-(n+4).choose 3:=by
  rw [LinearMap.finrank_range_of_inj (negative_highest_inj n),
    LinearMap.finrank_range_of_inj (positive_highest_inj n),exact_actual_highest_rank]
  exact ⟨rfl,rfl⟩

end D4FluxActualHighestTransverseFourParentsEquiv
#print axioms AdS4CFT3.D4FluxActualHighestTransverseFourParentsEquiv.actualFourEquiv
#print axioms AdS4CFT3.D4FluxActualHighestTransverseFourParentsEquiv.actual_signed_highest_rank
