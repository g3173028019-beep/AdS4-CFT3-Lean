import AdS4CFT3.D4FluxActualTransverseDeckTangencyRank
import AdS4CFT3.D4FluxActualPositiveTransverseHaarRank

/-! # True signed finite transverse physical Haar lens ranks for every k

Transport the actual selected monogenic vector tangency kernel
to the previously checked true finite physical transverse
sphere source by its unique real coexact vector×Fock assembly.
Compose with the actual negative Haar evaluation, or the
actual positive normal Clifford transform of the opposite Weyl
family. Both are faithful continuous/Haar representations.

The selected source corresponds exactly to geometric vector
Hopf turn times the Fock spin phase; the proved physical
coefficient selection is necessary and sufficient, via the
actual invertible null slot read and unique real assembly.
Thus the true transverse signed angular images have the exact
newly derived charge-dependent kernel ranks, not a separate
representation counting assumption.
-/
noncomputable section
namespace AdS4CFT3.D4FluxActualTransverseHaarDeckRank
open D4FluxActualTransverseDeckTangencyRank (chargedKernel chargedTangent sourceWrite sourceWrite_values sourceWrite_inj transverseMultiplicity exact_transverse_coefficient_rank)
open D4FluxActualTransverseRankFromScalarFischer (MonoVector values Kernel tangentMap coexactEquiv fromCoexact)
open D4FluxActualSpinVectorSlotCoordinates (SlotSource readMono readSlots writeMono writeSlots mono_read_formula mono_write_read read_write physicalVectorSelected vector_selected_iff)
open D4FluxActualVectorSpinFiniteSource (transverseSource assemble)
open D4FluxActualAllDegreeRaritaHaarProjection (Hilbert TTmap TTmap_inj)
open D4FluxActualPositiveTransverseHaarRank (positiveTTmap positiveTTmap_inj)
open D4FluxActualNullCoframeTransform (weight)
open D4FluxRaritaActualPolynomialOps (F actual)
open D4FluxRaritaWeylCliffordAlgebra (Axis tangency)
open D4FluxActualCubicSpinorRank (Cube)
open D4FluxActualCubicDeckFischerRank (cubeDeck)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 200000

def actualKernel (b:Bool) (p k:ℕ) (hk:0<k) (m:ℤ):
    chargedKernel b p k hk m→ₗ[ℂ]Kernel b p where
  toFun u:=⟨sourceWrite b p k m u.1,by
    have E:chargedTangent b p k hk m u.1=0:=u.2
    apply Subtype.ext
    exact congrArg (fun z:cubeDeck b p k m=>z.1) E⟩
  map_add' u v:=Subtype.ext (map_add (sourceWrite b p k m) u.1 v.1)
  map_smul' r u:=Subtype.ext (map_smul (sourceWrite b p k m) r u.1)

theorem actualKernel_inj (b:Bool) (p k:ℕ) (hk:0<k) (m:ℤ):
    Function.Injective (actualKernel b p k hk m):=by
  intro u v E
  apply Subtype.ext
  exact sourceWrite_inj b p k m (congrArg (fun z:Kernel b p=>z.1) E)

theorem sourceWrite_selected (b:Bool) (p k:ℕ) (m:ℤ) (u:SlotSource b p k m):
    physicalVectorSelected k m (values b p (sourceWrite b p k m u)):=by
  apply (vector_selected_iff k m _).mpr
  intro i
  rw [sourceWrite_values,read_write]
  exact (u i).2.2

theorem preimage_selected (b:Bool) (p k:ℕ) (hk:0<k) (m:ℤ) (w:Kernel b p)
    (H:physicalVectorSelected k m (values b p w.1)):
    ∃u:chargedKernel b p k hk m,actualKernel b p k hk m u=w:=by
  let u:SlotSource b p k m:=fun i=>⟨(readMono b p w.1 i).1,
    ⟨(readMono b p w.1 i).2,by
      have Q:=(vector_selected_iff k m _).mp H i
      rw [←mono_read_formula] at Q
      exact Q⟩⟩
  have E:sourceWrite b p k m u=w.1:=by
    change D4FluxActualSpinVectorSlotCoordinates.writeMono b p
      (D4FluxActualTransverseDeckTangencyRank.slotInclusion b p k m u)=w.1
    exact mono_write_read b p w.1
  have T:tangency actual (values b p w.1)=0:=congrArg (fun z:Cube b p=>z.1) w.2
  have A:u∈chargedKernel b p k hk m:=by
    change chargedTangent b p k hk m u=0
    apply Subtype.ext
    change tangency actual (values b p (sourceWrite b p k m u))=0
    rwa [E]
  exact ⟨⟨u,A⟩,Subtype.ext E⟩

def toPhysicalSource (b:Bool) (p k:ℕ) (hk:0<k) (m:ℤ):
    chargedKernel b p k hk m→ₗ[ℂ]transverseSource b p:=
  (coexactEquiv b p).symm.toLinearMap.comp (actualKernel b p k hk m)

theorem toPhysicalSource_inj (b:Bool) (p k:ℕ) (hk:0<k) (m:ℤ):
    Function.Injective (toPhysicalSource b p k hk m):=
  (coexactEquiv b p).symm.injective.comp (actualKernel_inj b p k hk m)

theorem physical_selected_iff (b:Bool) (p k:ℕ) (hk:0<k) (m:ℤ)
    (v:transverseSource b p):
    v∈LinearMap.range (toPhysicalSource b p k hk m)↔
      physicalVectorSelected k m (assemble b p v.1):=by
  constructor
  · rintro ⟨u,rfl⟩
    have E:(coexactEquiv b p) (toPhysicalSource b p k hk m u)=actualKernel b p k hk m u:=
      (coexactEquiv b p).apply_symm_apply _
    have Q:assemble b p (toPhysicalSource b p k hk m u).1=
        values b p (sourceWrite b p k m u.1):=by
      exact congrArg (fun z:Kernel b p=>values b p z.1) E
    rw [Q]
    exact sourceWrite_selected b p k m u.1
  · intro H
    let w:Kernel b p:=(coexactEquiv b p) v
    obtain ⟨u,E⟩:=preimage_selected b p k hk m w H
    refine ⟨u,?_⟩
    change (coexactEquiv b p).symm (actualKernel b p k hk m u)=v
    rw [E]
    exact (coexactEquiv b p).symm_apply_apply v

def negativeLensRep (b:Bool) (p k:ℕ) (hk:0<k) (m:ℤ):
    chargedKernel b p k hk m→ₗ[ℂ]Hilbert:=
  (TTmap b p).comp (toPhysicalSource b p k hk m)
def positiveLensRep (b:Bool) (p k:ℕ) (hk:0<k) (m:ℤ):
    chargedKernel (!b) p k hk m→ₗ[ℂ]Hilbert:=
  (positiveTTmap b p).comp (toPhysicalSource (!b) p k hk m)
theorem negativeLensRep_inj (b:Bool) (p k:ℕ) (hk:0<k) (m:ℤ):
    Function.Injective (negativeLensRep b p k hk m):=
  (TTmap_inj b p).comp (toPhysicalSource_inj b p k hk m)
theorem positiveLensRep_inj (b:Bool) (p k:ℕ) (hk:0<k) (m:ℤ):
    Function.Injective (positiveLensRep b p k hk m):=
  (positiveTTmap_inj b p).comp (toPhysicalSource_inj (!b) p k hk m)

def lensTransverse (b:Bool) (p k:ℕ) (hk:0<k) (m:ℤ):Bool→Submodule ℂ Hilbert
  | false=>LinearMap.range (negativeLensRep b p k hk m)
  | true=>LinearMap.range (positiveLensRep b p k hk m)

theorem exact_lens_transverse_rank (b:Bool) (p k:ℕ) (hp:0<p) (hk:0<k) (m:ℤ) (s:Bool):
    Module.finrank ℂ (lensTransverse b p k hk m s)=
      transverseMultiplicity (if s then !b else b) p k m:=by
  cases s
  · change Module.finrank ℂ (LinearMap.range (negativeLensRep b p k hk m))=transverseMultiplicity b p k m
    rw [LinearMap.finrank_range_of_inj (negativeLensRep_inj b p k hk m),exact_transverse_coefficient_rank b p k hp hk m]
  · change Module.finrank ℂ (LinearMap.range (positiveLensRep b p k hk m))=transverseMultiplicity (!b) p k m
    rw [LinearMap.finrank_range_of_inj (positiveLensRep_inj b p k hk m),exact_transverse_coefficient_rank (!b) p k hp hk m]

end D4FluxActualTransverseHaarDeckRank
#print axioms AdS4CFT3.D4FluxActualTransverseHaarDeckRank.physical_selected_iff
#print axioms AdS4CFT3.D4FluxActualTransverseHaarDeckRank.exact_lens_transverse_rank
