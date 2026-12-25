import AdS4CFT3.D4FluxActualCartanTransversePhysicalSource
import AdS4CFT3.D4FluxActualCartanVectorHopfSelection
import AdS4CFT3.D4FluxActualTransverseReflectionHaar
import AdS4CFT3.D4FluxActualTransverseSpinOppositeCharge

/-! # All-degree true signed transverse RS Haar rank at independent Cartan weights

The genuine transverse monogenic coefficient source has its
actual four geometric Spin/vector Cartan characters. The
true total Hopf integer charge is the half-sum of these
weights; a prescribed lens deck character therefore selects
the entire individual weight space precisely by divisibility.
The actual coexact equivalence, negative Haar map and positive
normal-slash Haar map are faithful, giving the true signed
physical transverse angular Hilbert-layer rank at arbitrary
n, all four weights and all positive orbifold orders.
-/
noncomputable section
namespace AdS4CFT3.D4FluxActualCartanTransverseLensHaarRank
open D4FluxActualCartanTransversePhysicalSource (actualCartanKernel geometric_kernel_mem actual_transverse_Cartan_rank)
open D4FluxActualCartanTransverseTangencyRank (transverseCartanMultiplicity)
open D4FluxActualCartanVectorHopfSelection (cartan_vector_deck cartan_vector_unselected_zero)
open D4FluxActualTransverseSpinOppositeCharge (actualSelected selected_mem)
open D4FluxActualTransverseReflectionHaar (kernelNegative kernelPositive)
open D4FluxActualTransverseRankFromScalarFischer (Kernel values coexactEquiv)
open D4FluxActualAllDegreeRaritaHaarProjection (Hilbert TTmap TTmap_inj)
open D4FluxActualPositiveTransverseHaarRank (positiveTTmap positiveTTmap_inj)
open D4FluxRaritaActualPolynomialOps (F)
open D4FluxRaritaWeylCliffordAlgebra (Axis)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 120000

def transverseCartanLens (b:Bool) (n k:ℕ) (hk:0<k) (q:Fin 4→ℤ) (m:ℤ):Submodule ℂ (Kernel b n):=
  actualCartanKernel b n q⊓actualSelected b n k hk m

theorem actual_transverse_cartan_lens_full_or_none (b:Bool) (n k:ℕ) (hk:0<k) (q:Fin 4→ℤ) (r m:ℤ)
    (E:∑a:Fin 4,q a=2*r):
    transverseCartanLens b n k hk q m=if (k:ℤ)∣r-m then actualCartanKernel b n q else ⊥:=by
  by_cases Z:(k:ℤ)∣r-m
  · rw [if_pos Z]
    apply le_antisymm inf_le_left
    intro w H
    exact ⟨H,(selected_mem b n k hk m _).mpr (cartan_vector_deck hk E ((geometric_kernel_mem b n q w).mp H) Z)⟩
  · rw [if_neg Z]
    apply le_antisymm _ bot_le
    intro w H
    have W:=cartan_vector_unselected_zero hk E ((geometric_kernel_mem b n q w).mp H.1)
      ((selected_mem b n k hk m w).mp H.2) Z
    change w=0
    apply Subtype.ext
    funext i
    apply Subtype.ext
    exact congrFun W i

def transverseCartanHaar (b:Bool) (n k:ℕ) (hk:0<k) (q:Fin 4→ℤ) (m:ℤ) (sgn:Bool):
    transverseCartanLens (if sgn then !b else b) n k hk q m→ₗ[ℂ]Hilbert:=by
  cases sgn
  · exact (kernelNegative b n).comp (transverseCartanLens b n k hk q m).subtype
  · exact (kernelPositive b n).comp (transverseCartanLens (!b) n k hk q m).subtype

theorem transverseCartanHaar_inj (b:Bool) (n k:ℕ) (hk:0<k) (q:Fin 4→ℤ) (m:ℤ) (sgn:Bool):
    Function.Injective (transverseCartanHaar b n k hk q m sgn):=by
  cases sgn
  · exact (TTmap_inj b n).comp ((coexactEquiv b n).symm.injective.comp Subtype.val_injective)
  · exact (positiveTTmap_inj b n).comp ((coexactEquiv (!b) n).symm.injective.comp Subtype.val_injective)

theorem actual_signed_transverse_Cartan_Haar_rank (b:Bool) (n k:ℕ) (hn:0<n) (hk:0<k)
    (q:Fin 4→ℤ) (r m:ℤ) (sgn:Bool) (E:∑a:Fin 4,q a=2*r):
    Module.finrank ℂ (LinearMap.range (transverseCartanHaar b n k hk q m sgn))=
      if (k:ℤ)∣r-m then transverseCartanMultiplicity (if sgn then !b else b) n q else 0:=by
  rw [LinearMap.finrank_range_of_inj (transverseCartanHaar_inj b n k hk q m sgn),
    actual_transverse_cartan_lens_full_or_none _ n k hk q r m E]
  by_cases Z:(k:ℤ)∣r-m
  · rw [if_pos Z,if_pos Z,actual_transverse_Cartan_rank _ n hn q]
  · rw [if_neg Z,if_neg Z,finrank_bot]

end D4FluxActualCartanTransverseLensHaarRank
#print axioms AdS4CFT3.D4FluxActualCartanTransverseLensHaarRank.actual_signed_transverse_Cartan_Haar_rank
