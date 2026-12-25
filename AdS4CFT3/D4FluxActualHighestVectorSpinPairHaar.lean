import AdS4CFT3.D4FluxActualHighestVectorSpinPairGenerator
import AdS4CFT3.D4FluxActualTransverseHaarDeckRank

/-! # Faithful physical Haar image of the explicit highest transverse pair

The independently constructed genuine transverse monogenic pair
kernel has its actual unique coexact physical source. Transfer it
through both faithful signed transverse Haar embeddings. Whenever
the scalar parent is nonzero and the two complex planes distinct,
both actual Haar fields are nonzero and their lens sector has the
exact character n+4 provided by the genuine vector slot proof.
No full highest-weight rank completeness is needed for this
explicit physical angular generator.
-/
noncomputable section
namespace AdS4CFT3.D4FluxActualHighestVectorSpinPairHaar
open D4FluxActualHighestVectorSpinPairGenerator (actual_pair_kernel pairVector pairVector_nonzero actual_pair_lens_selection)
open D4FluxActualScalarChargeCubicDictionary (WeightSupport)
open D4FluxActualTransverseRankFromScalarFischer (coexactEquiv Kernel values)
open D4FluxActualVectorSpinFiniteSource (transverseSource assemble)
open D4FluxActualAllDegreeRaritaHaarProjection (Hilbert TTmap TTmap_inj)
open D4FluxActualPositiveTransverseHaarRank (positiveTTmap positiveTTmap_inj)
open D4FluxActualTransverseHaarDeckRank (physical_selected_iff toPhysicalSource lensTransverse negativeLensRep positiveLensRep)
open D4FluxRaritaActualPolynomialOps (P F)
open D4FluxRaritaWeylCliffordAlgebra (Axis)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 120000

def pairPhysicalSource {n:ℕ} (f:P) (H:f.IsHomogeneous n) (Q:WeightSupport n f)
    (a b:Fin 4):transverseSource false (n+1):=
  (coexactEquiv false (n+1)).symm (actual_pair_kernel f H Q a b)

theorem source_nonzero {n:ℕ} (f:P) (H:f.IsHomogeneous n) (Q:WeightSupport n f)
    (a b:Fin 4) (N:f≠0) (J:a≠b):pairPhysicalSource f H Q a b≠0:=by
  unfold pairPhysicalSource
  apply (LinearEquiv.map_ne_zero_iff _).mpr
  intro E
  exact pairVector_nonzero f H Q a b N J (congrArg (fun z:Kernel false (n+1)=>z.val) E)

theorem source_value {n:ℕ} (f:P) (H:f.IsHomogeneous n) (Q:WeightSupport n f)
    (a b:Fin 4):
    assemble false (n+1) (pairPhysicalSource f H Q a b).val=
      values false (n+1) (pairVector f H Q a b):=by
  have E:coexactEquiv false (n+1) (pairPhysicalSource f H Q a b)=actual_pair_kernel f H Q a b:=
    (coexactEquiv false (n+1)).apply_symm_apply _
  exact congrArg (fun z:Kernel false (n+1)=>values false (n+1) z.val) E

def negativeHaar {n:ℕ} (f:P) (H:f.IsHomogeneous n) (Q:WeightSupport n f) (a b:Fin 4):Hilbert:=
  TTmap false (n+1) (pairPhysicalSource f H Q a b)
def positiveHaar {n:ℕ} (f:P) (H:f.IsHomogeneous n) (Q:WeightSupport n f) (a b:Fin 4):Hilbert:=
  positiveTTmap true (n+1) (pairPhysicalSource f H Q a b)

theorem actual_both_nonzero {n:ℕ} (f:P) (H:f.IsHomogeneous n) (Q:WeightSupport n f)
    (a b:Fin 4) (N:f≠0) (J:a≠b):
    negativeHaar f H Q a b≠0∧positiveHaar f H Q a b≠0:=by
  have V:=source_nonzero f H Q a b N J
  constructor
  · unfold negativeHaar
    intro E
    exact V (TTmap_inj false (n+1) (E.trans (map_zero (TTmap false (n+1))).symm))
  · unfold positiveHaar
    intro E
    exact V (positiveTTmap_inj true (n+1) (E.trans (map_zero (positiveTTmap true (n+1))).symm))

theorem actual_source_deck {n:ℕ} (f:P) (H:f.IsHomogeneous n) (Q:WeightSupport n f)
    (a b:Fin 4) (N:f≠0) (J:a≠b) {k:ℕ} (hk:0<k) (m:ℤ):
    pairPhysicalSource f H Q a b∈LinearMap.range (toPhysicalSource false (n+1) k hk m)↔
      (k:ℤ)∣(n:ℤ)+4-m:=by
  rw [physical_selected_iff,source_value,actual_pair_lens_selection f H Q a b N J hk m]

theorem actual_negative_lens {n:ℕ} (f:P) (H:f.IsHomogeneous n) (Q:WeightSupport n f)
    (a b:Fin 4) (N:f≠0) (J:a≠b) {k:ℕ} (hk:0<k) (m:ℤ):
    negativeHaar f H Q a b∈lensTransverse false (n+1) k hk m false↔
      (k:ℤ)∣(n:ℤ)+4-m:=by
  rw [←actual_source_deck f H Q a b N J hk m]
  constructor
  · rintro ⟨u,E⟩
    exact ⟨u,TTmap_inj false (n+1) E⟩
  · rintro ⟨u,E⟩
    exact ⟨u,congrArg (TTmap false (n+1)) E⟩

theorem actual_positive_lens {n:ℕ} (f:P) (H:f.IsHomogeneous n) (Q:WeightSupport n f)
    (a b:Fin 4) (N:f≠0) (J:a≠b) {k:ℕ} (hk:0<k) (m:ℤ):
    positiveHaar f H Q a b∈lensTransverse true (n+1) k hk m true↔
      (k:ℤ)∣(n:ℤ)+4-m:=by
  rw [←actual_source_deck f H Q a b N J hk m]
  constructor
  · rintro ⟨u,E⟩
    exact ⟨u,positiveTTmap_inj true (n+1) E⟩
  · rintro ⟨u,E⟩
    exact ⟨u,congrArg (positiveTTmap true (n+1)) E⟩

end D4FluxActualHighestVectorSpinPairHaar
#print axioms AdS4CFT3.D4FluxActualHighestVectorSpinPairHaar.actual_both_nonzero
#print axioms AdS4CFT3.D4FluxActualHighestVectorSpinPairHaar.actual_negative_lens
