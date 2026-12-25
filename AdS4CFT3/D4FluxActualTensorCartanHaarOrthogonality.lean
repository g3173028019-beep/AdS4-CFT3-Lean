import AdS4CFT3.D4FluxActualTensorCartanHaarUnitary
import AdS4CFT3.D4FluxActualTensorCartanPhysicalContinuousRank

/-! # Distinct actual continuous tensor four-weights are Haar orthogonal

Use the actual real full tensor Hilbert-plane unitary
pairing identity. Two different continuous four-weights
differ in one plane; their exact phases in that actual
real rotation multiply the original pairing by a nontrivial
character. The pairing must therefore vanish, even if the
Hopf sums happen to agree. This applies to original true
Haar physical TT subspaces.
-/
noncomputable section
namespace AdS4CFT3.D4FluxActualTensorCartanHaarOrthogonality
open D4FluxActualTensorCartanHaarUnitary (actual_tensor_plane_unitary)
open D4FluxActualTensorCartanPhysicalContinuousRank (physicalContinuous physical_continuous_mem)
open D4FluxActualTensorHaarHarmonicLayers (HT)
open D4FluxActualFormCircleCharacter (phase phase_add_charge phase_zero_charge)
open D4FluxActualScalarCubicHopfSelection (phase_star)
open D4FluxActualScalarChargeCubicDictionary (phase_distinguishes)
open scoped InnerProductSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 100000

theorem actual_distinct_tensor_planes_orthogonal {n l:ℕ} {q r:Fin 4→ℤ} {u v:HT}
    (E:u∈physicalContinuous n q) (F:v∈physicalContinuous l r) (N:q≠r):inner ℂ u v=0:=by
  classical
  have H:∃a:Fin 4,q a≠r a:=by
    by_contra Z
    push_neg at Z
    exact N (funext Z)
  obtain ⟨a,A⟩:=H
  by_contra P
  have W:∀t:ℝ,phase (-q a+r a) t=phase 0 t:=by
    intro t
    have G:=actual_tensor_plane_unitary a t u v
    rw [((physical_continuous_mem _ _ _).mp E).2 a t,
      ((physical_continuous_mem _ _ _).mp F).2 a t,
      inner_smul_left,inner_smul_right,←mul_assoc,phase_star,←phase_add_charge] at G
    apply mul_right_cancel₀ P
    simpa only [phase_zero_charge,one_mul] using G
  have Z:=phase_distinguishes _ _ W
  omega

end D4FluxActualTensorCartanHaarOrthogonality
#print axioms AdS4CFT3.D4FluxActualTensorCartanHaarOrthogonality.actual_distinct_tensor_planes_orthogonal
