import AdS4CFT3.D4FluxActualTensorCartanKernelCoordinates
import AdS4CFT3.D4FluxActualCartanFourPhaseLagrange
import AdS4CFT3.D4FluxActualCartanScalarResidueWindow
import AdS4CFT3.D4FluxActualTensorCartanCharacter

/-! # Original physical TT kernel Cartan completeness by literal phase interpolation

The projection is a composition of actual plane rotation
polynomials on the genuine nested TT invariant kernel,
not a projection on a hypothetical representation model.
The verified original faithful TT coefficients and degree
bound force it to be exactly the continuous four-weight
coefficient filter. In particular the original physical
kernel is preserved without separately assuming harmonic,
trace or tangency constraints on the projected pieces.
The finite sum of the true projections reconstructs the
actual original TT field.
-/
noncomputable section
namespace AdS4CFT3.D4FluxActualTensorCartanKernelLagrange
open D4FluxActualCartanFourPhaseLagrange (fullProject full_coeff full_coeff_zero)
open D4FluxActualCartanPhaseLagrange (box box_mem)
open D4FluxActualTensorCartanKernelCoordinates
open D4FluxActualTensorCartanPhysicalActions (ttFour)
open D4FluxActualTensorCartanPlaneAction (tensorWeight)
open D4FluxActualTensorCartanCharacter (geometricTensorCartan true_tensor_Cartan_character)
open D4FluxActualTensorCartanFieldCircles (tensorCoord_apply)
open D4FluxActualTensorRankMaps (TTKer)
open D4FluxActualCartanScalarResidueWindow (weightBox box_mem_iff)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 130000

def ttProject (n:ℕ) (q:Fin 4→ℤ):TTKer n→ₗ[ℂ]TTKer n:=
  fullProject (ttFour n) (n+4) q

theorem actual_ttProject_coeff (n:ℕ) (q:Fin 4→ℤ) (Q:q∈weightBox (n+4)) (T:TTKer n) (i:Index):
    ttCoord n i (ttProject n q T)=
      if (fun a:Fin 4=>tensorWeight a i.1 i.2)=q then ttCoord n i T else 0:=by
  classical
  let w:Fin 4→ℤ:=fun a=>tensorWeight a i.1 i.2
  by_cases Z:ttCoord n i T=0
  · rw [show ttCoord n i (ttProject n q T)=0 from
      full_coeff_zero (ttFour n) (n+4) q w (ttCoord n i) (fun a t=>TT_coord_plane n a _ t i) T Z]
    simp [Z]
  · have Q':∀a:Fin 4,q a∈box (n+4):=fun a=>(box_mem _ _).mpr ((box_mem_iff _ _).mp Q a)
    have W:∀a:Fin 4,w a∈box (n+4):=fun a=>(box_mem _ _).mpr (TT_coord_bound n T a i Z)
    exact full_coeff (ttFour n) (n+4) q w (ttCoord n i) Q' W
      (fun a t=>TT_coord_plane n a _ t i) T

theorem actual_ttProject_character (n:ℕ) (q:Fin 4→ℤ) (Q:q∈weightBox (n+4)) (T:TTKer n):
    geometricTensorCartan q (asTensor n (ttProject n q T)):=by
  apply (true_tensor_Cartan_character _ _).mpr
  intro ij e N a
  change ttCoord n (ij,e) (ttProject n q T)≠0 at N
  rw [actual_ttProject_coeff n q Q] at N
  split_ifs at N with H
  · exact congrFun H a
  · exact (N rfl).elim

theorem actual_TT_full_lagrange_sum (n:ℕ) (T:TTKer n):
    (∑q∈weightBox (n+4),ttProject n q T)=T:=by
  classical
  apply TT_coords_faithful
  intro i
  rw [map_sum]
  by_cases Z:ttCoord n i T=0
  · rw [Z]
    apply Finset.sum_eq_zero
    intro q Q
    rw [actual_ttProject_coeff n q Q,Z]
    split <;>rfl
  · let w:Fin 4→ℤ:=fun a=>tensorWeight a i.1 i.2
    have W:w∈weightBox (n+4):=(box_mem_iff _ _).mpr (fun a=>TT_coord_bound n T a i Z)
    rw [Finset.sum_eq_single w]
    · rw [actual_ttProject_coeff n w W]
      simp [w]
    · intro q Q N
      rw [actual_ttProject_coeff n q Q]
      exact if_neg (Ne.symm N)
    · intro H
      exact (H W).elim

end D4FluxActualTensorCartanKernelLagrange
#print axioms AdS4CFT3.D4FluxActualTensorCartanKernelLagrange.actual_TT_full_lagrange_sum
