import AdS4CFT3.D4FluxActualTensorCartanRealEntries
import AdS4CFT3.D4FluxActualCartanFiniteMatrixPair
import AdS4CFT3.D4FluxActualHaarIndividualPlaneScalarPair
import AdS4CFT3.D4FluxActualTensorCartanHaarAction

/-! # Actual physical Haar tensor plane isometry

The real two-slot Cartesian matrix is the actual product
of the two true covector matrices. Its Hermitian column
Gram factorizes into the two actual single-slot δ Grams.
The actual scalar Haar pullback already preserves the
scalar grade-zero pairing. Therefore actual full tensor
Haar pairing is invariant under each independent geometric
Cartan plane rotation, on all original L² classes.
-/
noncomputable section
namespace AdS4CFT3.D4FluxActualTensorCartanHaarUnitary
open D4FluxActualTensorCartanHaarAction (hPlaneTurn hPlane_coordinate)
open D4FluxActualHaarIndividualPlaneScalarAction (scalarGradeTurn)
open D4FluxActualHaarIndividualPlaneScalarPair (actual_scalar_grade_turn_pair)
open D4FluxActualTensorCartanPlaneAction (planeEntry)
open D4FluxActualTensorCartanRealEntries (actual_plane_hermitian_column)
open D4FluxActualCartanFiniteMatrixPair (matrixAct matrix_pair_preserved)
open D4FluxActualTensorHaarHarmonicLayers (HT Idx coords)
open D4FluxAmbientFormOscillator (Axis)
open scoped InnerProductSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 130000

def tensorMatrix (a:Fin 4) (t:ℝ) (ij uv:Idx):ℂ:=
  planeEntry a t ij.1 uv.1*planeEntry a t ij.2 uv.2

theorem tensor_matrix_gram (a:Fin 4) (t:ℝ) (ij uv:Idx):
    (∑r:Idx,star (tensorMatrix a t r ij)*tensorMatrix a t r uv)=if ij=uv then 1 else 0:=by
  rcases ij with ⟨i,j⟩
  rcases uv with ⟨u,v⟩
  rw [Fintype.sum_prod_type]
  calc
    _=∑r:Axis,∑s:Axis,(star (planeEntry a t r i)*planeEntry a t r u)*
        (star (planeEntry a t s j)*planeEntry a t s v):=by
      apply Finset.sum_congr rfl;intro r _
      apply Finset.sum_congr rfl;intro s _
      simp only [tensorMatrix,star_mul]
      ring
    _=(∑r:Axis,star (planeEntry a t r i)*planeEntry a t r u)*
        (∑s:Axis,star (planeEntry a t s j)*planeEntry a t s v):=by
      simp only [Finset.sum_mul,Finset.mul_sum]
      rw [Finset.sum_comm]
    _=_:=by
      rw [actual_plane_hermitian_column,actual_plane_hermitian_column]
      by_cases H:i=u <;>by_cases G:j=v <;>simp [H,G]

theorem actual_tensor_plane_unitary (a:Fin 4) (t:ℝ) (u v:HT):
    inner ℂ (hPlaneTurn a t u) (hPlaneTurn a t v)=inner ℂ u v:=by
  rw [PiLp.inner_apply,PiLp.inner_apply]
  change (∑ij:Idx,inner ℂ (coords (hPlaneTurn a t u) ij) (coords (hPlaneTurn a t v) ij))=
    ∑ij:Idx,inner ℂ (coords u ij) (coords v ij)
  have E (w:HT) (ij:Idx):coords (hPlaneTurn a t w) ij=
      matrixAct (tensorMatrix a t) (fun uv=>scalarGradeTurn a t (coords w uv)) ij:=by
    rw [hPlane_coordinate]
    unfold matrixAct
    rw [Fintype.sum_prod_type]
    rfl
  simp only [E]
  rw [matrix_pair_preserved _ (tensor_matrix_gram a t)]
  simp only [actual_scalar_grade_turn_pair]

end D4FluxActualTensorCartanHaarUnitary
#print axioms AdS4CFT3.D4FluxActualTensorCartanHaarUnitary.actual_tensor_plane_unitary
