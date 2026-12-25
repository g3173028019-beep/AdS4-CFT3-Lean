import AdS4CFT3.D4FluxActualTensorCartanBilinearRotation
import AdS4CFT3.D4FluxActualTensorCartanCoordinate
import AdS4CFT3.D4FluxActualTensorCartanVectorAction
import AdS4CFT3.D4FluxActualTensorVectorHarmonic

/-! # Genuine trace, normal, and vector divergence of individual plane fields

The literal polynomial trace and normal contractions of the
actual two-slot tensor intertwine single real plane pullback.
Likewise the actual vector divergence intertwines scalar
pullback, using the same real polynomial derivative matrix
and the genuine column-orthogonality. No harmonic rank
or abstract covariant transformation is presumed.
-/
noncomputable section
namespace AdS4CFT3.D4FluxActualTensorCartanContractions
open D4FluxAmbientFormOscillator (Axis)
open D4FluxActualAmbientExteriorForms (P)
open D4FluxActualTensorPolynomialTT
open D4FluxActualTensorVectorHarmonic
open D4FluxActualScalarPlaneRotation (planePoly planePoly_C)
open D4FluxActualTensorCartanPlaneAction (planeEntry tensorPlaneTurn)
open D4FluxActualTensorCartanVectorAction (vectorPlaneTurn)
open D4FluxActualTensorCartanCoordinate (actual_plane_polynomial actual_plane_chain)
open D4FluxActualTensorCartanBilinearRotation (actual_plane_column_orthogonal)
open MvPolynomial
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 130000

def R (a:Fin 4) (t:ℝ) (i j:Axis):P:=C (planeEntry a t i j)

theorem contract (a:Fin 4) (t:ℝ) (i j:Axis):
    (∑r:Axis,R a t r i*R a t r j)=if i=j then 1 else 0:=by
  simp only [R,←map_mul,←map_sum,actual_plane_column_orthogonal]
  split_ifs <;>simp

theorem contract_pair (a:Fin 4) (t:ℝ) (F:Axis→Axis→P):
    (∑i:Axis,∑j:Axis,∑k:Axis,R a t i j*R a t i k*F j k)=∑j:Axis,F j j:=by
  rw [Finset.sum_comm]
  congr 1
  funext j
  rw [Finset.sum_comm]
  simp only [←Finset.sum_mul,contract]
  rw [Finset.sum_eq_single j]
  · simp
  · intro k _ h;simp [Ne.symm h]
  · simp

theorem actual_plane_vector_normal (a:Fin 4) (t:ℝ) (v:VecField):
    vN (vectorPlaneTurn a t v)=planePoly a t (vN v):=by
  simp only [vN,vectorPlaneTurn,R,map_sum,map_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [actual_plane_polynomial,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem actual_plane_vector_div (a:Fin 4) (t:ℝ) (v:VecField):
    vD (vectorPlaneTurn a t v)=planePoly a t (vD v):=by
  simp only [vD,vectorPlaneTurn,map_sum,pderiv_C_mul,actual_plane_chain,Finset.mul_sum]
  rw [←contract_pair a t (fun j k=>planePoly a t (pderiv k (v j)))]
  apply Finset.sum_congr rfl;intro i _
  apply Finset.sum_congr rfl;intro j _
  apply Finset.sum_congr rfl;intro k _
  simp only [R,mul_assoc]

theorem actual_plane_tensor_trace (a:Fin 4) (t:ℝ) (T:Field):
    traceField (tensorPlaneTurn a t T)=planePoly a t (traceField T):=by
  simp only [traceField,tensorPlaneTurn,map_sum,map_mul]
  exact contract_pair a t (fun j k=>planePoly a t (T (j,k)))

theorem actual_plane_tensor_normal (a:Fin 4) (t:ℝ) (T:Field) (j:Axis):
    normal (tensorPlaneTurn a t T) j=vectorPlaneTurn a t (fun i=>normal T i) j:=by
  simp only [normal,tensorPlaneTurn,vectorPlaneTurn,map_sum,map_mul,Finset.mul_sum]
  trans ∑b:Axis,∑c:Axis,∑i:Axis,R a t j b*(R a t i c*X i)*planePoly a t (T (c,b))
  · calc
      _=∑c:Axis,∑i:Axis,∑b:Axis,X i*(C (planeEntry a t i c*planeEntry a t j b)*planePoly a t (T (c,b))):=by
        rw [Finset.sum_comm]
        simp only [map_mul]
      _=∑c:Axis,∑b:Axis,∑i:Axis,X i*(C (planeEntry a t i c*planeEntry a t j b)*planePoly a t (T (c,b))):=by
        apply Finset.sum_congr rfl;intro c _
        rw [Finset.sum_comm]
      _=∑b:Axis,∑c:Axis,∑i:Axis,R a t j b*(R a t i c*X i)*planePoly a t (T (c,b)):=by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl;intro c _
        apply Finset.sum_congr rfl;intro b _
        apply Finset.sum_congr rfl;intro i _
        unfold R
        simp only [map_mul]
        ring
  · apply Finset.sum_congr rfl;intro b _
    apply Finset.sum_congr rfl;intro c _
    rw [actual_plane_polynomial]
    simp only [Finset.sum_mul,Finset.mul_sum]
    apply Finset.sum_congr rfl;intro i _
    unfold R
    ring

theorem actual_plane_tensor_symmetric (a:Fin 4) (t:ℝ) {T:Field} (S:symmetric T):
    symmetric (tensorPlaneTurn a t T):=by
  intro i j
  unfold tensorPlaneTurn
  conv_rhs=>rw [Finset.sum_comm]
  apply Finset.sum_congr rfl;intro u _
  apply Finset.sum_congr rfl;intro v _
  rw [S u v,mul_comm (planeEntry a t i u)]

end D4FluxActualTensorCartanContractions
#print axioms AdS4CFT3.D4FluxActualTensorCartanContractions.actual_plane_tensor_normal
#print axioms AdS4CFT3.D4FluxActualTensorCartanContractions.actual_plane_vector_div
