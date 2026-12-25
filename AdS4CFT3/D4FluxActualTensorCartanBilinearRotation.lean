import AdS4CFT3.D4FluxActualTensorCartanPlaneAction
import AdS4CFT3.D4FluxActualCartanNullVectorHaarGram
import AdS4CFT3.D4FluxActualNullScalarCartanLaplacian
import AdS4CFT3.D4FluxActualTensorHopfOrthogonal
import AdS4CFT3.D4FluxActualHaarDeckProjection

/-! # True one-plane bilinear orthogonality of the actual coframe

The physical tensor trace and divergence contract the
complex-bilinear Euclidean metric. Its genuine null coframe
Gram is 2 times the dual-slot permutation, and dual slots
have opposite weight in every Cartan plane. Thus every
independent plane rotation preserves the original actual
bilinear metric, not merely its Hermitian norm. This gives
the exact Cartesian orthogonal contraction for the actual
polynomial differential maps.
-/
noncomputable section
namespace AdS4CFT3.D4FluxActualTensorCartanBilinearRotation
open D4FluxActualTensorCartanPlaneAction (planeEntry)
open D4FluxActualTensorHopfOrthogonal (dot dot_basis dot_add_left dot_add_right dot_smul_left dot_smul_right)
open D4FluxActualCartanNullVectorHaarGram (actual_null_cov_entry)
open D4FluxActualNullScalarCartanLaplacian (true_bilinear_null)
open D4FluxActualNullCoframeTransform (Coframe realCov nullCov nullCobasis nullCobasis_apply)
open D4FluxActualCartanVectorPlaneCovector (planeCovTurn planeCov_null)
open D4FluxActualFockPlaneWeights (slotPlaneWeight)
open D4FluxActualSpinPlanePolynomialCharge (dual_plane_weight)
open D4FluxRaritaHopfNullClifford (dual)
open D4FluxActualFormCircleCharacter (phase)
open D4FluxActualHaarDeckProjection (phase_reciprocal)
open D4FluxAmbientFormOscillator (Axis)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 100000

theorem genuine_dot_null (i j:Axis):dot (nullCov i) (nullCov j)=if j=dual i then 2 else 0:=by
  unfold dot
  simp only [actual_null_cov_entry,true_bilinear_null]

theorem genuine_null_plane_dot (a:Fin 4) (t:ℝ) (i j:Axis):
    dot (planeCovTurn a t (nullCov i)) (planeCovTurn a t (nullCov j))=dot (nullCov i) (nullCov j):=by
  rw [planeCov_null,planeCov_null,dot_smul_left,dot_smul_right,genuine_dot_null]
  by_cases h:j=dual i
  · subst j
    rw [if_pos rfl,dual_plane_weight,←mul_assoc,mul_comm (phase (slotPlaneWeight a i) t),
      phase_reciprocal,one_mul]
  · simp [h]

def bilinearDot:Coframe→ₗ[ℂ]Coframe→ₗ[ℂ]ℂ where
  toFun w:=
    { toFun:=dot w
      map_add':=dot_add_right w
      map_smul':=fun c v=>dot_smul_right c w v }
  map_add' u v:=by
    apply LinearMap.ext
    intro w
    exact dot_add_left u v w
  map_smul' c u:=by
    apply LinearMap.ext
    intro w
    exact dot_smul_left c u w

def rotatedBilinearDot (a:Fin 4) (t:ℝ):Coframe→ₗ[ℂ]Coframe→ₗ[ℂ]ℂ where
  toFun w:=(bilinearDot (planeCovTurn a t w)).comp (planeCovTurn a t)
  map_add' u v:=by
    apply LinearMap.ext
    intro w
    simp only [map_add,LinearMap.comp_apply,LinearMap.add_apply]
  map_smul' c u:=by
    apply LinearMap.ext
    intro w
    simp only [map_smul,LinearMap.comp_apply,LinearMap.smul_apply,RingHom.id_apply]

theorem true_plane_bilinear (a:Fin 4) (t:ℝ) (u v:Coframe):
    dot (planeCovTurn a t u) (planeCovTurn a t v)=dot u v:=by
  have E:rotatedBilinearDot a t=bilinearDot:=by
    apply nullCobasis.ext
    intro i
    apply nullCobasis.ext
    intro j
    simp only [nullCobasis_apply]
    exact genuine_null_plane_dot a t i j
  exact DFunLike.congr_fun (DFunLike.congr_fun E u) v

theorem actual_plane_column_orthogonal (a:Fin 4) (t:ℝ) (i j:Axis):
    (∑r:Axis,planeEntry a t r i*planeEntry a t r j)=if i=j then 1 else 0:=by
  change dot (planeCovTurn a t (realCov i)) (planeCovTurn a t (realCov j))=_
  rw [true_plane_bilinear,dot_basis]

end D4FluxActualTensorCartanBilinearRotation
#print axioms AdS4CFT3.D4FluxActualTensorCartanBilinearRotation.actual_plane_column_orthogonal
