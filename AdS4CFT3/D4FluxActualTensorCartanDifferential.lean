import AdS4CFT3.D4FluxActualTensorCartanContractions
import AdS4CFT3.D4FluxActualTensorHarmonicCoordinates

/-! # True individual Cartan differential covariance and harmonic stability

The actual polynomial derivative chain and the genuine
bilinear contraction give the actual scalar Laplace, Euler,
and tensor divergence intertwiners for each plane separately.
These preserve the original homogeneous harmonic symmetric
tracefree and divergencefree subspaces as well as the true
TT constraint. Thus restricting physical rank maps to a full
four-character sector is justified by actual covariance.
-/
noncomputable section
namespace AdS4CFT3.D4FluxActualTensorCartanDifferential
open D4FluxAmbientFormOscillator (Axis)
open D4FluxActualAmbientExteriorForms (P)
open D4FluxActualTensorPolynomialTT
open D4FluxActualTensorVectorHarmonic
open D4FluxActualScalarPlaneRotation (planePoly)
open D4FluxActualTensorCartanPlaneAction (planeEntry tensorPlaneTurn)
open D4FluxActualTensorCartanVectorAction (vectorPlaneTurn)
open D4FluxActualTensorCartanCoordinate (actual_plane_polynomial actual_plane_chain)
open D4FluxActualTensorCartanContractions
open D4FluxRaritaActualEulerHomogeneity (scalarEuler)
open MvPolynomial (C X pderiv pderiv_C_mul smul_eq_C_mul)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 130000

theorem actual_plane_tensor_div (a:Fin 4) (t:ℝ) (T:Field) (j:Axis):
    divergence (tensorPlaneTurn a t T) j=vectorPlaneTurn a t (fun i=>divergence T i) j:=by
  simp only [divergence,tensorPlaneTurn,vectorPlaneTurn,map_sum,pderiv_C_mul,actual_plane_chain,Finset.mul_sum]
  calc
    _=∑i:Axis,∑u:Axis,∑v:Axis,∑c:Axis,
        R a t j v*(R a t i u*R a t i c*planePoly a t (pderiv c (T (u,v)))):=by
      apply Finset.sum_congr rfl;intro i _
      apply Finset.sum_congr rfl;intro u _
      apply Finset.sum_congr rfl;intro v _
      apply Finset.sum_congr rfl;intro c _
      simp only [R,map_mul]
      ring
    _=∑v:Axis,∑i:Axis,∑u:Axis,∑c:Axis,
        R a t j v*(R a t i u*R a t i c*planePoly a t (pderiv c (T (u,v)))):=by
      calc
        _=∑i:Axis,∑v:Axis,∑u:Axis,∑c:Axis,
          R a t j v*(R a t i u*R a t i c*planePoly a t (pderiv c (T (u,v)))):=by
          apply Finset.sum_congr rfl;intro i _
          rw [Finset.sum_comm]
        _=_:=by rw [Finset.sum_comm]
    _=∑v:Axis,R a t j v*(∑i:Axis,∑u:Axis,∑c:Axis,
        R a t i u*R a t i c*planePoly a t (pderiv c (T (u,v)))):=by
      simp only [Finset.mul_sum]
    _=_:=by
      apply Finset.sum_congr rfl
      intro v _
      rw [contract_pair a t (fun u c=>planePoly a t (pderiv c (T (u,v))))]
      simp only [R,Finset.mul_sum]

theorem actual_plane_scalar_lap (a:Fin 4) (t:ℝ) (f:P):scalarLap (planePoly a t f)=planePoly a t (scalarLap f):=by
  simp only [scalarLap_apply,map_sum,actual_plane_chain,pderiv_C_mul,Finset.mul_sum]
  calc
    _=∑i:Axis,∑u:Axis,∑v:Axis,R a t i u*R a t i v*planePoly a t (pderiv v (pderiv u f)):=by
      apply Finset.sum_congr rfl;intro i _
      apply Finset.sum_congr rfl;intro u _
      apply Finset.sum_congr rfl;intro v _
      simp only [R,mul_assoc]
    _=_:=contract_pair a t _

theorem actual_plane_scalar_euler (a:Fin 4) (t:ℝ) (f:P):
    scalarEuler (planePoly a t f)=planePoly a t (scalarEuler f):=by
  simp only [scalarEuler,actual_plane_chain,map_sum,map_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [actual_plane_polynomial,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem actual_plane_scalar_harmonic (a:Fin 4) (t:ℝ) {n:ℕ} {f:P} (H:scalarHarmonic n f):
    scalarHarmonic n (planePoly a t f):=by
  constructor
  · rw [actual_plane_scalar_euler,H.1,map_smul]
  · rw [actual_plane_scalar_lap,H.2,map_zero]

theorem actual_plane_vector_harmonic (a:Fin 4) (t:ℝ) {n:ℕ} {v:VecField} (H:vH n v):
    vH n (vectorPlaneTurn a t v):=by
  intro i
  apply h_sum;intro j _
  rw [←smul_eq_C_mul]
  exact h_smul _ (actual_plane_scalar_harmonic a t (H j))

theorem actual_plane_tensor_harmonic (a:Fin 4) (t:ℝ) {n:ℕ} {T:Field}
    (H:tensorHarmonic n T):tensorHarmonic n (tensorPlaneTurn a t T):=by
  intro ij
  unfold tensorPlaneTurn
  apply h_sum;intro i _
  apply h_sum;intro j _
  rw [←smul_eq_C_mul]
  exact h_smul _ (actual_plane_scalar_harmonic a t (H (i,j)))

theorem actual_plane_tensor_TT (a:Fin 4) (t:ℝ) {n:ℕ} {T:Field}
    (H:tensorTT n T):tensorTT n (tensorPlaneTurn a t T):=by
  refine ⟨actual_plane_tensor_harmonic a t H.1,actual_plane_tensor_symmetric a t H.2.1,?_,?_⟩
  · rw [actual_plane_tensor_trace,H.2.2.1,map_zero]
  · intro j
    rw [actual_plane_tensor_normal]
    simp only [vectorPlaneTurn,H.2.2.2,map_zero,mul_zero,Finset.sum_const_zero]

end D4FluxActualTensorCartanDifferential
#print axioms AdS4CFT3.D4FluxActualTensorCartanDifferential.actual_plane_tensor_TT
#print axioms AdS4CFT3.D4FluxActualTensorCartanDifferential.actual_plane_tensor_div
