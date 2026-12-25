import AdS4CFT3.D4FluxActualTensorCartanPlaneAction
import AdS4CFT3.D4FluxActualTensorHopfCoordinate

/-! # True single-plane coordinate substitution and polynomial chain rule

There is no independent choice of rotation of the two tensor
slots versus the base. The actual null coframe and actual null
coordinate polynomials carry identical one-plane phase. The
linear covector-to-coordinate map thus intertwines them and
gives the real Cartesian polynomial substitution and its true
derivative chain rule on the entire polynomial algebra.
-/
noncomputable section
namespace AdS4CFT3.D4FluxActualTensorCartanCoordinate
open D4FluxAmbientFormOscillator (Axis)
open D4FluxActualAmbientExteriorForms (P)
open D4FluxActualNullCoframeTransform
  (Coframe nullCov realCov nullCobasis nullCobasis_apply nullify nullify_map nullX)
open D4FluxActualCartanVectorPlaneCovector (planeCovTurn planeCov_null)
open D4FluxActualScalarPlaneRotation (planePoly planePoly_C planePoly_null)
open D4FluxActualTensorCartanPlaneAction (planeEntry)
open D4FluxActualTensorHopfCoordinate (realCov_poly)
open MvPolynomial
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 100000

def coordinateOfCov:Coframe→ₗ[ℂ]P where
  toFun w:=∑i:Axis,C (w i)*X i
  map_add' u v:=by simp [map_add,add_mul,Finset.sum_add_distrib]
  map_smul' r v:=by
    simp only [Pi.smul_apply,smul_eq_mul,map_mul,←Finset.mul_sum,smul_eq_C_mul,mul_assoc,RingHom.id_apply]

theorem coordinate_real (i:Axis):coordinateOfCov (realCov i)=X i:=realCov_poly i
theorem coordinate_null (i:Axis):coordinateOfCov (nullCov i)=nullX i:=by
  unfold nullCov nullX
  rw [nullify_map]
  congr 1
  exact funext coordinate_real

theorem actual_coordinate_cov_intertwines (a:Fin 4) (t:ℝ) (w:Coframe):
    planePoly a t (coordinateOfCov w)=coordinateOfCov (planeCovTurn a t w):=by
  have E:(planePoly a t).toLinearMap.comp coordinateOfCov=coordinateOfCov.comp (planeCovTurn a t):=by
    apply nullCobasis.ext
    intro i
    simp only [LinearMap.comp_apply,nullCobasis_apply,coordinate_null,planePoly_null,planeCov_null,map_smul]
    exact planePoly_null a t i
  exact DFunLike.congr_fun E w

theorem actual_plane_polynomial (a:Fin 4) (t:ℝ) (j:Axis):
    planePoly a t (X j)=∑i:Axis,C (planeEntry a t i j)*X i:=by
  rw [←coordinate_real,actual_coordinate_cov_intertwines]
  rfl

theorem actual_plane_derivative_coordinate (a:Fin 4) (t:ℝ) (i j:Axis):
    pderiv i (planePoly a t (X j))=C (planeEntry a t i j):=by
  rw [actual_plane_polynomial,map_sum]
  simp only [pderiv_C_mul,pderiv_X,Pi.single_apply]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ h;simp [h]
  · simp

theorem actual_plane_chain (a:Fin 4) (t:ℝ) (i:Axis) (f:P):
    pderiv i (planePoly a t f)=∑j:Axis,C (planeEntry a t i j)*planePoly a t (pderiv j f):=by
  induction f using MvPolynomial.induction_on with
  | C r=>simp [planePoly_C]
  | add f g hf hg=>
    simp only [map_add,hf,hg,mul_add,Finset.sum_add_distrib]
  | mul_X f j hf=>
    simp only [map_mul,pderiv_mul,hf,actual_plane_derivative_coordinate,pderiv_X,Pi.single_apply,
      map_add,mul_add,Finset.sum_add_distrib]
    have E:(∑k:Axis,C (planeEntry a t i k)*planePoly a t (pderiv k f))*planePoly a t (X j)=
        ∑k:Axis,C (planeEntry a t i k)*(planePoly a t (pderiv k f)*planePoly a t (X j)):=by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl;intro k _;ring
    rw [E]
    have F:(∑k:Axis,C (planeEntry a t i k)*(planePoly a t f*planePoly a t (if j=k then 1 else 0)))=
        planePoly a t f*C (planeEntry a t i j):=by
      rw [Finset.sum_eq_single j]
      · simp [mul_comm]
      · intro k _ h;simp [h,Ne.symm h]
      · simp
    rw [F]

end D4FluxActualTensorCartanCoordinate
#print axioms AdS4CFT3.D4FluxActualTensorCartanCoordinate.actual_plane_chain
