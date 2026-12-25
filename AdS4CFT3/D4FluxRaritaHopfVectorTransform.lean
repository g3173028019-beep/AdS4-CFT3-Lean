import AdS4CFT3.D4FluxRaritaHopfPolynomialProjection
import AdS4CFT3.D4FluxRaritaHopfPolynomialSlash
import AdS4CFT3.D4FluxRaritaPolynomialGrades

/-! # Actual all-level vector polynomial change of coordinates

The vector index must be transformed in addition to the polynomial
argument. The invertible U and V matrices act on vector components,
and the checked substitution acts on the polynomial entries. The
Euler operator and the actual ambient Dirac intertwine componentwise,
while the original vector tangency becomes Σ_i z_i W_i. The
construction identifies the full Cartesian tangency map with the
null-coordinate one used for Hopf charge projections. -/
noncomputable section
namespace AdS4CFT3.D4FluxRaritaHopfVectorTransform
open D4FluxRaritaActualPolynomialOps (F actual dp x_apply)
open D4FluxRaritaHopfPolynomialCoordinates
open D4FluxRaritaHopfPolynomialDirac
open D4FluxRaritaHopfPolynomialSlash (right_inverse_poly inverse_right)
open D4FluxRaritaHopfPolynomialProjection (nullTangent)
open D4FluxRaritaHopfBasisTransform
open D4FluxChiralRaritaTwoFormRank (Axis)
open D4FluxEightCliffordChiralRealization (Ket)
open D4FluxRaritaWeylCliffordAlgebra (D Euler Euler_apply tangency)
open D4FluxRaritaPolynomialGrades (mono hom)
open MvPolynomial

def unlift:F→ₗ[ℂ] F where
  toFun f c b:=unsubst (f c b)
  map_add' f h:=by funext c b;simp [map_add]
  map_smul' r f:=by funext c b;simp [map_smul]
theorem lift_unlift (f:F):liftSubst (unlift f)=f:=by
  funext c b
  exact right_inverse_poly _
theorem unlift_lift (f:F):unlift (liftSubst f)=f:=by
  funext c b
  exact inverse_poly _
theorem column_coord (i:Axis) (f:F):
    (∑a:Axis,U a i • actual.X a (liftSubst f))=liftSubst (actual.X i f):=by
  funext c b
  simp only [Finset.sum_apply,Pi.smul_apply,actual,x_apply,lift_apply,
    MvPolynomial.smul_eq_C_mul,map_mul,substitute_X]
  rw [show (∑a:Axis,C (U a i)*(X a*substitute (f c b)))=
      (∑a:Axis,C (U a i)*X a)*substitute (f c b) by
    rw [Finset.sum_mul];apply Finset.sum_congr rfl;intro a _;ring]
  rfl
theorem Euler_intertwiner (f:F):Euler actual (liftSubst f)=liftSubst (Euler actual f):=by
  calc
    _=∑a:Axis,∑i:Axis,U a i • actual.X a (liftSubst (dp i f)):=by
      rw [Euler_apply]
      change (∑a:Axis,actual.X a (dp a (liftSubst f)))=_
      simp only [dp_chain,map_sum,map_smul]
    _=∑i:Axis,∑a:Axis,U a i • actual.X a (liftSubst (dp i f)):=Finset.sum_comm
    _=_:=by
      simp only [column_coord,Euler_apply,map_sum]
      rfl
def vectorLift (w:Axis→F) (a:Axis):F:=toCart (fun i=>liftSubst (w i)) a
def back (w:Axis→F) (i:Axis):F:=unlift (fromCart w i)
theorem vectorLift_inj:Function.Injective vectorLift:=by
  intro w v H
  have h:=toCart_injective H
  funext i
  exact lift_injective (congrFun h i)
theorem from_to_right (w:Axis→F) (a:Axis):toCart (fromCart w) a=w a:=by
  simp only [toCart,fromCart,Finset.smul_sum,smul_smul]
  rw [Finset.sum_comm]
  simp_rw [←Finset.sum_smul,inverse_right]
  simp [ite_smul]
theorem vector_back (w:Axis→F):vectorLift (back w)=w:=by
  funext a
  simp only [vectorLift,back,lift_unlift,from_to_right]

theorem tangent_intertwiner (w:Axis→F):tangency actual (vectorLift w)=liftSubst (nullTangent w):=by
  calc
    _=∑a:Axis,∑i:Axis,U a i • actual.X a (liftSubst (w i)):=by
      simp only [tangency,vectorLift,toCart,map_sum,map_smul]
    _=∑i:Axis,∑a:Axis,U a i • actual.X a (liftSubst (w i)):=Finset.sum_comm
    _=liftSubst (∑i:Axis,actual.X i (w i)):=by simp only [column_coord,map_sum]
    _=_:=by congr 1
theorem D_vector (w:Axis→F) (a:Axis):
    D actual (vectorLift w a)=vectorLift (fun i=>nullD (w i)) a:=by
  simp only [vectorLift,toCart,map_sum,map_smul,D_intertwiner]
theorem Euler_vector (w:Axis→F) (a:Axis):
    Euler actual (vectorLift w a)=vectorLift (fun i=>Euler actual (w i)) a:=by
  simp only [vectorLift,toCart,map_sum,map_smul,Euler_intertwiner]
theorem vector_zero:vectorLift (0:Axis→F)=0:=by
  funext a;simp [vectorLift,toCart,map_zero]
theorem vector_smul (r:ℂ) (w:Axis→F):vectorLift (r • w)=r • vectorLift w:=by
  funext a
  simp only [vectorLift,toCart,Pi.smul_apply,map_smul,Finset.smul_sum]
  apply Finset.sum_congr rfl;intro i _;rw [smul_comm]

theorem back_mono (d:ℂ) (w:Axis→F) (h:∀a,mono actual d (w a)):
    ∀i,hom actual d (back w i) ∧nullD (back w i)=0:=by
  have H:vectorLift (fun i=>Euler actual (back w i))=vectorLift (d • back w):=by
    funext a
    rw [←Euler_vector,vector_back,vector_smul,vector_back]
    exact (h a).1
  have E:=vectorLift_inj H
  have Z:vectorLift (fun i=>nullD (back w i))=vectorLift 0:=by
    funext a
    rw [←D_vector,vector_back,vector_zero]
    exact (h a).2
  have F:=vectorLift_inj Z
  exact fun i=>⟨congrFun E i,congrFun F i⟩
end AdS4CFT3.D4FluxRaritaHopfVectorTransform
#print axioms AdS4CFT3.D4FluxRaritaHopfVectorTransform.tangent_intertwiner
#print axioms AdS4CFT3.D4FluxRaritaHopfVectorTransform.back_mono
