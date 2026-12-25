import AdS4CFT3.D4FluxWeakTTPhysicalTowerConverse
import AdS4CFT3.D4FluxRaritaHopfVectorTransform

/-! # The actual null vector basis on the physical spinor-vector L² space

The CP52 null basis matrices U and V act on the eight Hilbert-valued
ambient vector components, not just on a symbolic mode table.
Their exact matrix inverses induce a bounded invertible linear map
between two coordinate descriptions of the same angular Hilbert
space. Polynomial substitution and vector lift commute with
this Hilbert transport, so charge-selected polynomial coefficients
can be compared with true Cartesian physical KK eigenfunctions. -/
noncomputable section
namespace AdS4CFT3.D4FluxHopfPhysicalHilbertBasis
open D4FluxRaritaWeylCliffordAlgebra (Axis)
open D4FluxRaritaActualPolynomialOps (F)
open D4FluxOrdinarySphereHilbertCore (Hilb project)
open D4FluxOrdinarySphereContinuousCore (evF)
open D4FluxWeakTTActualHilbertReduction (H hEquiv)
open D4FluxWeakTTModeTangency (vectorRep)
open D4FluxRaritaHopfBasisTransform (U V inverse_vector toCart fromCart)
open D4FluxRaritaHopfPolynomialSlash (inverse_right)
open D4FluxRaritaHopfPolynomialDirac (liftSubst)
open D4FluxRaritaHopfVectorTransform (vectorLift back vector_back)

def coordEquiv:H≃L[ℂ] (Axis→Hilb):=PiLp.continuousLinearEquiv 2 ℂ _
def cartMap:H→L[ℂ] H:=
  coordEquiv.symm.toContinuousLinearMap.comp ((ContinuousLinearMap.pi
    fun a=>∑i:Axis,U a i • ContinuousLinearMap.proj i).comp coordEquiv.toContinuousLinearMap)
def nullMap:H→L[ℂ] H:=
  coordEquiv.symm.toContinuousLinearMap.comp ((ContinuousLinearMap.pi
    fun i=>∑a:Axis,V i a • ContinuousLinearMap.proj a).comp coordEquiv.toContinuousLinearMap)

theorem cart_component (v:H) (a:Axis):
    hEquiv (cartMap v) a=∑i:Axis,U a i • hEquiv v i:=by
  change (∑i:Axis,U a i • ContinuousLinearMap.proj i) (hEquiv v)=_
  simp
theorem null_component (v:H) (i:Axis):
    hEquiv (nullMap v) i=∑a:Axis,V i a • hEquiv v a:=by
  change (∑a:Axis,V i a • ContinuousLinearMap.proj a) (hEquiv v)=_
  simp
theorem null_cart (v:H):nullMap (cartMap v)=v:=by
  apply hEquiv.injective
  funext i
  rw [null_component]
  simp only [cart_component]
  exact inverse_vector (hEquiv v) i
theorem cart_null (v:H):cartMap (nullMap v)=v:=by
  apply hEquiv.injective
  funext a
  rw [cart_component]
  simp only [null_component,Finset.smul_sum,smul_smul]
  rw [Finset.sum_comm]
  simp_rw [←Finset.sum_smul,inverse_right]
  simp [ite_smul]
def basis:H≃L[ℂ] H where
  toLinearEquiv:=
    { cartMap.toLinearMap with invFun:=nullMap,left_inv:=null_cart,right_inv:=cart_null }
  continuous_toFun:=cartMap.continuous
  continuous_invFun:=nullMap.continuous

/-- Coefficients in the null basis are still evaluated on the same
real sphere, after its independent complex linear substitution. -/
def nullRep (b:Bool) (w:Axis→F):H:=vectorRep b (fun i=>liftSubst (w i))
theorem vector_intertwines (b:Bool) (w:Axis→F):
    cartMap (nullRep b w)=vectorRep b (vectorLift w):=by
  apply hEquiv.injective
  funext a
  rw [cart_component]
  change (∑i:Axis,U a i • project b (evF (liftSubst (w i))))=
    project b (evF (vectorLift w a))
  rw [vectorLift,toCart,map_sum,map_sum]
  simp only [map_smul]
theorem back_intertwines (b:Bool) (w:Axis→F):
    nullMap (vectorRep b w)=nullRep b (back w):=by
  rw [←vector_back w,←vector_intertwines,null_cart]
  rw [vector_back]
end D4FluxHopfPhysicalHilbertBasis
#print axioms AdS4CFT3.D4FluxHopfPhysicalHilbertBasis.vector_intertwines
#print axioms AdS4CFT3.D4FluxHopfPhysicalHilbertBasis.back_intertwines
