import AdS4CFT3.D4FluxRealSpherePolynomialDensity
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Function.ContinuousMapDense

/-! # The actual S⁷ angular measure in the ambient real-coordinate model

The finite-dimensional Euclidean unit sphere with its genuine
radial Haar-to-sphere angular measure is homeomorphic to the
unit-normal subtype used by the TT polynomial evaluation. This
module transports that measure, proving finiteness and full open
support. Thus equality of continuous fields in L² is actual
pointwise equality on the physical real sphere, rather than a
quotient that might erase a mode. -/
noncomputable section
namespace AdS4CFT3.D4FluxRealSphereAngularMeasure
open D4FluxRaritaHomogeneousSphereRestriction (Sphere RealVec unit)
open D4FluxRaritaWeylCliffordAlgebra (Axis)
open MeasureTheory
abbrev Euclidean:=EuclideanSpace ℝ Axis
abbrev EUnit:=Metric.sphere (0:Euclidean) 1

def toCoord (x:EUnit):Sphere :=⟨fun i=>x.1 i,by
    have H:‖x.1‖=1:=mem_sphere_zero_iff_norm.mp x.2
    have E:=EuclideanSpace.real_norm_sq_eq x.1
    rw [H] at E
    change (∑i,(x.1 i)^2)=1
    linarith⟩
def fromCoord (y:Sphere):EUnit:=⟨WithLp.toLp 2 y.1,by
    apply mem_sphere_zero_iff_norm.mpr
    have E:=EuclideanSpace.real_norm_sq_eq (WithLp.toLp 2 y.1)
    change ‖WithLp.toLp 2 y.1‖^2=(∑i,y.1 i^2) at E
    have Y:(∑i,y.1 i^2)=1:=y.2
    rw [Y] at E
    nlinarith [norm_nonneg (WithLp.toLp 2 y.1)]⟩
def coordinateHomeo:EUnit≃ₜ Sphere where
  toFun:=toCoord
  invFun:=fromCoord
  left_inv x:=rfl
  right_inv y:=rfl
  continuous_toFun:=((PiLp.homeomorph 2 (fun _:Axis=>ℝ)).continuous.comp continuous_subtypeVal).subtype_mk (fun x=>(toCoord x).2)
  continuous_invFun:=((PiLp.homeomorph 2 (fun _:Axis=>ℝ)).symm.continuous.comp continuous_subtypeVal).subtype_mk (fun y=>(fromCoord y).2)

def angular:Measure Sphere:=Measure.map coordinateHomeo (volume : Measure Euclidean).toSphere
instance :IsFiniteMeasure angular:=Measure.isFiniteMeasure_map _ _
instance :angular.IsOpenPosMeasure:=
  coordinateHomeo.continuous.isOpenPosMeasure_map coordinateHomeo.surjective
instance :angular.WeaklyRegular:=by
  unfold angular
  infer_instance
abbrev HilbScalar:=Lp ℂ 2 angular

def embed:C(Sphere,ℂ)→L[ℂ] HilbScalar:=ContinuousMap.toLp 2 angular ℂ
theorem embed_inj:Function.Injective embed:=ContinuousMap.toLp_injective angular
theorem embed_dense:DenseRange embed:=ContinuousMap.toLp_denseRange ℂ angular ℂ (by norm_num)
end D4FluxRealSphereAngularMeasure
#print axioms AdS4CFT3.D4FluxRealSphereAngularMeasure.embed_inj
