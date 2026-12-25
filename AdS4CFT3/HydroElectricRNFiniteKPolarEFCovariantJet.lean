import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Data.Complex.Basic
import Mathlib.Tactic.Ring
/-!
# Full arbitrary-matrix curvature and Einstein-Maxwell variations

This kernel uses the complete metric inverse; neither the
background matrix nor the perturbation is assumed diagonal.
All coordinate partials of metric and varied metric are retained.
The varied inverse includes the metric value perturbation, and
its coordinate derivative is the full differentiated inverse
identity. This is essential in a null EF chart.
-/
noncomputable section
open BigOperators
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.Polar.EFCovariant

abbrev I:=Fin 4
abbrev Tensor:=I→I→ℂ
abbrev D1:=I→Tensor
abbrev D2:=I→D1

def mm (X Y:Tensor) (i j:I):ℂ:=∑l:I,X i l*Y l j
def trans (X:Tensor):Tensor:=fun i j=>X j i
def trace (X:Tensor):ℂ:=∑i:I,X i i

lemma mm_assoc (X Y Z:Tensor) (i j:I):
    mm (mm X Y) Z i j=mm X (mm Y Z) i j:=by
  unfold mm
  simp_rw [Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro l _
  ring

structure MetricJet where
  g:Tensor
  W:Tensor
  d:D1
  dd:D2

structure VariationJet where
  h:Tensor
  d:D1
  dd:D2

/-- Exact algebraic first variation of the inverse matrix. -/
def inverseVar (g:MetricJet) (h:VariationJet):Tensor:=
  fun i j=> -mm (mm g.W h.h) g.W i j

/-- Coordinate derivative of the actual background inverse. -/
def inverseD (g:MetricJet) (a:I):Tensor:=
  fun i j=> -mm (mm g.W (g.d a)) g.W i j

/-- Coordinate derivative of the inverse variation, including
both variations of the mixed inverse factors. -/
def inverseVarD (g:MetricJet) (h:VariationJet) (a:I):Tensor:=
  let Wδ:=inverseVar g h
  fun i j=> -(mm (mm Wδ (g.d a)) g.W i j+
    mm (mm g.W (h.d a)) g.W i j+
    mm (mm g.W (g.d a)) Wδ i j)

def lower (d:D1) (i j k:I):ℂ:=(d j i k+d k i j-d i j k)/2

def lowerD (dd:D2) (a i j k:I):ℂ:=
  (dd a j i k+dd a k i j-dd a i j k)/2

def gamma (g:MetricJet) (i j k:I):ℂ:=∑l:I,g.W i l*lower g.d l j k

def gammaD (g:MetricJet) (a i j k:I):ℂ:=
  ∑l:I,(inverseD g a i l*lower g.d l j k+g.W i l*lowerD g.dd a l j k)

def gammaVar (g:MetricJet) (h:VariationJet) (i j k:I):ℂ:=
  ∑l:I,(inverseVar g h i l*lower g.d l j k+g.W i l*lower h.d l j k)

def gammaVarD (g:MetricJet) (h:VariationJet) (a i j k:I):ℂ:=
  ∑l:I,(inverseVarD g h a i l*lower g.d l j k+
    inverseVar g h i l*lowerD g.dd a l j k+
    inverseD g a i l*lower h.d l j k+
    g.W i l*lowerD h.dd a l j k)

/-- Covariant Ricci tensor, with the coordinate-differentiated
full connection and all quadratic contractions. -/
def Ric (g:MetricJet) (i j:I):ℂ:=
  ∑l:I,(gammaD g l l i j-gammaD g j l i l+
    ∑m:I,(gamma g l l m*gamma g m i j-gamma g l j m*gamma g m i l))

def RicVar (g:MetricJet) (h:VariationJet) (i j:I):ℂ:=
  ∑l:I,(gammaVarD g h l l i j-gammaVarD g h j l i l+
    ∑m:I,((gammaVar g h l l m*gamma g m i j+gamma g l l m*gammaVar g h m i j)-
      (gammaVar g h l j m*gamma g m i l+gamma g l j m*gammaVar g h m i l)))

def squareF (W F:Tensor):ℂ:=trace (mm (mm (mm (trans F) W) F) W)

def squareFVar (g:MetricJet) (h:VariationJet) (F D:Tensor):ℂ:=
  let V:=inverseVar g h
  trace (mm (mm (mm (trans D) g.W) F) g.W)+
  trace (mm (mm (mm (trans F) V) F) g.W)+
  trace (mm (mm (mm (trans F) g.W) D) g.W)+
  trace (mm (mm (mm (trans F) g.W) F) V)

def stress (g:MetricJet) (F:Tensor) (i j:I):ℂ:=
  mm (mm F g.W) (trans F) i j-g.g i j*squareF g.W F/4

def stressVar (g:MetricJet) (h:VariationJet) (F D:Tensor) (i j:I):ℂ:=
  mm (mm D g.W) (trans F) i j+
  mm (mm F (inverseVar g h)) (trans F) i j+
  mm (mm F g.W) (trans D) i j-
  h.h i j*squareF g.W F/4-g.g i j*squareFVar g h F D/4

/-- Variation of the trace-reversed Einstein equation in AdS4,
using the physical scaled potential F=μ F_original and a=μ². -/
def EinsteinVar (a:ℂ) (g:MetricJet) (h:VariationJet) (F D:Tensor) (i j:I):ℂ:=
  RicVar g h i j+3*h.h i j-2/a*stressVar g h F D i j

end AdS4CFT3.Planar.Hydro.FiniteKStability.Polar.EFCovariant
