import AdS4CFT3.HydroElectricRNFiniteKPolarEFCovariantJet
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Calculus.Deriv.Linear
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Slope
/-!
# Actual differentiation of the general full-matrix curvature jet

An arbitrary differentiable amplitude family of metric jets,
with the actual inverse and the actual coordinate derivatives,
has exactly the curvature variation computed by the kernel.
This isolates the only input from coordinates: the metric and
inverse component derivatives of the amplitude family.
The proof does not rely on a diagonal metric or use gauge
covariance in place of differentiating the connection.
-/
noncomputable section
open BigOperators
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.Polar.EFCovariant

structure MetricPathAt (G:ℝ→MetricJet) (g:MetricJet) (h:VariationJet):Prop where
  atZero:G 0=g
  gD:∀i j:I,HasDerivAt (fun t=>(G t).g i j) (h.h i j) 0
  wD:∀i j:I,HasDerivAt (fun t=>(G t).W i j) (inverseVar g h i j) 0
  dD:∀a i j:I,HasDerivAt (fun t=>(G t).d a i j) (h.d a i j) 0
  ddD:∀a b i j:I,HasDerivAt (fun t=>(G t).dd a b i j) (h.dd a b i j) 0

lemma mm_derivative {X Y:ℝ→Tensor} {DX DY:Tensor}
    (A:∀i j,HasDerivAt (fun t=>X t i j) (DX i j) 0)
    (B:∀i j,HasDerivAt (fun t=>Y t i j) (DY i j) 0) (i j:I):
    HasDerivAt (fun t=>mm (X t) (Y t) i j)
      (mm DX (Y 0) i j+mm (X 0) DY i j) 0:=by
  unfold mm
  rw [←Finset.sum_add_distrib]
  apply HasDerivAt.fun_sum
  intro l _
  exact (A i l).fun_mul (B l j)

lemma mm3_derivative {X Y Z:ℝ→Tensor} {DX DY DZ:Tensor}
    (A:∀i j,HasDerivAt (fun t=>X t i j) (DX i j) 0)
    (B:∀i j,HasDerivAt (fun t=>Y t i j) (DY i j) 0)
    (C:∀i j,HasDerivAt (fun t=>Z t i j) (DZ i j) 0) (i j:I):
    HasDerivAt (fun t=>mm (mm (X t) (Y t)) (Z t) i j)
      (mm (mm DX (Y 0)) (Z 0) i j+
        mm (mm (X 0) DY) (Z 0) i j+mm (mm (X 0) (Y 0)) DZ i j) 0:=by
  have d:=mm_derivative (fun l m=>mm_derivative A B l m) C i j
  apply d.congr_deriv
  unfold mm
  simp_rw [add_mul,Finset.sum_add_distrib]

lemma lower_derivative {G:ℝ→MetricJet} {g:MetricJet} {h:VariationJet}
    (P:MetricPathAt G g h) (i j k:I):
    HasDerivAt (fun t=>lower (G t).d i j k) (lower h.d i j k) 0:=
  (((P.dD j i k).fun_add (P.dD k i j)).fun_sub (P.dD i j k)).div_const _

lemma lowerD_derivative {G:ℝ→MetricJet} {g:MetricJet} {h:VariationJet}
    (P:MetricPathAt G g h) (a i j k:I):
    HasDerivAt (fun t=>lowerD (G t).dd a i j k) (lowerD h.dd a i j k) 0:=
  (((P.ddD a j i k).fun_add (P.ddD a k i j)).fun_sub (P.ddD a i j k)).div_const _

lemma inverseD_derivative {G:ℝ→MetricJet} {g:MetricJet} {h:VariationJet}
    (P:MetricPathAt G g h) (a i j:I):
    HasDerivAt (fun t=>inverseD (G t) a i j) (inverseVarD g h a i j) 0:=by
  have D:HasDerivAt (fun t=>mm (mm (G t).W ((G t).d a)) (G t).W i j)
      (mm (mm (inverseVar g h) ((G 0).d a)) (G 0).W i j+
        mm (mm (G 0).W (h.d a)) (G 0).W i j+
        mm (mm (G 0).W ((G 0).d a)) (inverseVar g h) i j) 0:=
    mm3_derivative P.wD (P.dD a) P.wD i j
  rw [P.atZero] at D
  exact D.neg

lemma gamma_derivative {G:ℝ→MetricJet} {g:MetricJet} {h:VariationJet}
    (P:MetricPathAt G g h) (i j k:I):
    HasDerivAt (fun t=>gamma (G t) i j k) (gammaVar g h i j k) 0:=by
  unfold gamma gammaVar
  apply HasDerivAt.fun_sum
  intro l _
  have D:HasDerivAt (fun t=>(G t).W i l*lower (G t).d l j k)
      (inverseVar g h i l*lower (G 0).d l j k+(G 0).W i l*lower h.d l j k) 0:=
    (P.wD i l).fun_mul (lower_derivative P l j k)
  rw [P.atZero] at D
  exact D

lemma gammaD_derivative {G:ℝ→MetricJet} {g:MetricJet} {h:VariationJet}
    (P:MetricPathAt G g h) (a i j k:I):
    HasDerivAt (fun t=>gammaD (G t) a i j k) (gammaVarD g h a i j k) 0:=by
  unfold gammaD gammaVarD
  apply HasDerivAt.fun_sum
  intro l _
  have D:=((inverseD_derivative P a i l).fun_mul (lower_derivative P l j k)).fun_add
    ((P.wD i l).fun_mul (lowerD_derivative P a l j k))
  rw [P.atZero] at D
  exact D

/-- The general formula is the true amplitude derivative
of the full Ricci contraction, with every matrix entry kept. -/
theorem actual_RicVar {G:ℝ→MetricJet} {g:MetricJet} {h:VariationJet}
    (P:MetricPathAt G g h) (i j:I):
    HasDerivAt (fun t=>Ric (G t) i j) (RicVar g h i j) 0:=by
  unfold Ric RicVar
  apply HasDerivAt.fun_sum
  intro l _
  apply HasDerivAt.fun_add
  · exact (gammaD_derivative P l l i j).fun_sub (gammaD_derivative P j l i l)
  · apply HasDerivAt.fun_sum
    intro m _
    have D:=((gamma_derivative P l l m).fun_mul (gamma_derivative P m i j)).fun_sub
      ((gamma_derivative P l j m).fun_mul (gamma_derivative P m i l))
    rw [P.atZero] at D
    exact D

lemma trace_derivative {X:ℝ→Tensor} {DX:Tensor}
    (A:∀i j,HasDerivAt (fun t=>X t i j) (DX i j) 0):
    HasDerivAt (fun t=>trace (X t)) (trace DX) 0:=by
  unfold trace
  exact HasDerivAt.fun_sum (fun i _=>A i i)

lemma squareF_derivative {G:ℝ→MetricJet} {g:MetricJet} {h:VariationJet}
    (P:MetricPathAt G g h) {F:ℝ→Tensor} {B D:Tensor}
    (B0:F 0=B) (B1:∀i j,HasDerivAt (fun t=>F t i j) (D i j) 0):
    HasDerivAt (fun t=>squareF (G t).W (F t)) (squareFVar g h B D) 0:=by
  have T:∀i j,HasDerivAt (fun t=>trans (F t) i j) (trans D i j) 0:=fun i j=>B1 j i
  have Q:=trace_derivative (fun i j=>mm_derivative
    (fun l m=>mm3_derivative T P.wD B1 l m) P.wD i j)
  rw [P.atZero,B0] at Q
  apply Q.congr_deriv
  unfold squareFVar trace mm
  simp_rw [add_mul,Finset.sum_add_distrib]
  ring

lemma stress_derivative {G:ℝ→MetricJet} {g:MetricJet} {h:VariationJet}
    (P:MetricPathAt G g h) {F:ℝ→Tensor} {B D:Tensor}
    (B0:F 0=B) (B1:∀i j,HasDerivAt (fun t=>F t i j) (D i j) 0) (i j:I):
    HasDerivAt (fun t=>stress (G t) (F t) i j) (stressVar g h B D i j) 0:=by
  have T:∀i j,HasDerivAt (fun t=>trans (F t) i j) (trans D i j) 0:=fun i j=>B1 j i
  have A:=mm3_derivative B1 P.wD T i j
  have Q:=((P.gD i j).fun_mul (squareF_derivative P B0 B1)).div_const 4
  rw [P.atZero,B0] at A Q
  apply (A.fun_sub Q).congr_deriv
  unfold stressVar
  ring

/-- Full amplitude derivative of the trace-reversed AdS4
Einstein-Maxwell residual. The normalization a=μ² is held
constant along the physical linearized perturbation. -/
theorem actual_EinsteinVar {G:ℝ→MetricJet} {g:MetricJet} {h:VariationJet}
    (P:MetricPathAt G g h) {F:ℝ→Tensor} {B D:Tensor}
    (B0:F 0=B) (B1:∀i j,HasDerivAt (fun t=>F t i j) (D i j) 0)
    (a:ℂ) (i j:I):
    HasDerivAt (fun t=>Ric (G t) i j+3*(G t).g i j-2/a*stress (G t) (F t) i j)
      (EinsteinVar a g h B D i j) 0:=by
  exact ((actual_RicVar P i j).fun_add ((P.gD i j).const_mul 3)).fun_sub
    ((stress_derivative P B0 B1 i j).const_mul (2/a))

end AdS4CFT3.Planar.Hydro.FiniteKStability.Polar.EFCovariant
