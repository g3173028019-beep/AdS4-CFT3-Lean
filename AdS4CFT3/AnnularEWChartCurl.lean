import AdS4CFT3.AnnularEWFluxGate
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.MeasureTheory.Integral.DivergenceTheorem

/-!
# Pullback and Stokes for the gated area calibration

The chart may fold through the polar axis or have critical angular
projection. Work entirely in the globally regular Cartesian area
plane. Symmetry of the mixed derivatives follows from the C² map,
not a Stokes/flux equality supplied by the surface.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.AnnularRT.Wedge

abbrev ChartPlane := ℝ×ℝ
def directional (f : ChartPlane→ℝ) (v q : ChartPlane) := fderiv ℝ f q v
def hessian (f : ChartPlane→ℝ) (v w q : ChartPlane) := fderiv ℝ (fderiv ℝ f) q v w
def lineAt (q w : ChartPlane) (s : ℝ) := q+s • w

theorem direction_linear (f : ChartPlane→ℝ) {q : ChartPlane} (H : DifferentiableAt ℝ f q) (w : ChartPlane) :
    HasDerivAt (fun s=>f (lineAt q w s)) (directional f w q) 0 := by
  have D : HasDerivAt (lineAt q w) w 0 := by
    change HasDerivAt (fun s:ℝ=>q+s • w) w 0
    exact (((hasDerivAt_id' (0:ℝ)).smul_const w).const_add q).congr_deriv (one_smul ℝ w)
  have E : lineAt q w 0=q := by simp [lineAt]
  exact H.hasFDerivAt.comp_hasDerivAt_of_eq (0:ℝ) D E.symm

theorem directional_smooth {f : ChartPlane→ℝ} (H : ContDiff ℝ 2 f) (v : ChartPlane) :
    Differentiable ℝ (directional f v) := by
  have D : Differentiable ℝ (fderiv ℝ f) := (H.fderiv_right (m:=1) (by decide)).differentiable (by decide)
  exact D.clm_apply (differentiable_const v)

theorem mixed_chart {f : ChartPlane→ℝ} (H : ContDiff ℝ 2 f) (v w q : ChartPlane) :
    directional (directional f v) w q=hessian f w v q := by
  have D : Differentiable ℝ (fderiv ℝ f) := (H.fderiv_right (m:=1) (by decide)).differentiable (by decide)
  change fderiv ℝ (fun y=>(fderiv ℝ f y) ((fun _ : ChartPlane=>v) y)) q w=_
  rw [fderiv_clm_apply (D q) (differentiableAt_const _)]
  simp [hessian,ContinuousLinearMap.flip_apply]

structure AreaChart where
  X : ChartPlane→ℝ
  Y : ChartPlane→ℝ
  regularX : ContDiff ℝ 2 X
  regularY : ContDiff ℝ 2 Y

def AreaChart.p (F : AreaChart) (q : ChartPlane) := F.X q^2+F.Y q^2
def AreaChart.jac (F : AreaChart) (v w q : ChartPlane) :=
  directional F.X v q*directional F.Y w q-directional F.X w q*directional F.Y v q
def AreaChart.rotation (F : AreaChart) (v q : ChartPlane) :=
  F.X q*directional F.Y v q-F.Y q*directional F.X v q
def AreaChart.form (F : AreaChart) (n : ℕ) (c : ℝ) (v q : ChartPlane) :=
  gateA n (F.p q/c)*F.rotation v q

theorem AreaChart.p_nonnegative (F : AreaChart) (q : ChartPlane) : 0≤F.p q :=
  add_nonneg (sq_nonneg _) (sq_nonneg _)

theorem AreaChart.form_regular (F : AreaChart) (n : ℕ) (c : ℝ) (v : ChartPlane) :
    Differentiable ℝ (F.form n c v) := by
  have X := F.regularX.differentiable (by decide)
  have Y := F.regularY.differentiable (by decide)
  have G : Differentiable ℝ (gateA n) := fun q=>(gate_d n q).differentiableAt
  have P0 : Differentiable ℝ F.p := (X.pow 2).add (Y.pow 2)
  have scalar : Differentiable ℝ (fun x:ℝ=>x/c) := fun x=>((hasDerivAt_id' x).div_const c).differentiableAt
  have P : Differentiable ℝ (fun q=>F.p q/c) := scalar.comp P0
  have J : Differentiable ℝ (F.rotation v) :=
    (X.mul (directional_smooth F.regularY v)).sub (Y.mul (directional_smooth F.regularX v))
  exact (G.comp P).mul J

theorem AreaChart.form_direction (F : AreaChart) (n : ℕ) (c : ℝ) (v w q : ChartPlane) :
    directional (F.form n c v) w q=
      gateD n (F.p q/c)*((2*F.X q*directional F.X w q+2*F.Y q*directional F.Y w q)/c)*F.rotation v q+
      gateA n (F.p q/c)*(directional F.X w q*directional F.Y v q+F.X q*hessian F.Y w v q-
       (directional F.Y w q*directional F.X v q+F.Y q*hessian F.X w v q)) := by
  have X := direction_linear F.X (F.regularX.differentiable (by decide) q) w
  have Y := direction_linear F.Y (F.regularY.differentiable (by decide) q) w
  have U := direction_linear (directional F.X v) (directional_smooth F.regularX v q) w
  have V := direction_linear (directional F.Y v) (directional_smooth F.regularY v q) w
  rw [mixed_chart F.regularX] at U
  rw [mixed_chart F.regularY] at V
  have E : lineAt q w 0=q := by simp [lineAt]
  have P : HasDerivAt (fun s=>F.p (lineAt q w s)/c)
      ((2*F.X q*directional F.X w q+2*F.Y q*directional F.Y w q)/c) 0 := by
    apply (((X.fun_pow 2).fun_add (Y.fun_pow 2)).div_const c).congr_deriv
    simp [E]
  have D := ((gate_d n _).comp (0:ℝ) P).fun_mul ((X.fun_mul V).fun_sub (Y.fun_mul U))
  have result := direction_linear _ (F.form_regular n c v q) w
  apply result.unique (D.congr_deriv ?_)
  simp only [E,Function.comp_apply,AreaChart.rotation]

theorem AreaChart.pulled_curl (F : AreaChart) (n : ℕ) {c : ℝ} (cp : 0<c) (v w q : ChartPlane) :
    directional (F.form n c w) v q-directional (F.form n c v) w q=
    2*gateB n (F.p q/c)*F.jac v w q := by
  have symX : hessian F.X w v q=hessian F.X v w q := (F.regularX.contDiffAt.isSymmSndFDerivAt (by simp)).eq w v
  have symY : hessian F.Y w v q=hessian F.Y v w q := (F.regularY.contDiffAt.isSymmSndFDerivAt (by simp)).eq w v
  rw [F.form_direction,F.form_direction,symX,symY,←gate_curl n (div_nonneg (F.p_nonnegative q) cp.le)]
  unfold rotation jac
  generalize e : gateD n (F.p q/c)=d
  generalize h : gateA n (F.p q/c)=b
  unfold p; ring

#print axioms AreaChart.pulled_curl
end AdS4CFT3.AnnularRT.Wedge
