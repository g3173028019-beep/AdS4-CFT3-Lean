import AdS4CFT3.ThermalHairPolarGlobalFrequencyRay
import AdS4CFT3.ThermalHairPolarUVRealInputs
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# The frequency-dependent polar Cauchy ray satisfies the genuine UV Jordan flow

The fifth exterior variable is the canonical momentum r²S v′. It
must first be divided by r³, with its product-rule derivative retained;
only then is the BF momentum obtained by adding 3v/2. The zero
indicial source coordinate likewise contains the metric half-shift H/2.
This verifies the actual trajectory, rather than merely its frozen
velocity or an independently postulated UV ODE.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux.Window
open Set Filter Real FiniteTransfer
open scoped Topology

def canonScaled (r : ℂ) (w : Cell) : Cell:=pack (w 0) (w 1) (w 2) (w 3) (w 4/r^3)
def physicalState (r : ℝ) (w : Cell) : Cell:=jordan (canonScaled r w)

theorem unscaled_physical {r : ℝ} (rp : 0<r) (w : Cell) : unscale r (unJordan (physicalState r w))=w:=by
  funext i;fin_cases i <;> dsimp [unscale,unJordan,physicalState,jordan,canonScaled,pack] <;>
    field_simp [Complex.ofReal_ne_zero.mpr rp.ne'] <;> ring

theorem scaled_physical_jet {r : ℝ} (rp : 0<r) {w : ℝ→Cell} {dw : Cell} (j : HasDerivAt w dw r) :
    HasDerivAt (fun t=>physicalState t (w t)) ((r:ℂ)⁻¹ • jordan (jetScale r (w r) dw)) r := by
  have rn:=Complex.ofReal_ne_zero.mpr rp.ne'
  have W (i : Fin 5):=hasDerivAt_pi.mp j i
  have t:HasDerivAt (fun t : ℝ=>(t:ℂ)) 1 r:=by simpa using (hasDerivAt_id' r).ofReal_comp
  have p:HasDerivAt (fun t : ℝ=>w t 4/(t:ℂ)^3) ((dw 4*(r:ℂ)^3-w r 4*(3*(r:ℂ)^2))/((r:ℂ)^3)^2) r:=by
    apply ((W 4).fun_div (t.fun_pow 3) (pow_ne_zero _ rn)).congr_deriv
    ring
  apply hasDerivAt_pi.mpr;intro i;fin_cases i
  · apply (W 0).congr_deriv;dsimp [jordan,jetScale,pack];field_simp [rn]
  · apply (W 1).congr_deriv;dsimp [jordan,jetScale,pack];field_simp [rn]
  · apply ((W 2).fun_add ((W 0).div_const 2)).congr_deriv;dsimp [jordan,jetScale,pack];field_simp [rn] <;> ring
  · apply (W 3).congr_deriv;dsimp [jordan,jetScale,pack];field_simp [rn]
  · apply (p.fun_add ((W 3).const_mul (3/2))).congr_deriv
    dsimp [jordan,jetScale,pack];field_simp [rn] <;> ring

def RayGeometry.uvCoefficients {a : ℝ} (H : RayGeometry a) (x : Ici a) :=
  normalized x (H.lapse x) (H.speed x) (H.redshift x) (H.slope x) (H.potential x) (H.mass x)

theorem exterior_uv_equation {a : ℝ} (H : RayGeometry a) (γ lam z : ℂ) (v : Cell) {r : ℝ} (h : a<r) :
    let W:=H.solution γ lam z v
    let Y:=fun t=>physicalState t (W t)
    HasDerivAt Y ((r:ℂ)⁻¹ • (damp (Y r)+residual (RayGeometry.uvCoefficients H ⟨r,h.le⟩) γ lam z (Y r))) r := by
  let w:=H.solution γ lam z v;let y:=fun t=>physicalState t (w t);let x : Ici a:=⟨r,h.le⟩
  have rp:=H.positive.trans h
  have j:=scaled_physical_jet rp ((H.cauchy γ lam z v).2 r h)
  have e:=genuine_euler_remainder (Complex.ofReal_ne_zero.mpr rp.ne') (H.speedNZ x) (H.redshiftNZ x)
    (H.lapse x) (H.slope x) (H.potential x) (H.mass x) γ lam z (y r)
  dsimp only at e
  rw [show unscale r (unJordan (y r))=w r from unscaled_physical rp _] at e
  apply j.congr_deriv;congr 1
  exact (sub_eq_iff_eq_add.mp e).trans (add_comm ..)

theorem physicalState_analytic {z₀ : ℂ} {P : ℂ→Cell} (e : AnalyticAt ℂ P z₀) (r : ℝ) :
    AnalyticAt ℂ (fun z=>physicalState r (P z)) z₀ := by
  have row (i : Fin 5) : AnalyticAt ℂ (fun z=>P z i) z₀:=(ContinuousLinearMap.proj i : Cell→L[ℂ]ℂ).analyticAt _ |>.comp e
  apply ContDiffAt.analyticAt;apply contDiffAt_pi.mpr;intro i;fin_cases i <;> dsimp [physicalState,canonScaled,jordan,pack] <;>
    exact (by fun_prop : AnalyticAt ℂ _ z₀).contDiffAt

structure RealExterior (a : ℝ) (d s Z φ p : ℝ→ℝ) (g : ℝ) where
  chart : RayGeometry a
  realRows : ∀ x : Ici a,chart.lapse x=(d x:ℂ) ∧ chart.speed x=(s x:ℂ) ∧ chart.redshift x=(Z x:ℂ) ∧
    chart.slope x=(p x:ℂ) ∧ chart.potential x=(quarticPrime g (φ x):ℂ) ∧ chart.mass x=(quarticHessian g (φ x):ℂ)

theorem RealExterior.uv_identity {a g : ℝ} {d s Z φ p : ℝ→ℝ} (H : RealExterior a d s Z φ p g) (x : Ici a) :
    RayGeometry.uvCoefficients H.chart x=actualGeo d s Z φ p g x:=by
  obtain ⟨h,j,k,l,m,n⟩:=H.realRows x
  simp [RayGeometry.uvCoefficients,actualGeo,h,j,k,l,m,n]

#print axioms exterior_uv_equation
#print axioms physicalState_analytic
end AdS4CFT3.Scalar.Thermal.Polar.Flux.Window
