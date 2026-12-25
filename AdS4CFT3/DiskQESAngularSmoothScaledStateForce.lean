import AdS4CFT3.DiskQESAngularSmoothCompactStateQES
import AdS4CFT3.DiskQESAngularExactScaledCurrentDerivative

/-!
# Exact source of a scaled prescribed smooth compact nonuniform surface
For a fixed true C² chart profile ψ and its amplitude
scaled graph εψ, compute the actual manufactured affine
state source from the real nonlinear current divergence
div Jε/ε. In the physical interior its exact force is
L/sqrt(1+ε²K)−ε² C/(2(1+ε²K)^(3/2)), where L is the
actual base Jacobi divergence and C is the true base
linear momentum paired with the derivative of the base
Gram excess. This exposes the exact nonlinear
deformation of the state source relative to the
physical linear Jacobi input.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology
namespace AdS4CFT3.DiskQES.Angular
open Harmonic

def smoothScaledCompactChart (ψ : ℝ×ℝ→ℝ) (eps : ℝ) (x : ℝ×ℝ):ℝ:=eps*ψ x

def smoothCompactLinearJacobiForce (ψ : ℝ×ℝ→ℝ) (x : ℝ×ℝ):ℝ:=
  deriv (fun t=>linearRadial (compactChartGraph ψ) t x.2) x.1+
    deriv (linearAngular (compactChartGraph ψ) x.1) x.2

def smoothCompactGramDerivativeWork (ψ : ℝ×ℝ→ℝ) (x : ℝ×ℝ):ℝ:=
  linearRadial (compactChartGraph ψ) x.1 x.2*deriv (fun t=>graphNorm (compactChartGraph ψ) t x.2) x.1+
    linearAngular (compactChartGraph ψ) x.1 x.2*deriv (graphNorm (compactChartGraph ψ) x.1) x.2

def smoothScaledCompactStateSource (ψ : ℝ×ℝ→ℝ) (eps : ℝ) (x : ℝ×ℝ):ℝ:=
  compatibleNonradialFluxSource eps
    (smoothCompactRadialCurrent (smoothScaledCompactChart ψ eps))
    (smoothCompactAngularCurrent (smoothScaledCompactChart ψ eps)) x

theorem smooth_scaled_compact_chart_contDiff {ψ : ℝ×ℝ→ℝ} (C : ContDiff ℝ 2 ψ) (eps : ℝ):
    ContDiff ℝ 2 (smoothScaledCompactChart ψ eps):=contDiff_const.mul C

theorem smooth_scaled_compact_graph_radial {ψ : ℝ×ℝ→ℝ} (C : ContDiff ℝ 2 ψ) (eps : ℝ)
    {t : ℝ} (T : t∈Ioo (0:ℝ) 1) (φ : ℝ):
    graphRadial (compactChartGraph (smoothScaledCompactChart ψ eps)) t φ=
      eps*graphRadial (compactChartGraph ψ) t φ:=
  graph_radial_scale eps (compact_chart_graph_jets C) T φ

theorem smooth_scaled_compact_graph_angular {ψ : ℝ×ℝ→ℝ} (C : ContDiff ℝ 2 ψ) (eps : ℝ)
    {t : ℝ} (T : t∈Ioo (0:ℝ) 1) (φ : ℝ):
    graphAngular (compactChartGraph (smoothScaledCompactChart ψ eps)) t φ=
      eps*graphAngular (compactChartGraph ψ) t φ:=
  graph_angular_scale eps (compact_chart_graph_jets C) T φ

theorem smooth_scaled_compact_radial_div_exact {ψ : ℝ×ℝ→ℝ} (C : ContDiff ℝ 2 ψ) (eps : ℝ)
    {t : ℝ} (T : t∈Ioo (0:ℝ) 1) (φ : ℝ):
    let h:=compactChartGraph ψ
    compactCurrentRadialDiv (smoothCompactRadialCurrent (smoothScaledCompactChart ψ eps)) (t,φ)=
      eps*deriv (fun s=>linearRadial h s φ) t/sqrt (1+eps^2*graphNorm h t φ)-
      eps^3*linearRadial h t φ*deriv (fun s=>graphNorm h s φ) t/(2*(sqrt (1+eps^2*graphNorm h t φ))^3) := by
  dsimp only
  have D:=actual_scaled_graph_radial_momentum_derivative (compact_chart_graph_jets C) T φ eps
  have E:(fun s=>smoothCompactRadialCurrent (smoothScaledCompactChart ψ eps) s φ)=ᶠ[𝓝 t]
    fun s=>radialMomentum s (eps*graphRadial (compactChartGraph ψ) s φ) (eps*graphAngular (compactChartGraph ψ) s φ):=by
    filter_upwards [Ioo_mem_nhds T.1 T.2] with x X
    unfold smoothCompactRadialCurrent smoothCompactRadialMomentum
    simp only [if_pos X]
    rw [←compact_chart_radial_eq (smooth_scaled_compact_chart_contDiff C eps),
      ←compact_chart_angular_eq (smooth_scaled_compact_chart_contDiff C eps),
      smooth_scaled_compact_graph_radial C eps X,smooth_scaled_compact_graph_angular C eps X]
  exact (D.congr_of_eventuallyEq E).deriv

theorem smooth_scaled_compact_angular_div_exact {ψ : ℝ×ℝ→ℝ} (C : ContDiff ℝ 2 ψ) (eps : ℝ)
    {t : ℝ} (T : t∈Ioo (0:ℝ) 1) (φ : ℝ):
    let h:=compactChartGraph ψ
    compactCurrentAngularDiv (smoothCompactAngularCurrent (smoothScaledCompactChart ψ eps)) (t,φ)=
      eps*deriv (linearAngular h t) φ/sqrt (1+eps^2*graphNorm h t φ)-
      eps^3*linearAngular h t φ*deriv (graphNorm h t) φ/(2*(sqrt (1+eps^2*graphNorm h t φ))^3) := by
  dsimp only
  have D:=actual_scaled_graph_angular_momentum_derivative (compact_chart_graph_jets C) T φ eps
  have E:smoothCompactAngularCurrent (smoothScaledCompactChart ψ eps) t=
    fun y=>angularMomentum t (eps*graphRadial (compactChartGraph ψ) t y) (eps*graphAngular (compactChartGraph ψ) t y):=by
    funext y
    unfold smoothCompactAngularCurrent smoothCompactAngularMomentum
    simp only [if_pos T]
    rw [←compact_chart_radial_eq (smooth_scaled_compact_chart_contDiff C eps),
      ←compact_chart_angular_eq (smooth_scaled_compact_chart_contDiff C eps),
      smooth_scaled_compact_graph_radial C eps T,smooth_scaled_compact_graph_angular C eps T]
  unfold compactCurrentAngularDiv
  rw [E]
  exact D.deriv

theorem smooth_scaled_compact_state_source_exact {ψ : ℝ×ℝ→ℝ} (C : ContDiff ℝ 2 ψ)
    {eps : ℝ} (E : eps≠0) {x : ℝ×ℝ} (X : x.1∈Ioo (0:ℝ) 1):
    let k:=graphNorm (compactChartGraph ψ) x.1 x.2
    smoothScaledCompactStateSource ψ eps x=
      smoothCompactLinearJacobiForce ψ x/sqrt (1+eps^2*k)-
      eps^2*smoothCompactGramDerivativeWork ψ x/(2*(sqrt (1+eps^2*k))^3) := by
  dsimp only
  unfold smoothScaledCompactStateSource compatibleNonradialFluxSource
  rw [smooth_scaled_compact_radial_div_exact C eps X,smooth_scaled_compact_angular_div_exact C eps X]
  unfold smoothCompactLinearJacobiForce smoothCompactGramDerivativeWork
  field_simp [E]
  ring

#print axioms smooth_scaled_compact_state_source_exact
end AdS4CFT3.DiskQES.Angular
