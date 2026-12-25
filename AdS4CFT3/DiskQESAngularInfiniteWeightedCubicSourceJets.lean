import AdS4CFT3.DiskQESAngularInfiniteWeightedAngularJets
import AdS4CFT3.DiskQESAngularCubicSourceAngularRegularEnergy

/-!
# Literal angular derivatives of the weighted physical cubic source
The true weighted leading components are r=√p h_t,
a=√w h_φ. Their actual angular derivatives are
r_φ=√p h_tφ and a_φ=√w h_φφ. The cubic source is the
actual t²(r²+a²)(r,a)/2, so its literal angular derivative
is the product-rule expression. All joins with the
physical current definitions use the true interior jets.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology
namespace AdS4CFT3.DiskQES.Angular
open Harmonic AnnularRT

def leadingWeightedR (n : ℕ→ℕ) (α : ℕ→ℝ) (j : ℕ→ℝ→ℝ) (t φ : ℝ) :=
  sqrt (radialWeight t)*infiniteModeR n α j t φ
def leadingWeightedA (n : ℕ→ℕ) (α : ℕ→ℝ) (j : ℕ→ℝ→ℝ) (t φ : ℝ) :=
  sqrt (angularWeight t)*infiniteModeA n α j t φ
def leadingWeightedRA (n : ℕ→ℕ) (α : ℕ→ℝ) (j : ℕ→ℝ→ℝ) (t φ : ℝ) :=
  sqrt (radialWeight t)*infiniteModeRA n α j t φ
def leadingWeightedAA (n : ℕ→ℕ) (α : ℕ→ℝ) (j : ℕ→ℝ→ℝ) (t φ : ℝ) :=
  sqrt (angularWeight t)*infiniteModeAA n α j t φ

def weightedCubicRFunctional (t r a : ℝ) := t^2*(r^2+a^2)/2*r
def weightedCubicAFunctional (t r a : ℝ) := t^2*(r^2+a^2)/2*a
def weightedCubicRDerivative (t r a R A : ℝ) := t^2*(r*R+a*A)*r+t^2*(r^2+a^2)/2*R
def weightedCubicADerivative (t r a R A : ℝ) := t^2*(r*R+a*A)*a+t^2*(r^2+a^2)/2*A

theorem actual_weighted_cubic_source_functional {n : ℕ→ℕ} {j : ℕ→ℝ→ℝ} {b C : ℝ} {M : ℕ→ℝ}
    (H : SummableInteriorFourierData n j b C M) (α : ℕ→ℝ) {t : ℝ} (T : t∈Ioo (0:ℝ) 1) (φ : ℝ):
    cubicWeightedRadialSource (infiniteClosedGraph n α j) (t,φ)=
        weightedCubicRFunctional t (leadingWeightedR n α j t φ) (leadingWeightedA n α j t φ) ∧
    cubicWeightedAngularSource (infiniteClosedGraph n α j) (t,φ)=
        weightedCubicAFunctional t (leadingWeightedR n α j t φ) (leadingWeightedA n α j t φ) := by
  have P:0≤radialWeight t:=(div_pos (ang_pos T) (sq_pos_of_pos T.1)).le
  have W:0≤angularWeight t:=(one_div_pos.mpr (mul_pos (sq_pos_of_pos T.1) (ang_pos T))).le
  constructor
  · unfold cubicWeightedRadialSource physicalWeightedR cubicWeakMultiplier fullQuad quadratic
      measuredGraphR measuredGraphA weightedCubicRFunctional leadingWeightedR leadingWeightedA
    dsimp only
    rw [infinite_closed_radial_eq n α j T φ,infinite_closed_angular_eq n α j T φ,
      infinite_radial_graph_eq H α T φ,infinite_angular_graph_eq H α T φ]
    simp only [mul_pow,sq_sqrt P,sq_sqrt W]
    ring
  · unfold cubicWeightedAngularSource physicalWeightedA cubicWeakMultiplier fullQuad quadratic
      measuredGraphR measuredGraphA weightedCubicAFunctional leadingWeightedR leadingWeightedA
    dsimp only
    rw [infinite_closed_radial_eq n α j T φ,infinite_closed_angular_eq n α j T φ,
      infinite_radial_graph_eq H α T φ,infinite_angular_graph_eq H α T φ]
    simp only [mul_pow,sq_sqrt P,sq_sqrt W]
    ring

theorem actual_weighted_cubic_source_angular_derivatives {n : ℕ→ℕ} {j : ℕ→ℝ→ℝ} {b C : ℝ} {M : ℕ→ℝ}
    (H : SummableInteriorFourierData n j b C M) (α : ℕ→ℝ) {t : ℝ} (T : t∈Ioo (0:ℝ) 1) (φ : ℝ):
    HasDerivAt (fun θ=>cubicWeightedRadialSource (infiniteClosedGraph n α j) (t,θ))
      (weightedCubicRDerivative t (leadingWeightedR n α j t φ) (leadingWeightedA n α j t φ)
        (leadingWeightedRA n α j t φ) (leadingWeightedAA n α j t φ)) φ ∧
    HasDerivAt (fun θ=>cubicWeightedAngularSource (infiniteClosedGraph n α j) (t,θ))
      (weightedCubicADerivative t (leadingWeightedR n α j t φ) (leadingWeightedA n α j t φ)
        (leadingWeightedRA n α j t φ) (leadingWeightedAA n α j t φ)) φ := by
  have D:=positive_infinite_jet_identities H α T φ
  have DR:HasDerivAt (leadingWeightedR n α j t) (leadingWeightedRA n α j t φ) φ:=D.radialAngular.const_mul _
  have DA:HasDerivAt (leadingWeightedA n α j t) (leadingWeightedAA n α j t φ) φ:=D.angularAngular.const_mul _
  have Q:=(((DR.fun_pow 2).fun_add (DA.fun_pow 2)).const_mul (t^2)).div_const 2
  constructor
  · have R:HasDerivAt (fun θ=>weightedCubicRFunctional t (leadingWeightedR n α j t θ) (leadingWeightedA n α j t θ))
      (weightedCubicRDerivative t (leadingWeightedR n α j t φ) (leadingWeightedA n α j t φ)
        (leadingWeightedRA n α j t φ) (leadingWeightedAA n α j t φ)) φ:=by
      apply (Q.fun_mul DR).congr_deriv
      unfold weightedCubicRDerivative
      ring
    apply R.congr_of_eventuallyEq
    exact Eventually.of_forall fun θ=>(actual_weighted_cubic_source_functional H α T θ).1
  · have A:HasDerivAt (fun θ=>weightedCubicAFunctional t (leadingWeightedR n α j t θ) (leadingWeightedA n α j t θ))
      (weightedCubicADerivative t (leadingWeightedR n α j t φ) (leadingWeightedA n α j t φ)
        (leadingWeightedRA n α j t φ) (leadingWeightedAA n α j t φ)) φ:=by
      apply (Q.fun_mul DA).congr_deriv
      unfold weightedCubicADerivative
      ring
    apply A.congr_of_eventuallyEq
    exact Eventually.of_forall fun θ=>(actual_weighted_cubic_source_functional H α T θ).2

#print axioms actual_weighted_cubic_source_angular_derivatives
end AdS4CFT3.DiskQES.Angular
