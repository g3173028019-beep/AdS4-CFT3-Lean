import AdS4CFT3.DiskQESNonradialHarmonicWeakEntropy

/-!
# The actual weak-stationary harmonic entropy through the cubic area term

For a smooth supported harmonic source j cos(nφ), u is its true
hemisphere Green solution. The next displacement may contain both
n and 3n, with regular n-channel radial profile v and arbitrary
finite-energy third harmonic z. The two verified weak identities
remove the area/source cross terms including the correction. The
physical shape-induced entropy coefficient at ε³ is precisely
minus the integrated measured quartic of u alone. This endpoint is
for the affine entropy force on a fixed spatial geometry.
-/
noncomputable section
open Real Filter Set MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.DiskQES.Harmonic
open Angular

def leadingRadial (n : ℝ) (j : ℝ→ℝ) := harmonicJetR n (deriv (response n j))
def leadingAngular (n : ℝ) (j : ℝ→ℝ) := harmonicJetA n (response n j)
def correctingRadial (n : ℝ) (v z : ℝ→ℝ) := crossModeR n (deriv v) (deriv z)
def correctingAngular (n : ℝ) (v z : ℝ→ℝ) := crossModeA n v z

def harmonicSourceValue (n : ℝ) (j v z : ℝ→ℝ) :=
  ∫x,projectedSourceCross n j v z x ∂diskMeasure

theorem self_harmonic_cross_formula (n : ℝ) (j : ℝ→ℝ) :
    fullCross (leadingRadial n j) (leadingAngular n j) (correctingRadial n (response n j) (fun _=>0))
      (correctingAngular n (response n j) (fun _=>0)) =
      (fun x=>2*fullQuad (leadingRadial n j) (leadingAngular n j) x) := by
  funext x
  unfold fullCross crossDensity fullQuad quadratic leadingRadial leadingAngular correctingRadial correctingAngular
    crossModeR crossModeA harmonicJetR harmonicJetA waveFlux wave
  simp;ring

theorem weak_leading_harmonic_shape {n : ℕ} (N : 1<n) {j : ℝ→ℝ} (S : InteriorSource j)
    (I : Integrable (fullQuad (leadingRadial n j) (leadingAngular n j)) diskMeasure)
    (J : Integrable (projectedSourceCross n j (response n j) (fun _=>0)) diskMeasure)
    (I1 : IntervalIntegrable (responsePair n j (response n j)) volume 0 1)
    (J1 : IntervalIntegrable (fun t=>j t*response n j t) volume 0 1):
    2*(∫x,fullQuad (leadingRadial n j) (leadingAngular n j) x ∂diskMeasure)+
      harmonicSourceValue n j (response n j) (fun _=>0)=0 := by
  have D : Integrable (fullCross (leadingRadial n j) (leadingAngular n j)
      (correctingRadial n (response n j) (fun _=>0)) (correctingAngular n (response n j) (fun _=>0))) diskMeasure:=by
    rw [self_harmonic_cross_formula];exact I.const_mul 2
  have H:=actual_harmonic_cross_cancellation N S
    (fun t T=>(response_deriv n S T).differentiableAt)
    (physical_anchors (by exact_mod_cast N) S).1 (physical_anchors (by exact_mod_cast N) S).2 D J I1 J1
  change (∫x,fullCross (leadingRadial n j) (leadingAngular n j)
    (correctingRadial n (response n j) (fun _=>0)) (correctingAngular n (response n j) (fun _=>0)) x ∂diskMeasure)+
    harmonicSourceValue n j (response n j) (fun _=>0)=0 at H
  rw [self_harmonic_cross_formula,integral_const_mul] at H;exact H

theorem harmonic_shape_entropy_cubic {n : ℕ} (N : 1<n) {j v z : ℝ→ℝ}
    (J : InteriorSource j)
    (V : ∀t∈Ioo (0:ℝ) 1,DifferentiableAt ℝ v t)
    (UV : Tendsto v (𝓝[>] (0:ℝ)) (𝓝 0)) {axis : ℝ} (IR : Tendsto v (𝓝[<] (1:ℝ)) (𝓝 axis))
    (AP : AEMeasurable (leadingRadial n j) diskMeasure) (AQ : AEMeasurable (leadingAngular n j) diskMeasure)
    (AR : AEMeasurable (correctingRadial n v z) diskMeasure) (AS : AEMeasurable (correctingAngular n v z) diskMeasure)
    (I : Integrable (fullQuad (leadingRadial n j) (leadingAngular n j)) diskMeasure)
    (K : Integrable (fullQuad (correctingRadial n v z) (correctingAngular n v z)) diskMeasure)
    (Q : Integrable (fullQuartic (leadingRadial n j) (leadingAngular n j)) diskMeasure)
    (S0 : Integrable (projectedSourceCross n j (response n j) (fun _=>0)) diskMeasure)
    (S3 : Integrable (projectedSourceCross n j v z) diskMeasure)
    (I0 : IntervalIntegrable (responsePair n j (response n j)) volume 0 1)
    (J0 : IntervalIntegrable (fun t=>j t*response n j t) volume 0 1)
    (I3 : IntervalIntegrable (responsePair n j v) volume 0 1)
    (J3 : IntervalIntegrable (fun t=>j t*v t) volume 0 1):
    Tendsto (fun eps:ℝ=>(correctedShapeEntropy (leadingRadial n j) (leadingAngular n j)
      (correctingRadial n v z) (correctingAngular n v z)
      (harmonicSourceValue n j (response n j) (fun _=>0)) (harmonicSourceValue n j v z) eps+
      eps*(∫x,fullQuad (leadingRadial n j) (leadingAngular n j) x ∂diskMeasure))/eps^3)
      (𝓝[>] (0:ℝ))
      (𝓝 (-(∫t in Ioo (0:ℝ) 1,harmonicQuartic n t (response n j t) (deriv (response n j) t)))) := by
  have C:=full_cross_integrable AP AQ AR AS I K
  have weak3:=actual_harmonic_cross_cancellation N J V UV IR C S3 I3 J3
  have weak0:=weak_leading_harmonic_shape N J I S0 I0 J0
  have H:=actual_stationary_source_shape_entropy AP AQ AR AS I K Q _ _ weak3 weak0
  have E:=full_harmonic_quartic (by omega : 0<n)
    (u:=response n j) (v:=deriv (response n j)) Q
  unfold leadingRadial leadingAngular at H
  rw [E] at H;exact H

#print axioms harmonic_shape_entropy_cubic
end AdS4CFT3.DiskQES.Harmonic
