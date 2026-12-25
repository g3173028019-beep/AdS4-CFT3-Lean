import AdS4CFT3.DiskBlackBraneBorelOccupation

/-!
# Relative currents: true RT leaf area as a sharp supremum

For a compact change of occupation the boundary current is the known
smooth reference current plus the distributional derivative of the
change. Testing this representation only requires the trace of the test
field on the smooth leaf and a volume integral against its divergence.
It makes sense for every Borel region, without constructing its boundary.
At the reference the extremizing C¹ vector field saturates the supremum,
so its dual area equals the induced Riemannian area, not merely a lower bound.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.DiskThermal.BlackBrane

namespace CylProbe

def graphFlux (T : CylProbe) (M R φ ρ : ℝ) :=
  let z := properAltitude M R ρ;
  T.vert (φ,ρ,z)-T.radial (φ,ρ,z)*altitudeSlope M R ρ
def graphCurrent {M R : ℝ} (T : CylProbe) (B : ExteriorBox M R) (φ : ℝ) :=
  ∫ρ in B.a..B.b,T.graphFlux M R φ ρ
def changeColumn {M R : ℝ} (T : CylProbe) (B : ExteriorBox M R) (θ : ℝ→ℝ→ℝ→ℝ) (φ ρ : ℝ) :=
  ∫z in B.lower..B.upper,(θ φ ρ z-leafFill M R ρ z)*T.divergence φ ρ z
def currentRay {M R : ℝ} (T : CylProbe) (B : ExteriorBox M R) (θ : ℝ→ℝ→ℝ→ℝ) (φ : ℝ) :=
  T.graphCurrent B φ+∫ρ in B.a..B.b,T.changeColumn B θ φ ρ
def currentScore {M R : ℝ} (T : CylProbe) (B : ExteriorBox M R) (θ : ℝ→ℝ→ℝ→ℝ) :=
  ∫φ in 0..2*π,T.currentRay B θ φ

structure CurrentIntegrable {M R : ℝ} (T : CylProbe) (B : ExteriorBox M R) (θ : ℝ→ℝ→ℝ→ℝ) : Prop where
  graph : ∀φ∈Icc 0 (2*π),IntervalIntegrable (T.graphFlux M R φ) volume B.a B.b
  columns : ∀φ∈Icc 0 (2*π),∀ρ∈Icc B.a B.b,
    IntervalIntegrable (fun z=>(θ φ ρ z-leafFill M R ρ z)*T.divergence φ ρ z) volume B.lower B.upper
  radial : ∀φ∈Icc 0 (2*π),IntervalIntegrable (T.changeColumn B θ φ) volume B.a B.b
  total : IntervalIntegrable (T.currentRay B θ) volume 0 (2*π)

end CylProbe

def currentScores {M R : ℝ} (B : ExteriorBox M R) (θ : ℝ→ℝ→ℝ→ℝ) : Set ℝ :=
  {s | ∃T:CylProbe,T.Admissible B ∧ T.CurrentIntegrable B θ ∧ T.currentScore B θ=s}
def relativeCurrentMass {M R : ℝ} (B : ExteriorBox M R) (θ : ℝ→ℝ→ℝ→ℝ) := sSup (currentScores B θ)
def referenceOccupancy (M R : ℝ) : ℝ→ℝ→ℝ→ℝ := fun _ x z=>leafFill M R x z

private theorem disk_cauchy {a b : ℝ} (norm : a^2+b^2≤1) (u : ℝ) : a+b*u≤sqrt (1+u^2) := by
  apply le_trans (le_abs_self _) ((le_sqrt (abs_nonneg _) (by positivity)).mpr ?_)
  rw [sq_abs]
  have Q := mul_le_mul_of_nonneg_right norm (show 0≤1+u^2 by positivity)
  nlinarith only [Q,sq_nonneg (b-a*u)]

theorem test_graph_flux_bound {M R : ℝ} (B : ExteriorBox M R) (hM : 0≤M) (hr : 0<R) {T : CylProbe} (P : T.Admissible B)
    {φ ρ : ℝ} (hφ : φ∈Icc 0 (2*π)) (hx : ρ∈Icc B.a B.b) : T.graphFlux M R φ ρ≤leafVerticalArea M R ρ := by
  let h := properAltitude M R ρ
  let p := altitudeSlope M R ρ
  let nz := T.vert (φ,ρ,h)/(ρ/h^2)
  let nr := T.radial (φ,ρ,h)/(ρ*opticalDensity M h)
  have X := B.radial_mem hx
  have H := altitude_exterior hM hr X
  have U := P.unit φ hφ ρ hx h (B.holdsLeaf ρ hx)
  have hN : nz^2+nr^2≤1 := by
    change nr^2+_^2+nz^2≤1 at U
    linarith only [U,sq_nonneg (T.azimuth (φ,ρ,h)/opticalDensity M h)]
  have F := disk_cauchy hN (-(opticalStretch M h)*p)
  have K := mul_le_mul_of_nonneg_left F (div_nonneg X.1.le (sq_nonneg h))
  have left : ρ/h^2*(nz+nr*(-opticalStretch M h*p))=T.graphFlux M R φ ρ := by
    unfold nz nr CylProbe.graphFlux opticalDensity; dsimp only
    change _=T.vert (φ,ρ,h)-T.radial (φ,ρ,h)*p
    have h0 : h≠0 := H.1.ne'
    have b0 : opticalStretch M h≠0 := (opticalStretch_pos H.2).ne'
    field_simp [X.1.ne',h0,b0] <;> ring
  have right : ρ/h^2*sqrt (1+(-opticalStretch M h*p)^2)=leafVerticalArea M R ρ := by
    change _=ρ*(sqrt (1^2+radialMetric M h*((-p)^2+(-0/ρ)^2))/h^2)
    rw [show (-opticalStretch M h*p)^2=radialMetric M h*p^2 by rw [mul_pow,neg_sq,opticalStretch_sq H.2] ]
    simp only [one_pow,neg_sq,neg_zero,zero_div,zero_pow,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,add_zero]
    ring
  exact left.symm.trans_le (K.trans_eq right)

theorem true_graph_flux {M R ρ : ℝ} (hM : 0≤M) (hr : 0<R) (hx : ρ∈Ioo (0:ℝ) R) (φ : ℝ) :
    (trueProbe M R).graphFlux M R φ ρ=leafVerticalArea M R ρ := by
  rw [vertical_leaf_saturation hM hr hx]
  unfold CylProbe.graphFlux trueProbe horizontalFlow verticalFlow verticalFlux; ring

theorem graph_area_integrable {M R : ℝ} (B : ExteriorBox M R) (hM : 0≤M) (hr : 0<R) :
    IntervalIntegrable (leafVerticalArea M R) volume B.a B.b := by
  apply ContinuousOn.intervalIntegrable; rw [uIcc_of_le B.radial.le]
  exact fun _ hx=>(leafVerticalArea_contAt hM hr (B.radial_mem hx)).continuousWithinAt

theorem reference_probe_upper {M R : ℝ} (B : ExteriorBox M R) (hM : 0≤M) (hr : 0<R) {T : CylProbe}
    (P : T.Admissible B) (I : T.CurrentIntegrable B (referenceOccupancy M R)) :
    T.currentScore B (referenceOccupancy M R)≤2*π*leafAnnulusRayArea M R B.a B.b := by
  have Q (φ : ℝ) : T.currentRay B (referenceOccupancy M R) φ=T.graphCurrent B φ := by
    simp [CylProbe.currentRay,CylProbe.changeColumn,referenceOccupancy]
  have S (φ : ℝ) (hφ : φ∈Icc 0 (2*π)) : T.currentRay B (referenceOccupancy M R) φ≤leafAnnulusRayArea M R B.a B.b := by
    rw [Q]; exact intervalIntegral.integral_mono_on B.radial.le (I.graph φ hφ) (graph_area_integrable B hM hr)
      (fun x hx=>test_graph_flux_bound B hM hr P hφ hx)
  have H := intervalIntegral.integral_mono_on (show (0:ℝ)≤2*π by positivity) I.total intervalIntegrable_const S
  simpa only [CylProbe.currentScore,intervalIntegral.integral_const,sub_zero,smul_eq_mul] using H

#print axioms reference_probe_upper
end AdS4CFT3.DiskThermal.BlackBrane
