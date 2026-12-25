import AdS4CFT3.VaidyaMembraneScaling

/-!
# Controlled convergence of actual large-region Vaidya area integrals

The exact 1/Λ and 1/Λ² corrections are bounded by an explicit integrable
envelope built from the geometry of a possibly nonuniform graph. This
justifies passing the macroscopic limit through the two-dimensional
Lebesgue area on a fixed chart. It does not exchange the limit with an
unrestricted global extremization over all HRT embeddings.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology
namespace AdS4CFT3.VaidyaMembrane

def envelopeSquare (ζ u p A B : ℝ) := |leadingSquare ζ u p|+2*|u*p*B-A*(1+p^2)|
def envelope (b ζ u p A B : ℝ) := sqrt (envelopeSquare ζ u p A B)/(b*ζ)^2

theorem correction_le_envelope {e : ℝ} (E : 0≤e) (F : e≤1) (ζ u p A B : ℝ) :
    correctedSquare e ζ u p A B≤envelopeSquare ζ u p A B := by
  let q := u*p*B-A*(1+p^2)
  have D : e*q≤|q| := (mul_le_mul_of_nonneg_left (le_abs_self q) E).trans (by simpa using mul_le_mul_of_nonneg_right F (abs_nonneg q))
  have N := mul_nonneg (sq_nonneg e) (sq_nonneg B)
  change leadingSquare ζ u p+2*e*q-e^2*B^2≤|leadingSquare ζ u p|+2*|q|
  linarith only [D,N,le_abs_self (leadingSquare ζ u p)]

theorem macroscopic_dominated {b K : ℝ} (b0 : 0<b) (L : b≤K) (ζ u p A B : ℝ) :
    |slabArea K b ζ u p A B/K^2|≤envelope b ζ u p A B := by
  have K0 := b0.trans_le L
  rw [slab_density_exact K0.ne' b0.ne']
  have E : K^2*sqrt (correctedSquare (b/K) ζ u p A B)/(b*ζ)^2/K^2=
      sqrt (correctedSquare (b/K) ζ u p A B)/(b*ζ)^2 := by field_simp [K0.ne']
  rw [E,abs_of_nonneg (div_nonneg (sqrt_nonneg _) (sq_nonneg _))]
  exact div_le_div_of_nonneg_right (sqrt_le_sqrt (correction_le_envelope (div_nonneg b0.le K0.le)
    ((div_le_one₀ K0).mpr L) ζ u p A B)) (sq_nonneg _)

structure LargeChart where
  region : Set (ℝ×ℝ)
  measurable : MeasurableSet region
  X : ℝ→ℝ→ℝ
  Z : ℝ→ℝ→ℝ
  timeSlope : ℝ×ℝ→ℝ
  spaceSlope : ℝ×ℝ→ℝ
  timeDepth : ℝ×ℝ→ℝ
  spaceDepth : ℝ×ℝ→ℝ
  mDepth : Measurable (Function.uncurry Z)
  mTimeSlope : Measurable timeSlope
  mSpaceSlope : Measurable spaceSlope
  mTimeDepth : Measurable timeDepth
  mSpaceDepth : Measurable spaceDepth
  depthPositive : ∀s∈region,0<Z s.1 s.2
  xTime : ∀s∈region,HasDerivAt (fun t=>X t s.2) (timeSlope s) s.1
  xSpace : ∀s∈region,HasDerivAt (X s.1) (spaceSlope s) s.2
  zTime : ∀s∈region,HasDerivAt (fun t=>Z t s.2) (timeDepth s) s.1
  zSpace : ∀s∈region,HasDerivAt (Z s.1) (spaceDepth s) s.2

namespace LargeChart

def exactAt (C : LargeChart) (K b : ℝ) (s : ℝ×ℝ) :=
  AdS4CFT3.VaidyaDisk.efArea (fun _=>1/b^3) 1 (slabPoint K b C.X C.Z s.1 s.2)
    (slabT K b (C.timeSlope s) (C.timeDepth s)) (slabY K b (C.spaceSlope s) (C.spaceDepth s))
def area (C : LargeChart) (K b : ℝ) := ∫s in C.region,C.exactAt K b s
def bound (C : LargeChart) (b : ℝ) (s : ℝ×ℝ) :=
  envelope b (C.Z s.1 s.2) (C.timeSlope s) (C.spaceSlope s) (C.timeDepth s) (C.spaceDepth s)
def effective (C : LargeChart) (b : ℝ) (s : ℝ×ℝ) :=
  sqrt (1+(C.spaceSlope s)^2)*localRate (C.Z s.1 s.2) (normalSpeed (C.timeSlope s) (C.spaceSlope s))/b^2

theorem actual_tangents (C : LargeChart) {s : ℝ×ℝ} (S : s∈C.region) (K b : ℝ) :
    AdS4CFT3.AnnularHRT.EventVelocityAt (fun t=>slabPoint K b C.X C.Z t s.2)
      (slabT K b (C.timeSlope s) (C.timeDepth s)) s.1 ∧
    AdS4CFT3.AnnularHRT.EventVelocityAt (slabPoint K b C.X C.Z s.1)
      (slabY K b (C.spaceSlope s) (C.spaceDepth s)) s.2 :=
  physical_slab_jets K b (C.xTime s S) (C.xSpace s S) (C.zTime s S) (C.zSpace s S)

theorem exactAt_formula (C : LargeChart) (K b : ℝ) (s : ℝ×ℝ) :
    C.exactAt K b s=slabArea K b (C.Z s.1 s.2) (C.timeSlope s) (C.spaceSlope s) (C.timeDepth s) (C.spaceDepth s) := rfl

theorem measurable_exact (C : LargeChart) {b K : ℝ} (b0 : b≠0) (K0 : K≠0) : Measurable (C.exactAt K b) := by
  have h : Measurable (fun s:ℝ×ℝ=>C.Z s.1 s.2) := C.mDepth
  have u := C.mTimeSlope; have p := C.mSpaceSlope; have A := C.mTimeDepth; have B := C.mSpaceDepth
  have E (s : ℝ×ℝ) := (C.exactAt_formula K b s).trans (slab_density_exact K0 b0 _ _ _ _)
  simp_rw [show C.exactAt K b=fun s=>K^2*sqrt (correctedSquare (b/K) (C.Z s.1 s.2) (C.timeSlope s) (C.spaceSlope s) (C.timeDepth s) (C.spaceDepth s))/(b*C.Z s.1 s.2)^2 from funext E]
  unfold correctedSquare leadingSquare; fun_prop

theorem integrated_slab_limit (C : LargeChart) {b : ℝ} (b0 : 0<b) (H : IntegrableOn (C.bound b) C.region) :
    Tendsto (fun K=>C.area K b/K^2) atTop (𝓝 (∫s in C.region,C.effective b s)) := by
  have T : Tendsto (fun K=>∫s in C.region,C.exactAt K b s/K^2) atTop (𝓝 (∫s in C.region,C.effective b s)) := by
    apply tendsto_integral_filter_of_dominated_convergence (C.bound b)
    · filter_upwards [eventually_gt_atTop (0:ℝ)] with K K0
      exact ((C.measurable_exact b0.ne' K0.ne').div_const (K^2)).aestronglyMeasurable
    · filter_upwards [eventually_ge_atTop b] with K B
      refine Eventually.of_forall (fun s=>?_) 
      simpa only [Real.norm_eq_abs,C.exactAt_formula,bound] using (macroscopic_dominated b0 B (C.Z s.1 s.2) (C.timeSlope s) (C.spaceSlope s) (C.timeDepth s) (C.spaceDepth s))
    · exact H
    · refine Eventually.of_forall (fun s=>?_) 
      simpa only [C.exactAt_formula,effective] using (macroscopic_slab_density (ζ:=C.Z s.1 s.2) b0 (C.timeSlope s) (C.spaceSlope s) (C.timeDepth s) (C.spaceDepth s))
  simpa only [area,integral_div] using T

end LargeChart
#print axioms LargeChart.integrated_slab_limit
end AdS4CFT3.VaidyaMembrane
