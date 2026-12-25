import AdS4CFT3.ThermalHairJostPhysicalBFAnalytic

/-!
# Robin source, susceptibility, and subtraction-scheme independence

The physical boundary source is j=κ α−β_μ and the measured one-point
amplitude is α. The common homogeneous normalization drops from α/j.
Holomorphy follows wherever the actual mixed source is nonzero. The
half-plane nonvanishing assertion is supplied later by the exterior
Einstein–KG no-kernel theorem, not inserted here as a QFT postulate.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal
open Set Filter
open scoped Topology

variable {R k U0 κ μ ν : ℝ} {D F U f τ : ℝ→ℝ} {x : QBFTrace}

def qJostBoundaryDrive (κ : ℝ) (A B : ℂ) := (κ:ℂ)*A-B

lemma qJostBoundaryDrive_components (κ : ℝ) (A B : ℂ) :
    (qJostBoundaryDrive κ A B).re=κ*A.re-B.re ∧
    (qJostBoundaryDrive κ A B).im=κ*A.im-B.im := by
  simp [qJostBoundaryDrive,Complex.mul_re,Complex.mul_im]

def qJostDrive (G : Jost.Background R k U0 (fun r=>D r*F r) U τ)
    (f : ℝ→ℝ) (x : QBFTrace) (μ κ : ℝ) (z : ℂ) :=
  qJostBoundaryDrive κ (qJostSource G f x z) (qJostResponseAt G f x μ z)
def qJostGreen (G : Jost.Background R k U0 (fun r=>D r*F r) U τ)
    (f : ℝ→ℝ) (x : QBFTrace) (μ κ : ℝ) (z : ℂ) :=
  qJostSource G f x z/qJostDrive G f x μ κ z

lemma qJost_analytic_drive (G : Jost.Background R k U0 (fun r=>D r*F r) U τ)
    (T : QBFStabilityReference R 1 D F U f x) (μ κ : ℝ) {v : ℂ} (p : 0<v.re) :
    AnalyticAt ℂ (qJostDrive G f x μ κ) v := by
  obtain ⟨A,B⟩:=qJost_physical_BF_analytic G T μ p
  exact (analyticAt_const.fun_mul A).fun_sub B

theorem qJost_analytic_green_at (G : Jost.Background R k U0 (fun r=>D r*F r) U τ)
    (T : QBFStabilityReference R 1 D F U f x) {v : ℂ} (p : 0<v.re) (n : qJostDrive G f x μ κ v≠0) :
    AnalyticAt ℂ (qJostGreen G f x μ κ) v :=
  (qJost_physical_BF_analytic G T μ p).1.fun_div (qJost_analytic_drive G T μ κ p) n

lemma qJost_unique_amplitude (G : Jost.Background R k U0 (fun r=>D r*F r) U τ)
    (f : ℝ→ℝ) (x : QBFTrace) {z : ℂ} (n : qJostDrive G f x μ κ z≠0) :
    ∃! χ : ℂ,χ*qJostDrive G f x μ κ z=qJostSource G f x z := by
  refine ⟨qJostGreen G f x μ κ z,div_mul_cancel₀ _ n,?_⟩
  intro b e; exact (eq_div_iff n).mpr e

theorem qJost_drive_scale_invariant (G : Jost.Background R k U0 (fun r=>D r*F r) U τ)
    (f : ℝ→ℝ) (x : QBFTrace) (m : 0<μ) (n : 0<ν) (κ : ℝ) (z : ℂ) :
    qJostDrive G f x ν (κ+qBFScaleShift μ ν) z=qJostDrive G f x μ κ z := by
  have shift:=qBFScaleShift_cocycle zero_lt_one m n
  unfold qJostDrive qJostBoundaryDrive qJostResponseAt
  rw [shift]; push_cast; ring

lemma qJost_green_scale_invariant (G : Jost.Background R k U0 (fun r=>D r*F r) U τ)
    (f : ℝ→ℝ) (x : QBFTrace) (m : 0<μ) (n : 0<ν) (κ : ℝ) (z : ℂ) :
    qJostGreen G f x ν (κ+qBFScaleShift μ ν) z=qJostGreen G f x μ κ z := by
  unfold qJostGreen; rw [qJost_drive_scale_invariant G f x m n]

#print axioms qJost_analytic_green_at
#print axioms qJost_green_scale_invariant
end AdS4CFT3.Scalar.Thermal
