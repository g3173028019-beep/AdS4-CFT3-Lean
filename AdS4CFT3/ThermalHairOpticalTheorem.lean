import AdS4CFT3.ThermalHairBaldComplexStability

/-!
# Finite real-frequency absorption from the two actual AdS ends

For the convention exp(iωt), with mixed drive j=κα−β and response α,
−Im(α/j) has the sign of ω. In fact the equality is quantitative, even
at a strongly deformed but real double-trace κ: the entire imaginary
part is fixed by the ingoing horizon area and normalized amplitude.
There is no division by j in the primary optical identity. The
reactive boundary term changes under κ; the absorptive inverse
response is independent of κ at fixed field.
-/
namespace AdS4CFT3.Scalar.Thermal
open Real Set Filter
open scoped Topology
noncomputable section

def qMixedDrive (κ : ℝ) (x : QBFTrace) := κ*x.source-x.response
def qMixedDriveSquare (κ : ℝ) (x y : QBFTrace) := (qMixedDrive κ x)^2+(qMixedDrive κ y)^2
def qBFSourceSquare (x y : QBFTrace) := x.source^2+y.source^2

def qMixedSusceptReal (κ : ℝ) (x y : QBFTrace) :=
  (x.source*qMixedDrive κ x+y.source*qMixedDrive κ y)/qMixedDriveSquare κ x y
def qMixedSusceptImag (κ : ℝ) (x y : QBFTrace) :=
  (y.source*qMixedDrive κ x-x.source*qMixedDrive κ y)/qMixedDriveSquare κ x y
def qMixedInverseReal (κ : ℝ) (x y : QBFTrace) :=
  (x.source*qMixedDrive κ x+y.source*qMixedDrive κ y)/qBFSourceSquare x y
def qMixedInverseImag (κ : ℝ) (x y : QBFTrace) :=
  (x.source*qMixedDrive κ y-y.source*qMixedDrive κ x)/qBFSourceSquare x y

lemma qBF_current_drive (κ : ℝ) (x y : QBFTrace) :
    x.source*qMixedDrive κ y-y.source*qMixedDrive κ x=x.pair y := by
  unfold qMixedDrive QBFTrace.pair; ring

lemma qMixedSusceptImag_pair (κ : ℝ) (x y : QBFTrace) :
    qMixedSusceptImag κ x y= -(x.pair y)/qMixedDriveSquare κ x y := by
  unfold qMixedSusceptImag; rw [←qBF_current_drive κ]; ring

lemma qMixedInverseImag_pair (κ : ℝ) (x y : QBFTrace) :
    qMixedInverseImag κ x y=x.pair y/qBFSourceSquare x y := by
  unfold qMixedInverseImag; rw [qBF_current_drive]

lemma qMixedDriveSquare_pos {κ : ℝ} {x y : QBFTrace} (J : x.pair y≠0) : 0<qMixedDriveSquare κ x y := by
  unfold qMixedDriveSquare
  apply lt_of_le_of_ne (add_nonneg (sq_nonneg _) (sq_nonneg _))
  intro h; apply J
  have X : qMixedDrive κ x=0:=by nlinarith [sq_nonneg (qMixedDrive κ x),sq_nonneg (qMixedDrive κ y)]
  have Y : qMixedDrive κ y=0:=by nlinarith [sq_nonneg (qMixedDrive κ x),sq_nonneg (qMixedDrive κ y)]
  rw [←qBF_current_drive κ,X,Y]; ring

lemma qBFSourceSquare_pos {x y : QBFTrace} (J : x.pair y≠0) : 0<qBFSourceSquare x y := by
  unfold qBFSourceSquare
  apply lt_of_le_of_ne (add_nonneg (sq_nonneg _) (sq_nonneg _))
  intro h; apply J
  have X:x.source=0:=by nlinarith [sq_nonneg x.source,sq_nonneg y.source]
  have Y:y.source=0:=by nlinarith [sq_nonneg x.source,sq_nonneg y.source]
  simp [QBFTrace.pair,X,Y]

/-- Exact area-flux matching for the real-frequency problem, including
zero horizon data; compares a genuine conserved current at both ends. -/
theorem bald_scattering_optical_identity {R μ lam ω a b : ℝ} {u v : ℝ→ℝ} {x y : QBFTrace}
    (P : 0<R) (N : 1<3*R^2) (M : 0<μ) (Q : QSchwFrequencyPair R lam 0 ω u v)
    (I : QSchwIngoingPair R 0 ω u v a b) (X : QBFScalarTraceAt μ u x) (Y : QBFScalarTraceAt μ v y) :
    x.pair y=R^2*ω*(a^2+b^2) := by
  obtain ⟨p,q⟩:=qSchwFrequencyPair_scattering_axis Q
  simpa only [one_mul] using bf_equal_spectral_horizon_boundary M p q (tendsto_const_nhds (x:=(1:ℝ)))
    (qSchw_metric_conformal R) X Y (qEF_scattering_horizon_absorption P N I)

theorem bald_absorptive_susceptibility {R μ lam ω a b : ℝ} {u v : ℝ→ℝ} {x y : QBFTrace}
    (P : 0<R) (N : 1<3*R^2) (M : 0<μ) (Q : QSchwFrequencyPair R lam 0 ω u v)
    (I : QSchwIngoingPair R 0 ω u v a b) (X : QBFScalarTraceAt μ u x) (Y : QBFScalarTraceAt μ v y)
    (κ : ℝ) (W : ω≠0) (H : 0<a^2+b^2) :
    0<qMixedDriveSquare κ x y ∧ 0<qBFSourceSquare x y ∧
    -(qMixedSusceptImag κ x y)/ω=R^2*(a^2+b^2)/qMixedDriveSquare κ x y ∧
    qMixedInverseImag κ x y/ω=R^2*(a^2+b^2)/qBFSourceSquare x y := by
  have A:=bald_scattering_optical_identity P N M Q I X Y
  have nz:x.pair y≠0:=A ▸ mul_ne_zero (mul_ne_zero (sq_pos_of_pos P).ne' W) H.ne'
  refine ⟨qMixedDriveSquare_pos nz,qBFSourceSquare_pos nz,?_,?_⟩
  · rw [qMixedSusceptImag_pair,A]; field_simp [W,(qMixedDriveSquare_pos (κ:=κ) nz).ne']
  · rw [qMixedInverseImag_pair,A]; field_simp [W,(qBFSourceSquare_pos nz).ne']

/-- The zero-flux real Robin problem has zero ingoing horizon amplitude
at any nonzero real frequency. This statement alone is not horizon
uniqueness for arbitrary singular endpoint domains. -/
theorem bald_conservative_real_frequency_dark_tip {R μ κ lam ω a b : ℝ} {u v : ℝ→ℝ} {x y : QBFTrace}
    (P : 0<R) (N : 1<3*R^2) (M : 0<μ) (W : ω≠0)
    (Q : QSchwFrequencyPair R lam 0 ω u v) (I : QSchwIngoingPair R 0 ω u v a b)
    (X : QBFScalarTraceAt μ u x) (Y : QBFScalarTraceAt μ v y)
    (BX : x.response=κ*x.source) (BY : y.response=κ*y.source) : a=0 ∧ b=0 := by
  have e:=bald_scattering_optical_identity P N M Q I X Y
  rw [qBFTrace_mixed_pair BX BY] at e
  have d:=(mul_eq_zero.mp e.symm).resolve_left (mul_ne_zero (sq_pos_of_pos P).ne' W)
  constructor <;> nlinarith [sq_nonneg a,sq_nonneg b]

#print axioms bald_scattering_optical_identity
#print axioms bald_absorptive_susceptibility
end
end AdS4CFT3.Scalar.Thermal
