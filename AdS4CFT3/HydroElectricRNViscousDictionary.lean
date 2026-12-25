import AdS4CFT3.HydroElectricRNViscousEntropyProfile
import AdS4CFT3.HydroSoundPoles
import AdS4CFT3.HydroDensityHeatCapacities

/-!
# RN sound-pole damping and a resolved weak sound shock

The damping coefficient is read from the actual infalling polar pole,
not identified by fitting the traveling front. In laboratory units its
value equals η/(2w), where w=3P and η=s/(4π). The corresponding weak
sound closure therefore predicts a width sensitive to the charged brane
and an integrated entropy independent of an arbitrary viscosity fit.
-/
noncomputable section
set_option maxHeartbeats 500000
open Real Complex Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.Spectral.NonlinearRN.Viscous

def shear (r : ℝ) := RN.entropyDensity r/(4*Real.pi)
def damping (Q r : ℝ) := diff (Q^2)/(2*r)

theorem shear_value (r : ℝ) : shear r=r^2 := by unfold shear RN.entropyDensity; field_simp [Real.pi_ne_zero]

theorem real_damping {Q r : ℝ} (rp : 0<r) :
    damping Q r=1/(6*r*(1+Q^2)) ∧ damping Q r=shear r/(2*(3*RN.pressure Q r)) := by
  have sq:0<1+Q^2 := by positivity
  rw [shear_value]; unfold damping diff RN.pressure
  constructor <;> field_simp [rp.ne',sq.ne'] <;> ring

/-- The analytic sound pole itself has this physical-unit quadratic
coefficient. The cubic holomorphic remainder is carried along rather
than suppressed by a constitutive substitution. -/
theorem bulk_pole_damping {Q r : ℝ} (qp : 0<Q) (rp : 0<r) (hot : Q^2<3)
    {α : ℂ} (ac : α^2+1/2=0) : ∃R:ℂ→ℂ,AnalyticAt ℂ R 0 ∧ ∀q:ℂ,
      (r:ℂ)*Sound.root (sq_pos_of_pos qp) hot ac (q/(r:ℂ))=
        α*q-(damping Q r:ℂ)*q^2+q^3*R q := by
  obtain ⟨S,A,E⟩:=Sound.acoustic_dispersion (sq_pos_of_pos qp) hot ac
  let R:=fun q:ℂ=>S (q/(r:ℂ))/(r:ℂ)^2
  have rn:(r:ℂ)≠0 := Complex.ofReal_ne_zero.mpr rp.ne'
  have dc:AnalyticAt ℂ (fun q:ℂ=>q/(r:ℂ)) 0 := analyticAt_id.fun_div analyticAt_const rn
  have sc:AnalyticAt ℂ S ((fun q:ℂ=>q/(r:ℂ)) 0) := by simpa using A
  refine ⟨R,(sc.comp (f:=fun q:ℂ=>q/(r:ℂ)) (x:=0) dc).fun_div analyticAt_const (pow_ne_zero 2 rn),?_⟩
  intro q; rw [E]; unfold R damping; push_cast; field_simp [rn] <;> ring

/-- The travel-layer width in proper boundary coordinates. The signal
frequency and momentum in the source pole are both divided by r. -/
theorem rn_width_entropy {Q r d : ℝ} (rp : 0<r) (hot : Q^2<3) (dp : 0<d) :
    frontWidth d (damping Q r)=4/(3*r*(1+Q^2)*d) ∧
    (∫x:ℝ,localEntropy (shear r) (RN.horizonTemp Q r) d (damping Q r) x)=
      RN.pressure Q r*d^3/(4*RN.horizonTemp Q r) := by
  have pp:0<RN.pressure Q r := by unfold RN.pressure; positivity
  have et:0<shear r := by rw [shear_value]; positivity
  have tp:0<RN.horizonTemp Q r := by unfold RN.horizonTemp; exact div_pos (mul_pos rp (sub_pos.mpr hot)) (by positivity)
  have A:=conformal_front_budget dp et tp pp
  constructor
  · rw [(real_damping rp).1]; unfold frontWidth
    field_simp [rp.ne',dp.ne',show 1+Q^2≠0 by positivity]; ring
  · rw [(real_damping rp).2]; exact A.1

end AdS4CFT3.Planar.Hydro.Spectral.NonlinearRN.Viscous
