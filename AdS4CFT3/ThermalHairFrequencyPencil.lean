import AdS4CFT3.ThermalHairNoGrowingBald
import AdS4CFT3.ThermalHairIngoingCurrent

/-!
# The complex-frequency KG pencil in real components

Our convention is exp((s+iω)t). Squaring it gives the real diagonal
s²−ω² and skew off-diagonal 2sω. We differentiate the actual two time
factors twice, including their time rotation, and relate the resulting
two residuals to the pair of radial momentum equations. Thus the
non-selfadjoint ingoing spectral problem is not postulated to be a
selfadjoint eigenproblem with real frequencies.
-/
namespace AdS4CFT3.Scalar.Thermal
open Real Set Filter
open scoped Topology
noncomputable section

def qKGTimeX (s ω a b t : ℝ) := Real.exp (s*t)*qEFRotX (ω*t) a b
def qKGTimeY (s ω a b t : ℝ) := Real.exp (s*t)*qEFRotY (ω*t) a b

def qKGFirstX (s ω a b : ℝ) := s*a-ω*b
def qKGFirstY (s ω a b : ℝ) := s*b+ω*a
def qKGSecondX (s ω a b : ℝ) := (s^2-ω^2)*a-2*s*ω*b
def qKGSecondY (s ω a b : ℝ) := (s^2-ω^2)*b+2*s*ω*a

lemma qKGTimeX_jet (s ω a b t : ℝ) : HasDerivAt (qKGTimeX s ω a b)
    (qKGTimeX s ω (qKGFirstX s ω a b) (qKGFirstY s ω a b) t) t := by
  have A:HasDerivAt (fun x : ℝ=>ω*x) ω t:=by simpa using (hasDerivAt_id' t).const_mul ω
  apply ((qKGExp_jet s t).fun_mul (qEFRotX_jet A (hasDerivAt_const t a) (hasDerivAt_const t b))).congr_deriv
  unfold qKGTimeX qKGFirstX qKGFirstY qEFRotX qEFRotY; ring

lemma qKGTimeY_jet (s ω a b t : ℝ) : HasDerivAt (qKGTimeY s ω a b)
    (qKGTimeY s ω (qKGFirstX s ω a b) (qKGFirstY s ω a b) t) t := by
  have A:HasDerivAt (fun x : ℝ=>ω*x) ω t:=by simpa using (hasDerivAt_id' t).const_mul ω
  apply ((qKGExp_jet s t).fun_mul (qEFRotY_jet A (hasDerivAt_const t a) (hasDerivAt_const t b))).congr_deriv
  unfold qKGTimeY qKGFirstX qKGFirstY qEFRotX qEFRotY; ring

lemma qKGTime_second_coeff (s ω a b : ℝ) :
    qKGFirstX s ω (qKGFirstX s ω a b) (qKGFirstY s ω a b)=qKGSecondX s ω a b ∧
    qKGFirstY s ω (qKGFirstX s ω a b) (qKGFirstY s ω a b)=qKGSecondY s ω a b := by
  unfold qKGFirstX qKGFirstY qKGSecondX qKGSecondY; constructor <;> ring

lemma qKGTime_second (s ω a b t : ℝ) :
    deriv (deriv (qKGTimeX s ω a b)) t=qKGTimeX s ω (qKGSecondX s ω a b) (qKGSecondY s ω a b) t ∧
    deriv (deriv (qKGTimeY s ω a b)) t=qKGTimeY s ω (qKGSecondX s ω a b) (qKGSecondY s ω a b) t := by
  obtain ⟨c,d⟩:=qKGTime_second_coeff s ω a b
  have x : deriv (qKGTimeX s ω a b)=qKGTimeX s ω (qKGFirstX s ω a b) (qKGFirstY s ω a b) :=
    funext fun t=>(qKGTimeX_jet s ω a b t).deriv
  have y : deriv (qKGTimeY s ω a b)=qKGTimeY s ω (qKGFirstX s ω a b) (qKGFirstY s ω a b) :=
    funext fun t=>(qKGTimeY_jet s ω a b t).deriv
  rw [x,y,(qKGTimeX_jet ..).deriv,(qKGTimeY_jet ..).deriv,c,d]; exact ⟨rfl,rfl⟩

def qSchwFrequencyLoadX (R lam s ω : ℝ) (u v : ℝ→ℝ) (r : ℝ) :=
  qSchwAngularPotential lam r*u r+qSchwTimeWeight R r*qKGSecondX s ω (u r) (v r)
def qSchwFrequencyLoadY (R lam s ω : ℝ) (u v : ℝ→ℝ) (r : ℝ) :=
  qSchwAngularPotential lam r*v r+qSchwTimeWeight R r*qKGSecondY s ω (u r) (v r)

structure QSchwFrequencyPair (R lam s ω : ℝ) (u v : ℝ→ℝ) : Prop where
  realPart : QBFLoadedMode R (fun _=>1) (qSchwF R) (qSchwFrequencyLoadX R lam s ω u v) u
  imagPart : QBFLoadedMode R (fun _=>1) (qSchwF R) (qSchwFrequencyLoadY R lam s ω u v) v

/-- Residuals in the angular-reduced wave operator at any time, with
time curvature supplied by differentiation and not by a guessed sign. -/
theorem qSchw_frequency_residuals {R lam s ω : ℝ} {u v : ℝ→ℝ}
    (Q : QSchwFrequencyPair R lam s ω u v) {r : ℝ} (p : R<r) (t : ℝ) :
    qKGTimeX s ω (qSchwAngularResidual R lam u r) (qSchwAngularResidual R lam v r) t=
      qSchwTimeWeight R r*deriv (deriv (qKGTimeX s ω (u r) (v r))) t ∧
    qKGTimeY s ω (qSchwAngularResidual R lam u r) (qSchwAngularResidual R lam v r) t=
      qSchwTimeWeight R r*deriv (deriv (qKGTimeY s ω (u r) (v r))) t := by
  have x:=(Q.realPart.equation r p).deriv
  have y:=(Q.imagPart.equation r p).deriv
  rw [qSchwMomentum_real] at x y
  obtain ⟨a,b⟩:=qKGTime_second s ω (u r) (v r) t
  unfold qSchwAngularResidual
  rw [x,y,a,b]; unfold qSchwFrequencyLoadX qSchwFrequencyLoadY qKGTimeX qKGTimeY qEFRotX qEFRotY
  constructor <;> ring

lemma qSchwFrequencyPair_real_axis {R lam s : ℝ} {u v : ℝ→ℝ}
    (Q : QSchwFrequencyPair R lam s 0 u v) : QSchwLaplaceMode R lam s u ∧ QSchwLaplaceMode R lam s v := by
  have X : qSchwFrequencyLoadX R lam s 0 u v=(fun r=>(qSchwPotential r+qSchwLaplaceShift R lam s r)*u r) := by
    funext r; unfold qSchwFrequencyLoadX qSchwAngularPotential qKGSecondX qSchwLaplaceShift; ring
  have Y : qSchwFrequencyLoadY R lam s 0 u v=(fun r=>(qSchwPotential r+qSchwLaplaceShift R lam s r)*v r) := by
    funext r; unfold qSchwFrequencyLoadY qSchwAngularPotential qKGSecondY qSchwLaplaceShift; ring
  unfold QSchwLaplaceMode; rw [←X,←Y]; exact ⟨Q.realPart,Q.imagPart⟩

lemma qSchwFrequencyPair_scattering_axis {R lam ω : ℝ} {u v : ℝ→ℝ}
    (Q : QSchwFrequencyPair R lam 0 ω u v) :
    QBFLoadedMode R (fun _=>1) (qSchwF R) (qBFModeLoad (qSchwAngularPotential lam) (qSchwTimeWeight R) (ω^2) u) u ∧
    QBFLoadedMode R (fun _=>1) (qSchwF R) (qBFModeLoad (qSchwAngularPotential lam) (qSchwTimeWeight R) (ω^2) v) v := by
  have X : qSchwFrequencyLoadX R lam 0 ω u v=qBFModeLoad (qSchwAngularPotential lam) (qSchwTimeWeight R) (ω^2) u := by
    funext r; unfold qSchwFrequencyLoadX qKGSecondX qBFModeLoad; ring
  have Y : qSchwFrequencyLoadY R lam 0 ω u v=qBFModeLoad (qSchwAngularPotential lam) (qSchwTimeWeight R) (ω^2) v := by
    funext r; unfold qSchwFrequencyLoadY qKGSecondY qBFModeLoad; ring
  exact ⟨X ▸ Q.realPart,Y ▸ Q.imagPart⟩

#print axioms qSchw_frequency_residuals
end
end AdS4CFT3.Scalar.Thermal
