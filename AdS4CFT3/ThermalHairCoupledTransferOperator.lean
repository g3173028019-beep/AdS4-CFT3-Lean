import AdS4CFT3.ThermalHairHairyHorizonPotential

/-!
# Physical Regge–Wheeler reduction of the finite-hair master channel

At real frequency the scalar master equation (p w')'=(U−ω²W)w,
p=r²DF, W=r²/(DF), implies an oscillator for ψ=rw whose residual
potential is K=(DF)'/r+U/r². K is signed and includes the actual
derivative of the gravitational coupling in U, not just a probe
mass. The optical singularities cancel from its transfer-energy law.
-/
namespace AdS4CFT3.Scalar.Thermal
open Real Set Filter
open scoped Topology
noncomputable section

def qWaveMomentum (D F w : ℝ→ℝ) (r : ℝ) :=
  qArealSpeed D F r*w r+qBFRadialMomentum D F w r/r
def qWaveRWK (D F U : ℝ→ℝ) (r : ℝ) :=
  deriv (qArealSpeed D F) r/r+U r/r^2
def qWaveEnergy (ω : ℝ) (D F w : ℝ→ℝ) (r : ℝ) :=
  (qWaveMomentum D F w r)^2+ω^2*(qRWField w r)^2
def qWavePairEnergy (ω : ℝ) (D F u v : ℝ→ℝ) (r : ℝ) :=
  qWaveEnergy ω D F u r+qWaveEnergy ω D F v r

abbrev QArealScatteringSlot (R ω : ℝ) (D F U w : ℝ→ℝ) :=
  QBFLoadedMode R D F (fun r=>(U r-ω^2*qArealTimeWeight D F r)*w r) w

lemma qWave_scattering_axis {R ω : ℝ} {D F U u v : ℝ→ℝ} (Q : QArealWavePair R 0 ω D F U u v) :
    QArealScatteringSlot R ω D F U u ∧ QArealScatteringSlot R ω D F U v := by
  have X:qArealLoadX D F U 0 ω u v=(fun r=>(U r-ω^2*qArealTimeWeight D F r)*u r):=by
    funext r; unfold qArealLoadX qKGSecondX; ring
  have Y:qArealLoadY D F U 0 ω u v=(fun r=>(U r-ω^2*qArealTimeWeight D F r)*v r):=by
    funext r; unfold qArealLoadY qKGSecondY; ring
  unfold QArealScatteringSlot; rw [←X,←Y]; exact ⟨Q.x,Q.y⟩

lemma qWaveMomentum_radial {r : ℝ} (D F u : ℝ→ℝ) (n : r≠0) :
    qWaveMomentum D F u r=qArealSpeed D F r*(u r+r*deriv u r) := by
  unfold qWaveMomentum; rw [qRadialMomentum_speed]; field_simp [n]

theorem qWave_RW_system {R ω r : ℝ} {D F U u : ℝ→ℝ}
    (A : QArealOpticalEnd R D F) (p : R<r) (E : DifferentiableAt ℝ (qArealSpeed D F) r)
    (Q : QArealScatteringSlot R ω D F U u) :
    HasDerivAt (qRWField u) (qWaveMomentum D F u r/qArealSpeed D F r) r ∧
    HasDerivAt (qWaveMomentum D F u) ((qWaveRWK D F U r-ω^2/qArealSpeed D F r)*qRWField u r) r := by
  have n:=(A.radius.trans p).ne'
  constructor
  · apply ((hasDerivAt_id' r).fun_mul (Q.scalar r p).hasDerivAt).congr_deriv
    rw [qWaveMomentum_radial D F u n,mul_div_cancel_left₀ _ (A.positive r p).ne']; ring
  · apply ((E.hasDerivAt.fun_mul (Q.scalar r p).hasDerivAt).fun_add ((Q.equation r p).fun_div (hasDerivAt_id' r) n)).congr_deriv
    rw [qRadialMomentum_speed]; unfold qArealTimeWeight qWaveRWK qRWField
    field_simp [n,(A.positive r p).ne']; ring

lemma qWaveEnergy_jet {R ω r : ℝ} {D F U u : ℝ→ℝ} (A : QArealOpticalEnd R D F) (p : R<r)
    (E : DifferentiableAt ℝ (qArealSpeed D F) r) (Q : QArealScatteringSlot R ω D F U u) :
    HasDerivAt (qWaveEnergy ω D F u) (2*qWaveRWK D F U r*qRWField u r*qWaveMomentum D F u r) r := by
  obtain ⟨x,y⟩:=qWave_RW_system A p E Q
  apply ((y.pow 2).add ((x.pow 2).const_mul (ω^2))).congr_deriv
  field_simp [(A.positive r p).ne']; ring

lemma qWaveEnergy_nonneg (ω : ℝ) (D F u : ℝ→ℝ) (r : ℝ) : 0≤qWaveEnergy ω D F u r :=
  add_nonneg (sq_nonneg _) (mul_nonneg (sq_nonneg _) (sq_nonneg _))

lemma qWaveEnergy_null {ω r : ℝ} (D F u : ℝ→ℝ) (W : ω≠0) (p : r≠0) (Z : qWaveEnergy ω D F u r=0) : u r=0 := by
  have y:=sq_nonneg (qWaveMomentum D F u r)
  have t:=mul_nonneg (sq_nonneg ω) (sq_nonneg (qRWField u r))
  unfold qWaveEnergy at Z
  have n:(qRWField u r)^2=0:=(mul_eq_zero.mp (show ω^2*(qRWField u r)^2=0 by linarith)).resolve_left (pow_ne_zero _ W)
  exact (mul_eq_zero.mp (sq_eq_zero_iff.mp n)).resolve_left p

lemma qWavePairEnergy_abs_bound {R ω r d : ℝ} {D F U u v : ℝ→ℝ} (A : QArealOpticalEnd R D F)
    (p : R<r) (W : ω≠0) (E : DifferentiableAt ℝ (qArealSpeed D F) r) (Q : QArealWavePair R 0 ω D F U u v)
    (B : |qWaveRWK D F U r|≤d) :
    |deriv (qWavePairEnergy ω D F u v) r|≤(d/|ω|)*qWavePairEnergy ω D F u v r := by
  obtain ⟨x,y⟩:=qWave_scattering_axis Q
  have dX:=qWaveEnergy_jet A p E x
  have dY:=qWaveEnergy_jet A p E y
  have J:HasDerivAt (qWavePairEnergy ω D F u v) _ r:=dX.fun_add dY
  rw [J.deriv]
  exact (abs_add_le ..).trans ((add_le_add
    (qRWTransfer_point_bound (x:=qRWField u r) (y:=qWaveMomentum D F u r) B W)
    (qRWTransfer_point_bound (x:=qRWField v r) (y:=qWaveMomentum D F v r) B W)).trans_eq (by unfold qWavePairEnergy qWaveEnergy; ring))

#print axioms qWave_RW_system
#print axioms qWavePairEnergy_abs_bound
end
end AdS4CFT3.Scalar.Thermal
