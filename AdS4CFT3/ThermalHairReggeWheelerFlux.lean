import AdS4CFT3.ThermalHairOpticalTheorem

/-!
# A regular transfer-energy equation for the actual BF scattering wave

Densitization ψ=r u and its tortoise momentum y=F dψ/dr cancel the
singular 1/F frequency terms in d(y²+ω²ψ²)/dr. This gives a real
Gronwall inequality *in horizon-regular areal distance*. It is the
ingredient missing from an optical-theorem argument: zero absorption
then forces an actual smooth ingoing solution to vanish, not just its
two horizon amplitudes.
-/
namespace AdS4CFT3.Scalar.Thermal
open Real Set Filter
open scoped Topology
noncomputable section

def qRWField (u : ℝ→ℝ) (r : ℝ) := r*u r
def qRWMomentum (R : ℝ) (u : ℝ→ℝ) (r : ℝ) :=
  qSchwF R r*u r+qBFRadialMomentum (fun _=>1) (qSchwF R) u r/r

/-- Reduced optical potential V_RW/F. The −1/4 is the physical
m²+2 = −9/4+2; the mass term is the actual hyperbolic vacuum mass. -/
def qRWSchwarzPotential (R lam r : ℝ) := -(1/4:ℝ)+lam/r^2+2*qVacMass R/r^3

def qRWTransferEnergy (R ω : ℝ) (u : ℝ→ℝ) (r : ℝ) :=
  (qRWMomentum R u r)^2+ω^2*(qRWField u r)^2

abbrev QSchwScatteringMode (R lam ω : ℝ) (u : ℝ→ℝ) :=
  QBFLoadedMode R (fun _=>1) (qSchwF R) (qBFModeLoad (qSchwAngularPotential lam) (qSchwTimeWeight R) (ω^2) u) u

lemma qRWMomentum_radial {R r : ℝ} (u : ℝ→ℝ) (n : r≠0) :
    qRWMomentum R u r=qSchwF R r*(u r+r*deriv u r) := by
  unfold qRWMomentum qBFRadialMomentum
  field_simp [n]

lemma qRWField_jet {R r : ℝ} {u : ℝ→ℝ} (p : r≠0) (F : qSchwF R r≠0) (U : DifferentiableAt ℝ u r) :
    HasDerivAt (qRWField u) (qRWMomentum R u r/qSchwF R r) r := by
  apply ((hasDerivAt_id' r).fun_mul U.hasDerivAt).congr_deriv
  rw [qRWMomentum_radial u p,mul_div_cancel_left₀ _ F]; ring

lemma qRW_potential_identity {R lam r : ℝ} (p : r≠0) :
    qBlackD r (qVacMass R) 0/r+qSchwAngularPotential lam r/r^2=qRWSchwarzPotential R lam r := by
  unfold qBlackD qSchwAngularPotential qSchwPotential qRWSchwarzPotential
  field_simp [p]; ring

theorem qRWMomentum_jet {R lam ω r : ℝ} {u : ℝ→ℝ} (P : 0<R) (N : 1<3*R^2) (U : R<r)
    (Q : QSchwScatteringMode R lam ω u) : HasDerivAt (qRWMomentum R u)
      ((qRWSchwarzPotential R lam r-ω^2/qSchwF R r)*qRWField u r) r := by
  have n:=(P.trans U).ne'
  have F:HasDerivAt (qSchwF R) (qBlackD r (qVacMass R) 0) r:=
    qBlack_jet n (hasDerivAt_const r (qVacMass R))
  apply ((F.fun_mul (Q.scalar r U).hasDerivAt).fun_add ((Q.equation r U).fun_div (hasDerivAt_id' r) n)).congr_deriv
  rw [←qRW_potential_identity n]
  unfold qBFModeLoad qSchwTimeWeight qBFRadialMomentum qRWField
  field_simp [n,(qSchwF_pos P N U).ne']; ring

/-- The singular frequency terms cancel exactly at each point; no
surface limit or general mode completeness is involved in this ODE. -/
theorem qRWTransferEnergy_jet {R lam ω r : ℝ} {u : ℝ→ℝ} (P : 0<R) (N : 1<3*R^2) (U : R<r)
    (Q : QSchwScatteringMode R lam ω u) : HasDerivAt (qRWTransferEnergy R ω u)
      (2*qRWSchwarzPotential R lam r*qRWField u r*qRWMomentum R u r) r := by
  have F:=qSchwF_pos P N U
  have d:=qRWField_jet (P.trans U).ne' F.ne' (Q.scalar r U)
  apply (((qRWMomentum_jet P N U Q).pow 2).add ((d.pow 2).const_mul (ω^2))).congr_deriv
  field_simp [F.ne']; ring

lemma qRWTransferEnergy_nonneg (R ω : ℝ) (u : ℝ→ℝ) (r : ℝ) : 0≤qRWTransferEnergy R ω u r :=
  add_nonneg (sq_nonneg _) (mul_nonneg (sq_nonneg _) (sq_nonneg _))

lemma qRWTransferEnergy_zero {R ω r : ℝ} (u : ℝ→ℝ) (p : r≠0) (W : ω≠0) :
    qRWTransferEnergy R ω u r=0 → u r=0 := by
  intro e
  have J:0≤(qRWMomentum R u r)^2:=sq_nonneg _
  have K:0≤ω^2*(qRWField u r)^2:=mul_nonneg (sq_nonneg _) (sq_nonneg _)
  unfold qRWTransferEnergy at e
  have y:(qRWField u r)^2=0:=(mul_eq_zero.mp (show ω^2*(qRWField u r)^2=0 by linarith)).resolve_left (pow_ne_zero _ W)
  exact (mul_eq_zero.mp (sq_eq_zero_iff.mp y)).resolve_left p

#print axioms qRWMomentum_jet
#print axioms qRWTransferEnergy_jet
end
end AdS4CFT3.Scalar.Thermal
