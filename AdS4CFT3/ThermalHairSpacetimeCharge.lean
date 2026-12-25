import AdS4CFT3.ThermalHairWaveReduction

/-!
# The mass integration constant of general time-dependent perturbations

Without a separated ansatz one cannot invert its temporal eigenvalue:
the first-law charge need not vanish. The linearized Hamiltonian and
momentum constraints independently annihilate its radial and temporal
derivatives. Thus its entire spacetime value is determined by one
number on an initial slice. A nonzero number produces a static,
computable forcing in the physical wave operator.
-/
namespace AdS4CFT3.Scalar.Thermal
open Real Set Filter
open scoped Topology
noncomputable section

structure QLorentzHistory (R γ : ℝ) (D F φ v1 v2 : ℝ→ℝ) (m z w vel acc : ℝ→ℝ→ℝ) : Prop where
  slot : ∀ t,QLorentzKGSlot R γ D F φ v1 v2 (m t) (z t) (w t) (acc t)
  scalarTime : ∀ t r,R<r → HasDerivAt (fun a=>w a r) (vel t r) t
  acceleration : ∀ t r,R<r → HasDerivAt (fun a=>vel a r) (acc t r) t
  mixedEinstein : ∀ t r,R<r → HasDerivAt (fun a=>m a r) (qLorentzMassFlow γ r (F r) (deriv φ r) (vel t r)) t

def qLorentzCharge (γ : ℝ) (D F φ : ℝ→ℝ) (m w : ℝ→ℝ→ℝ) (t r : ℝ) :=
  qBFJacobiCurrent γ D F φ (m t) (w t) r

variable {R γ : ℝ} {D F φ v1 v2 : ℝ→ℝ} {m z w vel acc : ℝ→ℝ→ℝ}

lemma QLorentzHistory.charge_radial (A : QBFJacobiBackground R γ D F φ v1)
    (Y : QLorentzHistory R γ D F φ v1 v2 m z w vel acc) (t : ℝ) {r : ℝ} (P : R<r) :
    HasDerivAt (qLorentzCharge γ D F φ m w t) 0 r := by
  let q:=Y.slot t
  apply (((A.lapse r P).fun_mul (q.mass r P)).fun_sub
    (((A.kg r P).const_mul γ).fun_mul (q.scalar r P).hasDerivAt)).congr_deriv
  unfold qBFJacobiMassLoad qBFRadialMomentum; ring

lemma QLorentzHistory.charge_time (Y : QLorentzHistory R γ D F φ v1 v2 m z w vel acc) (t : ℝ) {r : ℝ} (P : R<r) :
    HasDerivAt (fun a=>qLorentzCharge γ D F φ m w a r) 0 t := by
  apply (((Y.mixedEinstein t r P).const_mul (D r)).fun_sub
    ((Y.scalarTime t r P).const_mul (γ*qBFRadialMomentum D F φ r))).congr_deriv
  unfold qLorentzMassFlow qBFRadialMomentum; ring

theorem QLorentzHistory.charge_readout (A : QBFJacobiBackground R γ D F φ v1)
    (Y : QLorentzHistory R γ D F φ v1 v2 m z w vel acc) {r r0 : ℝ} (p : R<r) (p0 : R<r0) (t t0 : ℝ) :
    qLorentzCharge γ D F φ m w t r=qLorentzCharge γ D F φ m w t0 r0 := by
  calc
    _ = qLorentzCharge γ D F φ m w t0 r := is_const_of_deriv_eq_zero
      (fun x=>(Y.charge_time x p).differentiableAt) (fun x=>(Y.charge_time x p).deriv) _ _
    _ = _ := isOpen_Ioi.is_const_of_deriv_eq_zero isPreconnected_Ioi
      (fun _ h=>(Y.charge_radial A t0 h).differentiableAt.differentiableWithinAt)
      (fun _ h=>(Y.charge_radial A t0 h).deriv) p p0

theorem QLorentzHistory.charge_unique (A : QBFJacobiBackground R γ D F φ v1)
    (Y : QLorentzHistory R γ D F φ v1 v2 m z w vel acc) :
    ∃! J : ℝ,∀ t r,R<r → qLorentzCharge γ D F φ m w t r=J := by
  have p:R<R+1:=by linarith
  refine ⟨qLorentzCharge γ D F φ m w 0 (R+1),fun t _ h=>Y.charge_readout A h p t 0,?_⟩
  intro j h; exact (h 0 (R+1) p).symm

lemma qLorentz_charged_momentum {r J : ℝ} {m z w : ℝ→ℝ}
    (C : qBFJacobiCurrent γ D F φ m w r=J) :
    qBFRadialMomentum D F w r=qBFJacobiMomentum D F φ m z w r+
      z r*qBFRadialMomentum D F φ r+qBFBackreactionWeight γ D F φ r*w r+2*J*qBFHairSlope φ r := by
  unfold qBFJacobiCurrent at C; unfold qBFJacobiMomentum qBFBackreactionWeight qBFHairSlope
  linear_combination (norm:=ring_nf) (2*r*deriv φ r)*C

def qLorentzChargedLoad (γ J : ℝ) (D F φ v2 w acc : ℝ→ℝ) (r : ℝ) :=
  qBFJacobiLoad γ J D F φ v2 w r+qArealTimeWeight D F r*acc r

theorem qLorentz_slot_charged {J : ℝ} {m z w acc : ℝ→ℝ}
    (A : QBFJacobiBackground R γ D F φ v1) (Y : QLorentzKGSlot R γ D F φ v1 v2 m z w acc)
    (C : ∀ r,R<r → qBFJacobiCurrent γ D F φ m w r=J) :
    QBFLoadedMode R D F (qLorentzChargedLoad γ J D F φ v2 w acc) w := by
  refine ⟨Y.scalar,?_⟩; intro r h
  have T:=(((Y.kg r h).fun_add ((Y.lapse r h).fun_mul (A.kg r h))).fun_add
    ((A.weight_diff h).hasDerivAt.fun_mul (Y.scalar r h).hasDerivAt)).fun_add ((A.slope_diff h).hasDerivAt.const_mul (2*J))
  apply (T.congr_of_eventuallyEq (qSchwExterior_germ h (fun x p=>qLorentz_charged_momentum (z:=z) (C x p)))).congr_deriv
  unfold qLorentzChargedLoad qBFJacobiLoad qBFJacobiLapseLoad qBFJacobiPotential; simp only [qBFBackreactionWeight]; ring

theorem QLorentzHistory.master_at_charge (A : QBFJacobiBackground R γ D F φ v1)
    (Y : QLorentzHistory R γ D F φ v1 v2 m z w vel acc) {r0 : ℝ} (p0 : R<r0) (t0 t : ℝ) :
    QBFLoadedMode R D F (qLorentzChargedLoad γ (qLorentzCharge γ D F φ m w t0 r0) D F φ v2 (w t) (acc t)) (w t) :=
  qLorentz_slot_charged A (Y.slot t) (fun _ p=>Y.charge_readout A p p0 t t0)

theorem QLorentzHistory.neutral_at_one_event (A : QBFJacobiBackground R γ D F φ v1)
    (Y : QLorentzHistory R γ D F φ v1 v2 m z w vel acc) {r0 t0 : ℝ} (p0 : R<r0)
    (C : qLorentzCharge γ D F φ m w t0 r0=0) (t : ℝ) :
    QBFLoadedMode R D F (qLorentzMasterLoad γ D F φ v2 (w t) (acc t)) (w t) :=
  qLorentz_slot_reduce A (Y.slot t) (fun _ p=>(Y.charge_readout A p p0 t t0).trans C)

#print axioms QLorentzHistory.charge_unique
#print axioms QLorentzHistory.master_at_charge
end
end AdS4CFT3.Scalar.Thermal
