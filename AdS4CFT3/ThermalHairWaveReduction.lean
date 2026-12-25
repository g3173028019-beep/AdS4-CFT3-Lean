import AdS4CFT3.ThermalHairOpticalClock
import AdS4CFT3.ThermalHairVelocityJets

/-!
# The time-dependent coupled homogeneous master equation and converse

At a static background the scalar acceleration enters the radial
variation of the KG momentum as +r²/(D F) δφ_tt. The linearized
Einstein equations keep the metric fields m=δM and z=δχ. We eliminate
both, retaining the gravitational derivative potential, then rebuild
the mass and KG equation. In the frequency application the vanishing
constraint charge follows from the actual mixed Einstein equation;
it is not a replacement for that equation.
-/
namespace AdS4CFT3.Scalar.Thermal
open Real Set Filter
open scoped Topology
noncomputable section

/-- An instantaneous slot of the linearized areal EKG equations:
acc is the time curvature of the scalar perturbation. -/
structure QLorentzKGSlot (R γ : ℝ) (D F φ v1 v2 m z w acc : ℝ→ℝ) : Prop where
  scalar : ∀ r, R<r → DifferentiableAt ℝ w r
  mass : ∀ r, R<r → HasDerivAt m (qBFJacobiMassLoad γ F φ v1 m w r) r
  lapse : ∀ r, R<r → HasDerivAt z (qBFJacobiLapseLoad γ φ w r) r
  kg : ∀ r, R<r → HasDerivAt (qBFJacobiMomentum D F φ m z w)
    (D r*r^2*(v2 r*w r-z r*v1 r)+qArealTimeWeight D F r*acc r) r

def qLorentzMasterLoad (γ : ℝ) (D F φ v2 w acc : ℝ→ℝ) (r : ℝ) :=
  qBFJacobiPotential γ D F φ v2 r*w r+qArealTimeWeight D F r*acc r

lemma qLorentzNeutralMomentum {γ r : ℝ} {D F φ m z w : ℝ→ℝ}
    (C : qBFJacobiCurrent γ D F φ m w r=0) :
    qBFRadialMomentum D F w r=qBFJacobiMomentum D F φ m z w r+
      z r*qBFRadialMomentum D F φ r+qBFBackreactionWeight γ D F φ r*w r := by
  unfold qBFJacobiCurrent at C
  unfold qBFJacobiMomentum qBFBackreactionWeight
  linear_combination (norm:=ring_nf) (2*r*deriv φ r)*C

theorem qLorentz_slot_reduce {R γ : ℝ} {D F φ v1 v2 m z w acc : ℝ→ℝ}
    (A : QBFJacobiBackground R γ D F φ v1) (Q : QLorentzKGSlot R γ D F φ v1 v2 m z w acc)
    (C : ∀ r,R<r → qBFJacobiCurrent γ D F φ m w r=0) :
    QBFLoadedMode R D F (qLorentzMasterLoad γ D F φ v2 w acc) w := by
  refine ⟨Q.scalar,?_⟩; intro r p
  have J:=((Q.kg r p).fun_add ((Q.lapse r p).fun_mul (A.kg r p))).fun_add
    ((A.weight_diff p).hasDerivAt.fun_mul (Q.scalar r p).hasDerivAt)
  apply (J.congr_of_eventuallyEq (show qBFRadialMomentum D F w=ᶠ[𝓝 r] _ from
    qSchwExterior_germ p (fun t q=>qLorentzNeutralMomentum (z:=z) (C t q)))).congr_deriv
  unfold qLorentzMasterLoad qBFJacobiPotential qBFJacobiLapseLoad
  simp only [qBFBackreactionWeight]; ring

theorem qLorentz_slot_rebuild {R γ : ℝ} {D F φ v1 v2 z w acc : ℝ→ℝ}
    (A : QBFJacobiBackground R γ D F φ v1) (N : ∀ r,R<r → D r≠0)
    (Q : QBFLoadedMode R D F (qLorentzMasterLoad γ D F φ v2 w acc) w)
    (Z : ∀ r,R<r → HasDerivAt z (qBFJacobiLapseLoad γ φ w r) r) :
    QLorentzKGSlot R γ D F φ v1 v2 (qBFMassRebuild γ 0 D F φ w) z w acc := by
  refine ⟨Q.scalar,fun r p=>qBFMassRebuild_equation A p (N r p) (Q.scalar r p),Z,?_⟩
  intro r p
  have J:=((Q.equation r p).fun_sub ((Z r p).fun_mul (A.kg r p))).fun_sub
    ((A.weight_diff p).hasDerivAt.fun_mul (Q.scalar r p).hasDerivAt)
  apply (J.congr_of_eventuallyEq (show qBFJacobiMomentum D F φ (qBFMassRebuild γ 0 D F φ w) z w=ᶠ[𝓝 r] _ from by
    filter_upwards [Ioi_mem_nhds p] with t q
    have c:=qLorentzNeutralMomentum (z:=z) (qBFMassRebuild_readout (γ:=γ) (J:=0) (F:=F) (φ:=φ) (w:=w) (N t q))
    linear_combination -c)).congr_deriv
  unfold qLorentzMasterLoad qBFJacobiPotential qBFJacobiLapseLoad
  simp only [qBFBackreactionWeight]; ring

def qArealLoadX (D F U : ℝ→ℝ) (s ω : ℝ) (u v : ℝ→ℝ) (r : ℝ) :=
  U r*u r+qArealTimeWeight D F r*qKGSecondX s ω (u r) (v r)
def qArealLoadY (D F U : ℝ→ℝ) (s ω : ℝ) (u v : ℝ→ℝ) (r : ℝ) :=
  U r*v r+qArealTimeWeight D F r*qKGSecondY s ω (u r) (v r)

structure QArealWavePair (R s ω : ℝ) (D F U u v : ℝ→ℝ) : Prop where
  x : QBFLoadedMode R D F (qArealLoadX D F U s ω u v) u
  y : QBFLoadedMode R D F (qArealLoadY D F U s ω u v) v

/-- The mixed equation is given as a velocity equation, *not* as
neutrality for m. Both the scalar and the two metric fields rotate
with the same time phase. -/
structure QLorentzCoupledPair (R γ s ω : ℝ) (D F φ v1 v2 mx my zx zy u v : ℝ→ℝ) : Prop where
  x : QLorentzKGSlot R γ D F φ v1 v2 mx zx u (fun r=>qKGSecondX s ω (u r) (v r))
  y : QLorentzKGSlot R γ D F φ v1 v2 my zy v (fun r=>qKGSecondY s ω (u r) (v r))
  flowX : ∀ r,R<r → s*mx r-ω*my r=qLorentzMassFlow γ r (F r) (deriv φ r) (s*u r-ω*v r)
  flowY : ∀ r,R<r → s*my r+ω*mx r=qLorentzMassFlow γ r (F r) (deriv φ r) (s*v r+ω*u r)

theorem QLorentzCoupledPair.mass_reduced {R γ s ω : ℝ} {D F φ v1 v2 mx my zx zy u v : ℝ→ℝ}
    (Q : QLorentzCoupledPair R γ s ω D F φ v1 v2 mx my zx zy u v) (n : s^2+ω^2≠0)
    {r : ℝ} (p : R<r) :
    mx r=γ*r^2*F r*deriv φ r*u r ∧ my r=γ*r^2*F r*deriv φ r*v r := by
  simpa only [one_mul] using qLorentzFlow_invert (A:=1) (B:=γ*r^2*F r*deriv φ r)
    (m:=mx r) (n:=my r) (u:=u r) (v:=v r) n (by simpa [qLorentzMassFlow] using Q.flowX r p)
    (by simpa [qLorentzMassFlow] using Q.flowY r p)

theorem QLorentzCoupledPair.master {R γ s ω : ℝ} {D F φ v1 v2 mx my zx zy u v : ℝ→ℝ}
    (A : QBFJacobiBackground R γ D F φ v1) (Q : QLorentzCoupledPair R γ s ω D F φ v1 v2 mx my zx zy u v)
    (n : s^2+ω^2≠0) : QArealWavePair R s ω D F (qBFJacobiPotential γ D F φ v2) u v := by
  constructor
  · apply qLorentz_slot_reduce A Q.x
    intro r p; unfold qBFJacobiCurrent qBFRadialMomentum
    rw [(Q.mass_reduced n p).1]; ring
  · apply qLorentz_slot_reduce A Q.y
    intro r p; unfold qBFJacobiCurrent qBFRadialMomentum
    rw [(Q.mass_reduced n p).2]; ring

#print axioms qLorentz_slot_rebuild
#print axioms QLorentzCoupledPair.master
end
end AdS4CFT3.Scalar.Thermal
