import AdS4CFT3.ThermalHairCharacteristicChart

/-!
# Equivalence of the master KG differential operator in two gauges

Differentiation of the true Schwarzschild radial momentum yields two
equal mixed terms. The acceleration multiplied by r²/(DF) cancels
exactly against static time curvature. The advanced-time conservation
law is therefore connected to the original Einstein constraints at a
spacetime event, not simply an abstract energy for a stipulated PDE.
-/
namespace AdS4CFT3.Scalar.Thermal
open Real Set Filter
open scoped Topology
noncomputable section

variable {R : ℝ} {D F U τ : ℝ→ℝ} {h : QBFArealChart→ℝ}

def qCharOperatorJet (D F : ℝ→ℝ) (h : QBFArealChart→ℝ) (v r : ℝ) :=
  qBFRadPartial (qAdvSpatialFlux D F h) v r+2*r^2*qBFRadPartial (qAdvVelocity h) v r+
    2*r*qBFParamPartial h v r+qArealTimeWeight D F r*qBFParamPartial (qAdvVelocity h) v r

lemma qChar_static_operator_jet (N : QArealOpticalEnd R D F)
    (C : ∀ v r,R<r → ContDiffAt ℝ 2 h (v,r)) (P : ∀ r,R<r → DifferentiableAt ℝ (qBFJacobiPrincipal D F) r)
    (Z : ∀ r,R<r → HasDerivAt τ (qArealSpeed D F r)⁻¹ r) {r : ℝ} (p : R<r) (t : ℝ) :
    HasDerivAt (qBFRadialMomentum D F (qCharLift τ h t)) (qCharOperatorJet D F h (t+τ r) r) r := by
  let v:=t+τ r
  have c:=C v r p
  have j:=(qChar_curve_jet t (Z r p) (qAdvSpatialFlux_diff c (P r p))).fun_add
    (((hasDerivAt_id' r).fun_pow 2).fun_mul (qChar_curve_jet t (Z r p) (qAdvVelocity_diff c)))
  apply (j.congr_of_eventuallyEq (qSchwExterior_germ p (fun x a=>qChar_radial_split (t:=t) (h:=h)
    (N.positive x a).ne' (Z x a) ((C _ x a).differentiableAt (by norm_num))))).congr_deriv
  rw [qAdvFlux_cross c (P r p)]
  unfold qCharOperatorJet qArealTimeWeight qCharLift qAdvVelocity
  rw [show qBFJacobiPrincipal D F r=r^2*qArealSpeed D F r by unfold qBFJacobiPrincipal qArealSpeed; ring]
  field_simp [(N.positive r p).ne']; ring

def QCharStaticEquation (R : ℝ) (D F U τ : ℝ→ℝ) (h : QBFArealChart→ℝ) : Prop :=
  ∀ t r,R<r → HasDerivAt (qBFRadialMomentum D F (qCharLift τ h t))
    (U r*qCharLift τ h t r+qArealTimeWeight D F r*qCharLift τ (qAdvVelocity (qAdvVelocity h)) t r) r

lemma qChar_slice_momentum_jet (C : ∀ v r,R<r → ContDiffAt ℝ 2 h (v,r))
    (P : ∀ r,R<r → DifferentiableAt ℝ (qBFJacobiPrincipal D F) r) {r : ℝ} (p : R<r) (v : ℝ) :
    HasDerivAt (qBFRadialMomentum D F (qBFFamilySlice h v)) (qBFRadPartial (qAdvSpatialFlux D F h) v r) r := by
  exact (qBFrad_slice_jet (qAdvSpatialFlux_diff (C v r p) (P r p))).congr_of_eventuallyEq
    (qSchwExterior_germ p (fun x q=>qAdvFlux_slice (D:=D) (F:=F) (C v x q)))

theorem qChar_wave_of_static_equation (N : QArealOpticalEnd R D F)
    (C : ∀ v r,R<r → ContDiffAt ℝ 2 h (v,r)) (P : ∀ r,R<r → DifferentiableAt ℝ (qBFJacobiPrincipal D F) r)
    (Z : ∀ r,R<r → HasDerivAt τ (qArealSpeed D F r)⁻¹ r) (Q : QCharStaticEquation R D F U τ h) :
    QCharacteristicWave R D F U (qBFFamilySlice h) (qBFParamPartial h) := by
  refine ⟨fun v r p=>qBFparam_slice_jet ((C v r p).differentiableAt (by norm_num)),
    fun v r p=>(qBFpartial_r_of_s_jet (C v r p)).differentiableAt,?_,?_⟩
  · intro v r p
    rw [(qBFpartial_r_of_s_jet (C v r p)).deriv]
    exact (qBFpartial_s_of_r_jet (C v r p)).congr_of_eventuallyEq
      (Eventually.of_forall (fun t=>(qBFrad_slice_jet ((C t r p).differentiableAt (by norm_num))).deriv))
  · intro v r p
    have e:=(qChar_static_operator_jet N C P Z p (v-τ r)).unique (Q _ r p)
    unfold qCharOperatorJet qCharLift at e
    rw [sub_add_cancel] at e
    have j:deriv (qBFParamPartial h v) r=qBFRadPartial (qAdvVelocity h) v r:=(qBFrad_slice_jet (qAdvVelocity_diff (C v r p))).deriv
    apply (qChar_slice_momentum_jet C P p v).congr_deriv
    dsimp only [qBFFamilySlice,qAdvVelocity] at e ⊢
    rw [j]; linarith only [e]

theorem qChar_history_supplies_static {γ : ℝ} {φ v1 v2 : ℝ→ℝ} {m z vel acc : ℝ→ℝ→ℝ}
    (A : QBFJacobiBackground R γ D F φ v1) (C : ∀ v r,R<r → ContDiffAt ℝ 2 h (v,r))
    (Y : QLorentzHistory R γ D F φ v1 v2 m z (qCharLift τ h) vel acc)
    {t0 r0 : ℝ} (p0 : R<r0) (B : qLorentzCharge γ D F φ m (qCharLift τ h) t0 r0=0) :
    QCharStaticEquation R D F (qBFJacobiPotential γ D F φ v2) τ h := by
  intro t r p
  have V:∀ a,vel a r=qCharLift τ (qAdvVelocity h) a r:=fun a=>
    (Y.scalarTime a r p).unique ((qChar_time_acceleration (τ:=τ) (t:=a) (r:=r) (C _ r p)).1)
  have curv:acc t r=qCharLift τ (qAdvVelocity (qAdvVelocity h)) t r:=
    (Y.acceleration t r p).unique ((qChar_time_acceleration (τ:=τ) (t:=t) (r:=r) (C _ r p)).2.congr_of_eventuallyEq (Eventually.of_forall V))
  have j:=((Y.neutral_at_one_event A p0 B t).equation r p)
  simpa only [qLorentzMasterLoad,curv] using j

theorem qChar_coupled_to_wave {γ : ℝ} {φ v1 v2 : ℝ→ℝ} {m z vel acc : ℝ→ℝ→ℝ}
    (A : QBFJacobiBackground R γ D F φ v1) (N : QArealOpticalEnd R D F)
    (C : ∀ v r,R<r → ContDiffAt ℝ 2 h (v,r)) (P : ∀ r,R<r → DifferentiableAt ℝ (qBFJacobiPrincipal D F) r)
    (Y : QLorentzHistory R γ D F φ v1 v2 m z (qCharLift (qArealTortoise R D F) h) vel acc)
    {t0 r0 : ℝ} (p0 : R<r0) (B : qLorentzCharge γ D F φ m (qCharLift (qArealTortoise R D F) h) t0 r0=0) :
    QCharacteristicWave R D F (qBFJacobiPotential γ D F φ v2) (qBFFamilySlice h) (qBFParamPartial h) :=
  qChar_wave_of_static_equation N C P (fun _ p=>qArealTortoise_jet N p) (qChar_history_supplies_static A C Y p0 B)

#print axioms qChar_wave_of_static_equation
#print axioms qChar_coupled_to_wave
end
end AdS4CFT3.Scalar.Thermal
