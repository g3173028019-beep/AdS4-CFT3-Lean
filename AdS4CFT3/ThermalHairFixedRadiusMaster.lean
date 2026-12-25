import AdS4CFT3.ThermalHairFixedRadiusChart
import AdS4CFT3.ThermalHairIsoAreaMaster

/-!
# The true static neutral mode at a general fixed horizon

A constant-area path in the archive's two-control solution space may
have a varying shape parameter c(t), and its constant radius R need not
equal one. The areal linearized mass is eliminated by a zero first-law
charge at the physical horizon. This theorem can therefore be applied
*transverse* to a varying-radius thermal curve, with no incorrect
identification of its thermal tangent with the neutral perturbation.
-/
namespace AdS4CFT3.Scalar.Thermal
open Real Set Filter
open scoped Topology
noncomputable section

def qStationM (g γ R : ℝ) (c : ℝ→ℝ) (y : ℝ→QSY) := qWPM g γ (fun _ => R) id c y

def qStationV (R : ℝ) (y : ℝ→QSY) := qWPV (fun _ => R) id y

def qStationP (g γ R : ℝ) (c : ℝ→ℝ) (y : ℝ→QSY) (s : ℝ) :=
  qUndressedP (qAF (qStationM g γ R c y s)) (qStationV R y s)

def qStationLoad (g γ R : ℝ) (c : ℝ→ℝ) (y : ℝ→QSY) (s : ℝ) :=
  qUndressedLoad g γ (qStationM g γ R c y s) (qStationV R y s)

def qStationRedshift (γ R : ℝ) (y : ℝ→QSY) (s r : ℝ) := Real.exp (-(qWPL γ (fun _ => R) id y s r))

def qStationBlack (g γ R : ℝ) (c : ℝ→ℝ) (y : ℝ→QSY) (s : ℝ) := qAF (qStationM g γ R c y s)

def qStationU (g γ R : ℝ) (c : ℝ→ℝ) (y : ℝ→QSY) (s : ℝ) :=
  qBFJacobiPotential γ (qStationRedshift γ R y s) (qStationBlack g γ R c y s) (qStationV R y s)
    (fun r => qBFQuarticCurvature g (qStationV R y s r))

lemma qStation_slope {R : ℝ} (R0 : 0<R) (y : ℝ→QSY) (s : ℝ) {r : ℝ} (p : R<r) :
    DifferentiableAt ℝ (qStationV R y s) r :=
  (qPull_jet (R0.trans p).ne' (qPVC_jet id y s ⟨(qUAR_mem R0 p).1,(qUAR_mem R0 p).2.le⟩)).differentiableAt

lemma qStation_slope_swap {g γ R b r : ℝ} {c : ℝ→ℝ} {y : ℝ→QSY}
    (P : QHairPath g γ (fun _ => R) id c y b) (p : R<r) :
    DifferentiableAt ℝ (fun s => deriv (qStationV R y s) r) b ∧ HasDerivAt (qPDot (qStationV R y) b)
      (deriv (fun s => deriv (qStationV R y s) r) b) r := by
  have U := qUAR_mem P.radius p
  have X := qRep_diff (qLevel_basic_reps P (qWindowAt U)).2.1 (qWindowAt_center U)
  rw [qLevelRadius_right P.radius p] at X
  exact ⟨X,qLevel_radius_swap P.radius p (fun W => ⟨(qLevel_basic_reps P W).1,(qLevel_basic_reps P W).2.1⟩)
    (Eventually.of_forall fun s => fun r h => (qStation_slope P.radius y s h).hasDerivAt)⟩

lemma qStation_undressed_reps {g γ R b : ℝ} {c : ℝ→ℝ} {y : ℝ→QSY}
    (P : QHairPath g γ (fun _ => R) id c y b) (W : QWindow) :
    QParamRep W b (fun s u => qStationP g γ R c y s (qLevelRadius R u)) ∧
    QParamRep W b (fun s u => qStationLoad g γ R c y s (qLevelRadius R u)) := by
  obtain ⟨V,Z,M⟩ := qLevel_basic_reps P W
  have I := qLevelRadius_rep W b R
  have F : QParamRep W b (fun s u => qStationBlack g γ R c y s (qLevelRadius R u)) := by
    apply (((I.pow 2).sub (QParamRep.const 1)).sub (((QParamRep.const 2).mul M).mul (qLevelRadiusRecip_rep W b P.radius))).congr
    apply Eventually.of_forall; intro s u _
    unfold qStationBlack qStationM qAF qBlack; ring
  have H : QParamRep W b (fun s u => qStationP g γ R c y s (qLevelRadius R u)) := ((I.pow 2).mul F).mul Z
  have G : QParamRep W b (fun s u => qPotentialD g (qStationV R y s (qLevelRadius R u))) :=
    ((QParamRep.const (-(9/4:ℝ))).mul V).add ((QParamRep.const g).mul (V.pow 3))
  exact ⟨H,((I.pow 2).mul G).sub ((((QParamRep.const γ).mul I).mul (Z.pow 2)).mul H)⟩

/-- Physical source and momentum variations on any constant-radius
path, including when the shape dependence of the mass is nontrivial. -/
lemma qStation_response {g γ R b r : ℝ} {c : ℝ→ℝ} {y : ℝ→QSY}
    (P : QHairPath g γ (fun _ => R) id c y b) (p : R<r) :
    let F := qStationBlack g γ R c y b
    let v := qStationV R y b
    let m := qPDot (qStationM g γ R c y) b
    let w := qPDot (qStationV R y) b
    qPDot (qStationP g γ R c y) b r=qUndressedDelta F v m w r ∧
    qPDot (qStationLoad g γ R c y) b r=qUndressedResponse g γ F v m w r := by
  obtain ⟨M,V⟩ := qHairPath_fixedJet P p
  obtain ⟨Z,K⟩ := qStation_slope_swap P p
  have S : HasDerivAt (fun s => deriv (qStationV R y s) r) (deriv (qPDot (qStationV R y) b) r) b := by
    rw [K.deriv]; exact Z.hasDerivAt
  have H : HasDerivAt (fun s => qStationP g γ R c y s r)
      (qUndressedDelta (qStationBlack g γ R c y b) (qStationV R y b)
        (qPDot (qStationM g γ R c y) b) (qPDot (qStationV R y) b) r) b :=
    qIsoRaw_parameter_jet (P.radius.trans p).ne' M.hasDerivAt S
  exact ⟨H.deriv,(qIsoLoad_parameter_jet (g:=g) (γ:=γ) (r:=r) V.hasDerivAt S H).deriv⟩

/-- The mass tangent is exactly slaved to the scalar, at fixed area.
This holds in the interior down to arbitrarily near the actual horizon. -/
theorem qStation_mass_neutral {g γ R b : ℝ} {c : ℝ→ℝ} {y : ℝ→QSY}
    (Y : γ≠0) (P : QHairPath g γ (fun _ => R) id c y b)
    (ON : ∀ᶠ s : ℝ in 𝓝 b, QOnPath g γ (fun _ => R) id c y s) :
    ∀ r, R<r → qPDot (qStationM g γ R c y) b r=
      γ*qUndressedP (qStationBlack g γ R c y b) (qStationV R y b) r*qPDot (qStationV R y) b r := by
  obtain ⟨J,H⟩ := actual_first_current P ON
  have L := actual_horizon_first_law P Y H
  have J0 : J=0 := (div_eq_zero_iff.mp (show J/γ=0 by simpa using L)).resolve_right Y
  intro r p
  have V := H r p
  rw [J0] at V; unfold qFirstFlux qKGSurface at V
  apply mul_left_cancel₀ (Real.exp_ne_zero (-(qWPL γ (fun _ => R) id y b r)))
  unfold qStationM qUndressedP qStationV qStationBlack qStationM; linear_combination V

/-- The homogeneous backreacting Jacobi master equation for *any*
actual fixed-physical-area family, in physical areal coordinates R<r.
All derivatives in the conclusion are derivatives of reconstructed
fields, with no C²-in-parameters or zero-mode assumption. -/
theorem actual_fixed_radius_master {g γ R b : ℝ} {c : ℝ→ℝ} {y : ℝ→QSY}
    (Y : γ≠0) (P : QHairPath g γ (fun _ => R) id c y b)
    (ON : ∀ᶠ s : ℝ in 𝓝 b, QOnPath g γ (fun _ => R) id c y s) :
    QBFLoadedMode R (qStationRedshift γ R y b) (qStationBlack g γ R c y b)
      (fun r => qStationU g γ R c y b r*qPDot (qStationV R y) b r) (qPDot (qStationV R y) b) := by
  apply neutral_undressed_to_jacobi (qAreal_jacobi_background ON.self_of_nhds) (qStation_mass_neutral Y P ON)
    (fun r p => (qStation_slope_swap P p).2.differentiableAt)
  intro r p
  have J := qLevel_radius_swap P.radius p (qStation_undressed_reps P) (H:=ON.mono
      (fun s A => fun r h => qAreal_undressed_jet A h))
  apply (J.congr_deriv (qStation_response P p).2).congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds p] with x h using (qStation_response P h).1.symm

#print axioms qStation_mass_neutral
#print axioms actual_fixed_radius_master
end
end AdS4CFT3.Scalar.Thermal
