import AdS4CFT3.ThermalHairIsoAreaLocalFlux

/-!
# The homogeneous master equation on actual finite hairy backgrounds

Physical fixed-radius amplitude differentiation of the two observable
left/right sides is identified with their formal Jacobi variations.
The input is the actual compact nonlinear branch, not a hypothesis that
its mixed radial and amplitude derivatives commute. Together with the
fixed-area mass identity this produces a genuine homogeneous Jacobi
field on each sufficiently small finite-amplitude exterior.
-/
namespace AdS4CFT3.Scalar.Thermal
open Real Set Filter
open scoped Topology
noncomputable section

lemma qIsoRaw_parameter_jet {r b dm z : ℝ} {m p : ℝ → ℝ} (R : r≠0)
    (M : HasDerivAt m dm b) (Z : HasDerivAt p z b) :
    HasDerivAt (fun s => r^2*qBlack r (m s)*p s) (r^2*qBlack r (m b)*z-2*r*dm*p b) b := by
  have F := (hasDerivAt_const b (r^2-1)).fun_sub ((M.const_mul 2).div_const r)
  apply ((F.const_mul (r^2)).fun_mul Z).congr_deriv
  unfold qBlack; field_simp [R]; ring

lemma qIsoLoad_parameter_jet {g γ r b w z dH : ℝ} {v p H : ℝ → ℝ}
    (V : HasDerivAt v w b) (Z : HasDerivAt p z b) (J : HasDerivAt H dH b) :
    HasDerivAt (fun s => r^2*qPotentialD g (v s)-γ*r*(p s)^2*H s)
      (r^2*qBFQuarticCurvature g (v b)*w-γ*r*(p b)^2*dH-2*γ*r*p b*z*H b) b := by
  have K := (qBFForce_to_curvature g (v b)).comp b V
  apply ((K.const_mul (r^2)).fun_sub (((Z.fun_pow 2).const_mul (γ*r)).fun_mul J)).congr_deriv
  dsimp; ring

/-- Identify both amplitude derivatives with the physical variations;
the radial slope of the tangent is not a free input. -/
theorem qIsoArea_identify_flux {g γ b r : ℝ}
    (P : QHairPath g γ (fun _ => 1) id (fun _ => 0) (qIsoAreaY g γ) b)
    (p : 1<r) :
    let F := qAF (qIsoAreaMass g γ b)
    let v := qIsoAreaField g γ b
    let m := qPDot (qIsoAreaMass g γ) b
    let w := qIsoAreaTangentField g γ b
    qPDot (qIsoAreaP g γ) b r=qUndressedDelta F v m w r ∧
    qPDot (qIsoAreaLoad g γ) b r=qUndressedResponse g γ F v m w r := by
  obtain ⟨M,V⟩ := qHairPath_fixedJet P p
  obtain ⟨S,K⟩ := qIsoArea_slope_swap P p
  have Z : HasDerivAt (fun s => deriv (qIsoAreaField g γ s) r)
      (deriv (qIsoAreaTangentField g γ b) r) b := by
    rw [K.deriv]; exact S.hasDerivAt
  have H : HasDerivAt (fun s => qIsoAreaP g γ s r)
      (qUndressedDelta (qAF (qIsoAreaMass g γ b)) (qIsoAreaField g γ b)
        (qPDot (qIsoAreaMass g γ) b) (qIsoAreaTangentField g γ b) r) b :=
    qIsoRaw_parameter_jet (zero_lt_one.trans p).ne' M.hasDerivAt Z
  exact ⟨H.deriv,(qIsoLoad_parameter_jet (g:=g) (γ:=γ) (r:=r) V.hasDerivAt Z H).deriv⟩

/-- The differential equation for the actual, undressed, physical
momentum perturbation at a finite-amplitude coupled solution. -/
lemma qIsoArea_undressed_variation {g γ b r : ℝ}
    (P : QHairPath g γ (fun _ => 1) id (fun _ => 0) (qIsoAreaY g γ) b)
    (ON : ∀ᶠ s : ℝ in 𝓝 b, QOnPath g γ (fun _ => 1) id (fun _ => 0) (qIsoAreaY g γ) s)
    (p : 1<r) :
    let F := qAF (qIsoAreaMass g γ b)
    let v := qIsoAreaField g γ b
    let m := qPDot (qIsoAreaMass g γ) b
    let w := qIsoAreaTangentField g γ b
    HasDerivAt (qUndressedDelta F v m w) (qUndressedResponse g γ F v m w r) r := by
  dsimp only
  have J := qIsoArea_flux_swap P ON p
  rw [←(qIsoArea_identify_flux P p).2]
  apply J.congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds p] with x h using (qIsoArea_identify_flux P h).1.symm

def qIsoAreaRedshift (g γ a r : ℝ) := Real.exp (-(qIsoAreaLapse g γ a r))

def qIsoAreaBlack (g γ a : ℝ) := qAF (qIsoAreaMass g γ a)

def qIsoAreaJacobiPotential (g γ a : ℝ) :=
  qBFJacobiPotential γ (qIsoAreaRedshift g γ a) (qIsoAreaBlack g γ a) (qIsoAreaField g γ a)
    (fun r => qBFQuarticCurvature g (qIsoAreaField g γ a r))

/-- The physical scalar tangent of the genuine nonlinear regular family
solves the fully coupled homogeneous Jacobi equation including the
derivative of the matter backreaction weight. No regularity premise
on a varying lapse or a commutation of mixed derivatives remains. -/
theorem actual_fixed_area_jacobi {γ : ℝ} (Y : γ≠0) (g : ℝ) :
    ∀ᶠ b : ℝ in 𝓝 0, QBFLoadedMode 1 (qIsoAreaRedshift g γ b) (qIsoAreaBlack g γ b)
      (fun r => qIsoAreaJacobiPotential g γ b r*qIsoAreaTangentField g γ b r)
      (qIsoAreaTangentField g γ b) := by
  filter_upwards [qIsoArea_path g γ,actual_isoareal_mass_from_hair Y g] with b B S
  apply neutral_undressed_to_jacobi (m:=qPDot (qIsoAreaMass g γ) b)
    (qAreal_jacobi_background B.2.self_of_nhds)
  · intro r p
    rw [S r p]; unfold qUndressedP qIsoAreaTangentField qIsoAreaMass qIsoAreaField
    ring
  · exact fun _ p => (qIsoArea_slope_swap B.1 p).2.differentiableAt
  · exact fun _ p => qIsoArea_undressed_variation B.1 B.2 p

#print axioms qIsoArea_undressed_variation
#print axioms actual_fixed_area_jacobi
end
end AdS4CFT3.Scalar.Thermal
