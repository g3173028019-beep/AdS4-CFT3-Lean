import AdS4CFT3.ThermalHairSusceptibilityRatio

/-!
# On the bald solution fixed area and fixed temperature agree to first order

The static scalar carries no linear stress about φ=0. The exact
normalized lapse read from the constraint is quadratic in a scalar
variation, and the local scalar potential also has no linear term.
Allowing the Schwarzschild radius itself to vary changes the conical
temperature by (3+1/R²) δR. Isothermal therefore forces δR=0 here;
this argument must not be applied unchanged on the ordered branch.
-/
namespace AdS4CFT3.Scalar.Thermal
open Real Set Filter MeasureTheory
open scoped Topology Interval
noncomputable section

lemma qLapse_scale_exact (γ t u : ℝ) (f : ℝ→ℝ) :
    qSolvedLapse γ (fun r => t*f r) u=t^2*qSolvedLapse γ f u := by
  have J : (fun x => qSeedNorm (fun r=>t*f r) x)=(fun x=>t^2*qSeedNorm f x) := by
    funext x; unfold qSeedNorm; rw [deriv_const_mul_field]; ring
  unfold qSolvedLapse; rw [J,intervalIntegral.integral_const_mul]; ring

lemma qBald_lapse_no_linear_term (γ u : ℝ) (v : ℝ→ℝ) :
    HasDerivAt (fun t=>qSolvedLapse γ (fun r=>t*v r) u) 0 0 := by
  simp only [qLapse_scale_exact]
  exact (((hasDerivAt_id' (0:ℝ)).fun_pow 2).mul_const (qSolvedLapse γ v u)).congr_deriv (by norm_num)

lemma qBald_lapse_zero (γ u : ℝ) (v : ℝ→ℝ) :
    qSolvedLapse γ (fun r=>(0:ℝ)*v r) u=0 := by rw [qLapse_scale_exact]; ring

/-- Derivative of the actual, normalized conical temperature for a
general scalar tangent and an independent horizon displacement. -/
theorem bald_geometric_temperature_jacobian {R : ℝ} (A : 0<R) (g γ h : ℝ) (v : ℝ→ℝ) :
    HasDerivAt (fun t=>qAreaTemperature g γ (R+t*h) (fun r=>t*v r)) ((3+1/R^2)*h) 0 := by
  have P:=qBald_lapse_no_linear_term γ 1 v
  have F:=(P.neg.exp)
  have Rj:=((hasDerivAt_id' (0:ℝ)).mul_const h).const_add R
  have I:=(hasDerivAt_const (0:ℝ) (1:ℝ)).fun_div Rj (by simpa using A.ne')
  have G:=(qPotential_jet g ((0:ℝ)*v 1)).comp 0 ((hasDerivAt_id' (0:ℝ)).mul_const (v 1))
  have H:=(hasDerivAt_const (0:ℝ) (3:ℝ)).fun_sub (G.const_mul (2*γ))
  apply (F.fun_mul ((H.fun_mul Rj).fun_sub I)).congr_deriv
  have Z : qSolvedLapse γ (fun _ : ℝ => 0) 1=0 := by simpa only [zero_mul] using qBald_lapse_zero γ 1 v
  simp [Z,qPotentialD,qPotential,Function.comp_apply]
  ring

/-- The metric-sector constraint implied by an isothermal bald tangent;
the converse is exact at first order for *any* scalar direction. -/
theorem bald_temperature_fixed_iff_area_fixed {R : ℝ} (A : 0<R) (g γ h : ℝ) (v : ℝ→ℝ) :
    deriv (fun t=>qAreaTemperature g γ (R+t*h) (fun r=>t*v r)) 0=0 ↔ h=0 := by
  rw [(bald_geometric_temperature_jacobian A g γ h v).deriv,mul_eq_zero]
  exact or_iff_right (show 3+1/R^2≠0 by positivity)

/-- At the true vacuum radius the sourced, horizon-regular scalar
solution can be taken at fixed temperature to first order. Its BF
response is unique among the regular linear scalar solutions. -/
theorem actual_hot_isothermal_linear_response {μ : ℝ} (M : 0<μ) (g γ : ℝ) :
    ∀ᶠ d : ℝ in 𝓝[>]0, ∀ j : ℝ, let R:=qVacR (2+d)
      ∃ (u : ℝ→ℝ) (z : QBFTrace), QBFRegularStatic R μ (fun _=>1) (qSchwF R) qSchwPotential u z ∧
        qBFRobinDrive (qCritical μ) z=j ∧ z.source=j*qBaldSusceptibility μ d ∧
        (∀ h : ℝ, deriv (fun t=>qAreaTemperature g γ (R+t*h) (fun y=>t*u (R/sqrt y))) 0=0 ↔ h=0) ∧
        (∀ (w : ℝ→ℝ) (k : QBFTrace), QBFRegularStatic R μ (fun _=>1) (qSchwF R) qSchwPotential w k →
          qBFRobinDrive (qCritical μ) k=j → (∀ r, R<r → w r=u r) ∧ k=z) := by
  filter_upwards [actual_hot_bald_drive M] with d S
  intro j
  obtain ⟨u,z,B,J,D,U⟩:=S j
  exact ⟨u,z,B,J,D,fun h=>bald_temperature_fixed_iff_area_fixed (qVacR_positive _) g γ h _,U⟩

#print axioms bald_geometric_temperature_jacobian
#print axioms actual_hot_isothermal_linear_response
end
end AdS4CFT3.Scalar.Thermal
