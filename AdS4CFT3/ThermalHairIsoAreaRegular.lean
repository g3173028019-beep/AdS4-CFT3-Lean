import AdS4CFT3.ThermalHairIsoAreaMaster
import AdS4CFT3.ThermalHairRobinQuadratic

/-!
# Regularity of the finite-hair fluctuation operator

The areal equations give continuity of the Jacobi potential (including
its differentiated gravitational weight). The only division is by the
strictly positive *interior* F. At the horizon the argument instead
uses the compact reconstruction and one-sided limits. In particular it
does not extend second derivatives artificially through a horizon.
-/
namespace AdS4CFT3.Scalar.Thermal
open Real Set Filter
open scoped Topology
noncomputable section

def qArealScalarAccel (g γ : ℝ) (M φ : ℝ → ℝ) (r : ℝ) :=
  (qPotentialD g (φ r)-(qAFP g γ M φ r+2*qAF M r/r-qChiPrime γ φ r*qAF M r)*deriv φ r)/qAF M r

lemma qAreal_accel_eq {g γ R : ℝ} {M χ φ : ℝ → ℝ} (A : QArealExterior g γ R M χ φ)
    {r : ℝ} (p : R<r) : deriv (deriv φ) r=qArealScalarAccel g γ M φ r := by
  have K := A.kg r p
  unfold qArealScalarAccel
  apply (eq_div_iff (A.black r p).ne').mpr
  unfold qArealKGValue at K
  unfold qAF qAFP; linear_combination K

lemma qAreal_scalar₂_cont {g γ R : ℝ} {M χ φ : ℝ → ℝ} (A : QArealExterior g γ R M χ φ) :
    ContinuousOn (deriv (deriv φ)) (Ioi R) := by
  have X : ContinuousOn (qAF M) (Ioi R) := fun _ p => (qMetricF_jet A p).continuousAt.continuousWithinAt
  have Y : ContinuousOn (qAFP g γ M φ) (Ioi R) := fun _ p => (qMetricF_second A p).continuousAt.continuousWithinAt
  have V : ContinuousOn (fun r => qPotentialD g (φ r)) (Ioi R) :=
    fun r p => ((qBFForce_to_curvature g (φ r)).comp r (A.scalar r p).hasDerivAt).continuousAt.continuousWithinAt
  have C : ContinuousOn (qChiPrime γ φ) (Ioi R) := fun _ p => (qMetricC_second A p).continuousAt.continuousWithinAt
  have S : ContinuousOn (deriv φ) (Ioi R) := fun r p => (A.scalar₂ r p).continuousAt.continuousWithinAt
  have E : ContinuousOn (qArealScalarAccel g γ M φ) (Ioi R) :=
    (V.sub (((Y.add ((continuousOn_const.mul X).div continuousOn_id
      (fun _ p => (A.radius.trans p).ne'))).sub (C.mul X)).mul S)).div X (fun _ p => (A.black _ p).ne')
  exact E.congr (fun _ p => qAreal_accel_eq A p)

/-- Product-rule evaluation of the differentiated backreaction weight
in terms of the undifferentiated momentum and on-shell scalar force. -/
lemma qAreal_weight_derivative {g γ R r : ℝ} {M χ φ : ℝ → ℝ} (A : QArealExterior g γ R M χ φ) (p : R<r) :
    let D := fun x => Real.exp (-(χ x))
    let P := qBFRadialMomentum D (qAF M) φ
    deriv (qBFBackreactionWeight γ D (qAF M) φ) r =
      (2*γ*P r+2*γ*r*(D r*r^2*qPotentialD g (φ r)))*deriv φ r+
      2*γ*r*P r*deriv (deriv φ) r := by
  have J := (((hasDerivAt_id' r).const_mul (2*γ)).fun_mul ((qAreal_jacobi_background A).kg r p)).fun_mul
    (A.scalar₂ r p).hasDerivAt
  exact J.deriv.trans (by dsimp; ring)

/-- Full potential continuity is proved from the actual ODE. Knowing
only that the background has second derivatives would not suffice. -/
theorem qAreal_jacobi_cont {g γ R : ℝ} {M χ φ : ℝ → ℝ} (A : QArealExterior g γ R M χ φ) :
    let D := fun x => Real.exp (-(χ x))
    ContinuousOn (qBFJacobiPotential γ D (qAF M) φ (fun x => qBFQuarticCurvature g (φ x))) (Ioi R) := by
  let D := fun x => Real.exp (-(χ x))
  let P := qBFRadialMomentum D (qAF M) φ
  have d : ContinuousOn D (Ioi R) := fun _ p => ((qAreal_jacobi_background A).lapse _ p).continuousAt.continuousWithinAt
  have m : ContinuousOn P (Ioi R) := fun _ p => ((qAreal_jacobi_background A).kg _ p).continuousAt.continuousWithinAt
  have v : ContinuousOn φ (Ioi R) := fun r p => (A.scalar r p).continuousAt.continuousWithinAt
  have s : ContinuousOn (deriv φ) (Ioi R) := fun r p => (A.scalar₂ r p).continuousAt.continuousWithinAt
  have V : ContinuousOn (fun r => qPotentialD g (φ r)) (Ioi R) :=
    fun r p => ((qBFForce_to_curvature g (φ r)).comp r (A.scalar r p).hasDerivAt).continuousAt.continuousWithinAt
  have B : ContinuousOn (fun r => qBFQuarticCurvature g (φ r)) (Ioi R) :=
    continuousOn_const.add (continuousOn_const.mul (v.pow 2))
  have X : ContinuousOn (fun r => 2*γ*r) (Ioi R) := continuousOn_const.mul continuousOn_id
  have I : ContinuousOn (fun r : ℝ => r^2) (Ioi R) := continuousOn_id.pow 2
  have H : ContinuousOn (fun r => (2*γ*P r+2*γ*r*(D r*r^2*qPotentialD g (φ r)))*deriv φ r+
      2*γ*r*P r*deriv (deriv φ) r) (Ioi R) :=
    (((continuousOn_const.mul m).add (X.mul ((d.mul I).mul V))).mul s).add
      ((X.mul m).mul (qAreal_scalar₂_cont A))
  exact (((d.mul I).mul B).add H).congr (fun r p => by unfold qBFJacobiPotential; rw [qAreal_weight_derivative A p]; rfl)

lemma qAreal_principal_regular {g γ R : ℝ} {M χ φ : ℝ → ℝ} (A : QArealExterior g γ R M χ φ) :
    let D := fun r => Real.exp (-(χ r))
    (∀ r, R<r → 0<qBFJacobiPrincipal D (qAF M) r) ∧ ContinuousOn (qBFJacobiPrincipal D (qAF M)) (Ioi R) := by
  refine ⟨fun r p => mul_pos (mul_pos (Real.exp_pos _) (sq_pos_of_pos (A.radius.trans p))) (A.black r p),?_⟩
  have d : ContinuousOn (fun r => Real.exp (-(χ r))) (Ioi R) :=
    fun _ p => ((qAreal_jacobi_background A).lapse _ p).continuousAt.continuousWithinAt
  exact (d.mul (continuousOn_id.pow 2)).mul (fun _ p => (qMetricF_jet A p).continuousAt.continuousWithinAt)

lemma qIsoAreaTangent_local_eq {g γ a r : ℝ} (D : DifferentiableAt ℝ (qIsoAreaSourceZ g γ) a) (p : 1<r) :
    qIsoAreaTangentField g γ a =ᶠ[𝓝 r] qPull 1 (qHairField 1 (deriv (qIsoAreaSourceZ g γ) a)) := by
  filter_upwards [Ioi_mem_nhds p] with x h using qIsoAreaTangent_equals_reconstruction h.le D

lemma qIsoAreaTangent_deriv_cont {g γ a : ℝ} (D : DifferentiableAt ℝ (qIsoAreaSourceZ g γ) a) :
    ContinuousOn (deriv (qIsoAreaTangentField g γ a)) (Ioi 1) := by
  let z := deriv (qIsoAreaSourceZ g γ) a
  have C : ContinuousOn (deriv (qPull 1 (qHairField 1 z))) (Ioi 1) := by
    intro r p
    refine (qPull_diff2 zero_lt_one p ?_ ?_).continuousAt.continuousWithinAt
    · exact fun u h => (qFromRatio_jet (qHairH_reg 1 z) ⟨h.1,h.2.le⟩).differentiableAt
    · exact qHairField_diff2 1 z (qUAR_mem zero_lt_one p)
  exact C.congr (fun _ h => (qIsoAreaTangent_local_eq D h).deriv_eq)

/-- The same reconstruction supplies both one-sided horizon limits
of the true tangent. The field limit is its nonzero horizon value;
the derivative is taken only at interior exterior points. -/
theorem qIsoAreaTangent_horizon {g γ a : ℝ} (D : DifferentiableAt ℝ (qIsoAreaSourceZ g γ) a) :
    ∃ d : ℝ, Tendsto (qIsoAreaTangentField g γ a) (𝓝[>](1:ℝ)) (𝓝 (qIsoAreaTangentField g γ a 1)) ∧
      Tendsto (deriv (qIsoAreaTangentField g γ a)) (𝓝[>](1:ℝ)) (𝓝 d) := by
  let z := deriv (qIsoAreaSourceZ g γ) a
  have U : Tendsto (qUAR 1) (𝓝[>](1:ℝ)) (𝓝[Icc 0 1]1) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨(qUAR_to_horizon zero_lt_one).mono_right nhdsWithin_le_nhds,?_⟩
    filter_upwards [self_mem_nhdsWithin] with r p using Ioo_subset_Icc_self (qUAR_mem zero_lt_one p)
  have H := ((qFromRatio_seed (qHairH_reg 1 z)).trace 1 (right_mem_Icc.mpr zero_le_one)).tendsto.comp U
  have T := qWPV_deriv_limitH (b:=a) (R:=fun _ => 1) (a:=fun _ => 1) (fun _ => (z,0)) zero_lt_one
  refine ⟨qVUC (fun _ => 1) (fun _ => (z,0)) a 1*(-2/(1:ℝ)),?_,?_⟩
  · rw [qIsoAreaTangent_equals_reconstruction le_rfl D]
    change Tendsto _ _ (𝓝 (qHairField 1 z (qUAR 1 1)))
    rw [show qUAR 1 1=1 by norm_num [qUAR]]
    apply H.congr'
    filter_upwards [self_mem_nhdsWithin] with r p
    exact (qIsoAreaTangent_equals_reconstruction (show 1<r from p).le D).symm
  · apply T.congr'
    filter_upwards [self_mem_nhdsWithin] with r p
    exact (qIsoAreaTangent_local_eq D p).deriv_eq.symm

#print axioms qAreal_jacobi_cont
#print axioms qIsoAreaTangent_horizon
end
end AdS4CFT3.Scalar.Thermal
