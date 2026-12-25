import AdS4CFT3.AnnularRTExactRoundFit
import AdS4CFT3.AnnularRTUniformStretch
import AdS4CFT3.AnnularRTCountableAtlas

/-!
# Sharpness with literal fixed-radius rims at common physical height

A lower bound for exactly fixed cutoff circles need not be sharp if the
usual ideal-boundary catenoid hits slightly different circles. Here the
physical induced area of the fitted embedded meridian is computed using
its true coordinate derivatives. A uniform cancellation estimate shows
its common-perimeter finite part equals the unmodified saddle value.
The other topology is supplied by two genuine radius-adjusted caps.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.AnnularRT

def fittedPhysical (a r R δ s : ℝ) := physicalArea (fittedRZ a r R δ s).1 (fittedRZ a r R δ s).2
  (deriv (fun x=>(fittedRZ a r R δ x).1) s) (deriv (fun x=>(fittedRZ a r R δ x).2) s)
def fixedConnected (a r R δ : ℝ) := ∫s in exactAngle a r δ..π-exactAngle a R δ,fittedPhysical a r R δ s
def fixedDisconnected (r R δ : ℝ) := disconnectedPhysical (sphereRadius r δ) (sphereRadius R δ) δ

theorem fitted_physical_density {a s : ℝ} (A : a∈Ioo (0:ℝ) 1) (S : s∈Ioo (0:ℝ) π) (r R δ : ℝ) :
    fittedPhysical a r R δ s=trialDensity a (fitSlope a r R δ) s := by
  have T := zeta_interior A S
  have V := tVelocity_is_derivative a s
  have W := fitted_log_d A r R δ s
  have D := (param_rho_d T V W).deriv
  have H := (param_depth_d V W).deriv
  unfold fittedPhysical fittedRZ; dsimp only; rw [D,H,param_area T]; rfl

theorem fixed_family_area_eq {a r R : ℝ} (A : a∈Ioo (0:ℝ) 1) (rp : 0<r) (Rp : 0<R) :
    ∀ᶠ δ in 𝓝[>] (0:ℝ),fixedConnected a r R δ=
      trialCutArea a (fitSlope a r R δ) (exactAngle a r δ) (exactAngle a R δ) := by
  filter_upwards [exact_angle_spec rp A.1,exact_angle_spec Rp A.1] with δ L H
  apply intervalIntegral.integral_congr; intro s S
  rw [uIcc_of_le (by linarith only [L.1.2,H.1.2] : exactAngle a r δ≤π-exactAngle a R δ)] at S
  exact fitted_physical_density A ⟨L.1.1.trans_le S.1,by linarith only [S.2,H.1.1]⟩ r R δ

theorem exact_round_branch_limit {a r : ℝ} (A : a∈Ioo (0:ℝ) 1) (rp : 0<r) :
    Tendsto (fun δ=>branchIntegral a (exactAngle a r δ)-r/δ) (𝓝[>] (0:ℝ)) (𝓝 (finiteHalfArea a)) := by
  have B := (physical_half_limit A 0).comp (exact_angle_tends rp A.1)
  have C := B.add (counter_excess_tends rp)
  rw [add_zero] at C
  apply C.congr'; filter_upwards [exact_angle_spec rp A.1] with δ H
  change branchIntegral a (exactAngle a r δ)-physicalCounter a 0 (exactAngle a r δ)+(1/(circularRim r δ).height-r/δ)=_
  have Z : a*sin (exactAngle a r δ)=(circularRim r δ).height := H.2
  simp only [physicalCounter,neg_zero,zero_mul,exp_zero,Z]; ring

theorem fixed_unstretched_limit {a r R : ℝ} (A : a∈Ioo (0:ℝ) 1) (rp : 0<r) (Rp : 0<R) :
    Tendsto (fun δ=>trialCutArea a 1 (exactAngle a r δ) (exactAngle a R δ)-(r+R)/δ)
      (𝓝[>] (0:ℝ)) (𝓝 (connectedArea a)) := by
  have H := (exact_round_branch_limit A rp).add (exact_round_branch_limit A Rp)
  rw [←two_mul,←connectedArea] at H
  apply H.congr'; filter_upwards [exact_angle_spec rp A.1,exact_angle_spec Rp A.1] with δ L H
  rw [reference_trial_halves A (Ioo_subset_Ioc_self L.1) (Ioo_subset_Ioc_self H.1)]
  ring

theorem fitted_area_change_tends_zero {a r R : ℝ} (A : a∈Ioo (0:ℝ) 1) (rp : 0<r) (sep : r<R) (fit : halfWidth a=boundaryWidth r R) :
    Tendsto (fun δ=>fixedConnected a r R δ-trialCutArea a 1 (exactAngle a r δ) (exactAngle a R δ)) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  have K := (((fit_slope_tends A rp sep fit).sub_const 1).abs.div_const a).mul_const π
  simp only [sub_self,abs_zero,zero_div,zero_mul] at K
  rw [tendsto_zero_iff_norm_tendsto_zero]; simp only [Real.norm_eq_abs]
  apply squeeze_zero' (Eventually.of_forall (fun _=>abs_nonneg _)) _ K
  filter_upwards [fixed_family_area_eq A rp (rp.trans sep),exact_angle_spec rp A.1,exact_angle_spec (rp.trans sep) A.1]
    with δ E L H
  rw [E]; exact trial_cut_error A (Ioo_subset_Ioc_self L.1) (Ioo_subset_Ioc_self H.1) _

theorem connected_fixed_round_limit {a r R : ℝ} (A : a∈Ioo (0:ℝ) 1) (rp : 0<r) (sep : r<R) (fit : halfWidth a=boundaryWidth r R) :
    Tendsto (fun δ=>fixedConnected a r R δ-(r+R)/δ) (𝓝[>] (0:ℝ)) (𝓝 (connectedArea a)) := by
  have H := (fitted_area_change_tends_zero A rp sep fit).add (fixed_unstretched_limit A rp (rp.trans sep))
  rw [zero_add] at H; exact H.congr (fun _=>by ring)

theorem two_cap_fixed_round_limit {r R : ℝ} (rp : 0<r) (Rp : 0<R) :
    Tendsto (fun δ=>fixedDisconnected r R δ-(r+R)/δ) (𝓝[>] (0:ℝ)) (𝓝 (-2)) := by
  have H := ((counter_excess_tends rp).add (counter_excess_tends Rp)).sub_const 2
  simp only [add_zero,zero_sub] at H
  apply H.congr'; filter_upwards [self_mem_nhdsWithin (s:=Ioi (0:ℝ))] with δ D
  have hi (x : ℝ) (p : 0<x) : δ≤sphereRadius x δ :=
    ((lt_sqrt (show 0≤δ from (show 0<δ from D).le)).mpr (by linarith only [sq_pos_of_pos p])).le
  have F := disconnected_finite_exact D (hi r rp) (hi R Rp)
  change 1/(δ/sphereRadius r δ)-r/δ+(1/(δ/sphereRadius R δ)-R/δ)-2=fixedDisconnected r R δ-(r+R)/δ
  unfold fixedDisconnected
  simp only [one_div_div,add_div] at F ⊢
  linarith only [F]

theorem exact_fixed_trial_bound {r R : ℝ} (rp : 0<r) (sep : r<R) :
    ∃raw:ℝ→ℝ,(raw=fixedDisconnected r R ∨ ∃a∈Ioo (0:ℝ) 1,halfWidth a=boundaryWidth r R ∧ raw=fixedConnected a r R) ∧
      Tendsto (fun δ=>raw δ-(r+R)/δ) (𝓝[>] (0:ℝ)) (𝓝 (2*optimizedHalf (boundaryWidth r R))) := by
  let w := boundaryWidth r R
  have wp : 0<w := boundary_modulus_positive rp sep
  by_cases H : w<criticalModulus
  · have M := (select_spec ⟨wp,H⟩).1
    let a := selectedWaist w ⟨wp,H⟩
    refine ⟨fixedConnected a r R,Or.inr ⟨a,M.1,M.2.1,rfl⟩,?_⟩
    change Tendsto _ _ (𝓝 (2*optimizedHalf w)); rw [optimized_below ⟨wp,H⟩]
    exact connected_fixed_round_limit M.1 rp sep M.2.1
  · refine ⟨fixedDisconnected r R,Or.inl rfl,?_⟩
    change Tendsto _ _ (𝓝 (2*optimizedHalf w)); rw [optimized_above (le_of_not_gt H)]
    simpa using two_cap_fixed_round_limit rp (rp.trans sep)

#print axioms connected_fixed_round_limit
#print axioms exact_fixed_trial_bound
end AdS4CFT3.AnnularRT
