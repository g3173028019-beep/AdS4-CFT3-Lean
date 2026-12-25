import AdS4CFT3.ThermalHairBaldBFPhysicalRealSpectrum

/-!
# Realization of the static mixed critical mode

The z=0 endpoint of the exact positive-radius series is an actual
nonzero static scalar with finite advanced value and derivative;
it obeys both strong physical BF traces. Its critical Robin parameter
is exactly the upper endpoint of the positive real growth values.
No extrapolation of a singular stationary master at zero is needed.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.BF.ZeroBalanced
open Set Filter Real
open scoped Topology

theorem static_mode_at_actual_threshold {lam μ : ℝ} (lp : 0<lam) (mp : 0<μ):
    Nonempty (RegularPhysicalMode lam 0 μ (couplingRatio lam μ 0)):=by
  have zp:0≤(0:ℝ):=le_rfl
  have H:=actual_regular_tip lp zp
  have a:=α_positive lp zp
  refine ⟨⟨scalarField lam 0,scalarNormal lam 0,regularScalar lam 0,deriv (regularScalar lam 0),
    2^((0:ℝ)),deriv (regularScalar lam 0) 1,α lam 0,β lam 0 μ,
    ⟨fun r h=>physical_scalar_first_row lp zp h,fun r h=>physical_scalar_second_row lp zp h⟩,
    fun r h=>actual_regular_factor h lam 0,fun r h=>actual_advanced_normal lp zp h,
    H.1,H.2,?_,?_,?_⟩⟩
  · refine ⟨?_,?_⟩
    · simpa [canonicalY,mul_comm (α lam 0)] using exact_physical_finite_part lp zp mp
    · exact physical_normal_remainder lp zp mp
  · have b:0<scalarField lam 0 2:=div_pos (actual_branch_positive lp zp 2 (by norm_num)).1
      (mul_pos (by norm_num) (sqrt_pos.mpr (by norm_num)))
    exact ⟨2,by norm_num,Or.inl b.ne'⟩
  · rw [←ratio_matches_physical lp zp μ,div_mul_cancel₀ _ a.ne']

theorem threshold_mode_no_positive_growth {lam μ : ℝ} (lp : 0<lam) (mp : 0<μ):
    Nonempty (RegularPhysicalMode lam 0 μ (couplingRatio lam μ 0)) ∧
      (∀z>0,IsEmpty (RegularPhysicalMode lam z μ (couplingRatio lam μ 0))) :=
  ⟨static_mode_at_actual_threshold lp mp,no_positive_physical_mode lp mp le_rfl⟩

theorem absolute_static_threshold_scheme_shift {lam μ ν : ℝ} (lp : 0<lam) (mp : 0<μ) (np : 0<ν):
    couplingRatio lam ν 0-couplingRatio lam μ 0=log (ν/μ):=by
  unfold couplingRatio
  rw [Real.log_div np.ne' mp.ne']
  ring

#print axioms static_mode_at_actual_threshold
#print axioms threshold_mode_no_positive_growth
#print axioms absolute_static_threshold_scheme_shift
end AdS4CFT3.Scalar.Thermal.BF.ZeroBalanced
