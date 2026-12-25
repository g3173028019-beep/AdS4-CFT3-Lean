import AdS4CFT3.ThermalHairBaldBFZeroAnglePositiveRecurrenceComparison
import AdS4CFT3.ThermalHairBaldBFZeroBalancedFinitePart

/-! # The original exact zero-balanced BF response strictly orders λ≥0

Use the original named weighted/logCoefficient/finiteCoefficient
functions. Their recurrence and sharp UV tail bounds are proved
in the historical two modules, and the new normalized comparison
core needs only their positive coefficients and absolutely
summable finite subtraction. Thus at fixed real z≥0 the exact
unit-radius BF finite/logarithmic coefficient decreases strictly
as the compact harmonic eigenvalue increases, including λ=0
where the original product q is still positive. No continuation
of the earlier λ>0 Wronskian theorem is assumed.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.BF.ZeroBalanced
open Filter Real
open scoped Topology

theorem physical_nonnegative_angular_params {lam z:ℝ} (lp:0≤lam) (zp:0≤z):
    1≤cpar z∧0<productPar lam z:=by
  dsimp [cpar,productPar]
  constructor <;> nlinarith

theorem original_weighted_positive_recurrence_readout (c q:ℝ) (n:ℕ):
    weighted c q (n+1)=weighted c q n*(1+q/positiveBFRecurrenceDenominator c n):=by
  rw [weighted]
  unfold positiveBFRecurrenceDenominator
  push_cast
  rfl

theorem original_normalized_deficit_summable {c q:ℝ} (cp:1≤c) (qp:0<q):
    Summable (fun n:ℕ=>(1-weighted c q n/logCoefficient c q)/((n:ℝ)+1)):=by
  have kn:logCoefficient c q≠0:=(logCoefficient_positive cp qp).ne'
  apply ((remainder_summable cp qp).mul_left (-(logCoefficient c q)⁻¹)).congr
  intro n
  unfold remainderCoeff
  push_cast
  field_simp [kn] <;> ring

theorem original_normalized_finite_part {c q:ℝ} (cp:1≤c) (qp:0<q):
    finiteCoefficient c q/logCoefficient c q= (logCoefficient c q)⁻¹-
      (∑'n:ℕ,(1-weighted c q n/logCoefficient c q)/((n:ℝ)+1)):=by
  have kn:logCoefficient c q≠0:=(logCoefficient_positive cp qp).ne'
  have e:(∑'n:ℕ,(1-weighted c q n/logCoefficient c q)/((n:ℝ)+1))=
      -(logCoefficient c q)⁻¹*(∑'n:ℕ,remainderCoeff c q n):=by
    rw [←tsum_mul_left]
    apply tsum_congr
    intro n
    unfold remainderCoeff
    push_cast
    field_simp [kn] <;> ring
  rw [e]
  unfold finiteCoefficient
  ring

theorem original_zero_balanced_finite_ratio_strict
    {c q₁ q₂:ℝ} (cp:1≤c) (q₁p:0<q₁) (qlt:q₁<q₂):
    finiteCoefficient c q₂/logCoefficient c q₂<finiteCoefficient c q₁/logCoefficient c q₁:=by
  have cp0:0<c:=by linarith
  have q₂p:=q₁p.trans qlt
  exact positive_BF_recurrence_finite_ratio_order cp0 q₁p qlt
    (weighted_positive cp0 q₁p) (weighted_positive cp0 q₂p) rfl rfl
    (original_weighted_positive_recurrence_readout c q₁) (original_weighted_positive_recurrence_readout c q₂)
    (logCoefficient_positive cp q₁p) (logCoefficient_positive cp q₂p)
    (weighted_limit cp q₁p) (weighted_limit cp q₂p)
    (original_normalized_deficit_summable cp q₁p) (original_normalized_deficit_summable cp q₂p)
    (original_normalized_finite_part cp q₁p) (original_normalized_finite_part cp q₂p)

theorem actual_nonnegative_angular_BF_coefficient_order
    {lam k z:ℝ} (lp:0≤lam) (lk:lam<k) (zp:0≤z) (μ:ℝ):
    finiteCoefficient (cpar z) (productPar k z)/(2*logCoefficient (cpar z) (productPar k z))+log μ<
      finiteCoefficient (cpar z) (productPar lam z)/(2*logCoefficient (cpar z) (productPar lam z))+log μ:=by
  have p:=physical_nonnegative_angular_params lp zp
  have order:productPar lam z<productPar k z:=by unfold productPar;linarith
  have h:=original_zero_balanced_finite_ratio_strict p.1 p.2 order
  have e (x:ℝ):finiteCoefficient (cpar z) (productPar x z)/(2*logCoefficient (cpar z) (productPar x z))=
      (finiteCoefficient (cpar z) (productPar x z)/logCoefficient (cpar z) (productPar x z))/2:=by ring
  rw [e,e]
  linarith

theorem actual_positive_angular_static_BF_gap_from_constant_mode (μ:ℝ) {lam:ℝ} (lp:0<lam):
    finiteCoefficient 1 (productPar lam 0)/(2*logCoefficient 1 (productPar lam 0))+log μ<
      finiteCoefficient 1 (3/16)/(2*logCoefficient 1 (3/16))+log μ:=by
  have h:=actual_nonnegative_angular_BF_coefficient_order (lam:=0) (k:=lam) (z:=0) le_rfl lp le_rfl μ
  have e:productPar 0 0=(3/16:ℝ):=by norm_num [productPar]
  rw [e] at h
  simpa [cpar] using h

#print axioms original_zero_balanced_finite_ratio_strict
#print axioms actual_positive_angular_static_BF_gap_from_constant_mode
end AdS4CFT3.Scalar.Thermal.BF.ZeroBalanced
