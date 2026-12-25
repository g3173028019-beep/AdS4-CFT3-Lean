import AdS4CFT3.HydroNonlinearRNTaylorRadius
import Mathlib.Analysis.Analytic.Binomial

/-!
# Summing the actual neutral charge series back to the black brane

The entries of the cumulant ladder are not an asymptotic fit. Inside
the already sharp radius their Taylor series sums to the independently
known finite-bias fourth susceptibility. A generalized binomial law
is matched to its coefficients, not posited as an additional ansatz.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 510000
open Real Set Filter Polynomial
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.Spectral.NonlinearRN

theorem binomial_step (z : ℝ) (n : ℕ) :
    ((n:ℝ)+1)*Ring.choose z (n+1)=(z-(n:ℝ))*Ring.choose z n := by
  have h:=Ring.descPochhammer_eq_factorial_smul_choose z (n+1)
  rw [descPochhammer_succ_right,smeval_mul,Ring.descPochhammer_eq_factorial_smul_choose,
      smeval_sub,smeval_X,smeval_natCast] at h
  simp only [npow_one,npow_zero,nsmul_eq_mul,Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ,
    mul_one] at h
  apply mul_left_cancel₀ (by exact_mod_cast Nat.factorial_ne_zero n : (n.factorial:ℝ)≠0)
  linear_combination (norm:=ring) -h

theorem term_binomial (x : ℝ) (n : ℕ) :
    taylorTerm x n=coefficient 0*(Ring.choose (-5/2:ℝ) n*(biasSquare x)^n) := by
  induction n with
  | zero => simp [taylorTerm]
  | succ n ih =>
    have e:Ring.choose (-5/2:ℝ) (n+1)=((-5/2:ℝ)-(n:ℝ))/((n:ℝ)+1)*Ring.choose (-5/2:ℝ) n := by
      field_simp [show (n:ℝ)+1≠0 by positivity]
      linear_combination (norm:=ring) 2*binomial_step (-5/2) n
    rw [term_update,ih,e,pow_succ]
    unfold ratioFactor
    field_simp [show 2*(n:ℝ)+2≠0 by positivity,show (n:ℝ)+1≠0 by positivity]; ring

theorem biased_closed_form (x : ℝ) :
    coefficient 0*(1+biasSquare x)^(-5/2:ℝ)=charge4 x := by
  let y:=disc x/scale
  have yp:0<y := div_pos (disc_pos x) scale_pos
  have s:1+biasSquare x=y^2 := by
    unfold biasSquare y; rw [div_pow,square_disc]; field_simp [scale_pos.ne']
  have e:(y^2)^(-5/2:ℝ)=(y^5)⁻¹ := by
    rw [←Real.rpow_natCast y 2,←Real.rpow_mul yp.le,show ((2:ℕ):ℝ)*(-5/2:ℝ)= -(5:ℝ) by norm_num,
      Real.rpow_neg yp.le]; norm_num
  rw [s,e,coefficient_zero]; unfold y charge4
  field_simp [(disc_pos x).ne',scale_pos.ne']

theorem exact_neutral_series {x : ℝ} (inside : 3*x^2<scale^2) :
    HasSum (taylorTerm x) (charge4 x) := by
  let y:=biasSquare x
  have p:0≤y := by unfold y biasSquare; positivity
  have lt:y<1 := (div_lt_one (sq_pos_of_pos scale_pos)).mpr inside
  have r:y∈Metric.eball (0:ℝ) 1 := by
    rw [←ENNReal.ofReal_one,Metric.eball_ofReal,Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_nonneg p]
    exact lt
  have S:=(Real.one_add_rpow_hasFPowerSeriesOnBall_zero (a:=(-5/2:ℝ))).hasSum r
  simp only [binomialSeries,FormalMultilinearSeries.ofScalars_apply_eq,smul_eq_mul,zero_add] at S
  have e:taylorTerm x=fun n=>coefficient 0*(Ring.choose (-5/2:ℝ) n*y^n) := funext (term_binomial x)
  rw [←biased_closed_form,e]; exact S.mul_left (coefficient 0)

/-- There is no neutral Taylor extrapolation beyond its natural
physical scale, although the exact thermal function exists for all
real α: convergence to it is equivalent to the strict disk bound. -/
theorem exact_series_iff (x : ℝ) :
    HasSum (taylorTerm x) (charge4 x) ↔ 3*x^2<scale^2 :=
  ⟨fun h=>(sharp_bias_radius x).mp h.summable,exact_neutral_series⟩

end AdS4CFT3.Planar.Hydro.Spectral.NonlinearRN
