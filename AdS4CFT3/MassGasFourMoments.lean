import AdS4CFT3.MassGasVariance

/-! # Normalized mass derivatives and finite-rank four-point moments
The susceptibility denominator is strictly nonzero at all positive
ranks, not just at the explicitly evaluated ranks. -/
noncomputable section
namespace AdS4CFT3.MassGas
open Oscillatory QuantumGas Real MeasureTheory ProbabilityTheory Filter Set
open scoped Topology

def normPartition (k n:ℕ) (m:ℝ) := (partition k n m).re/(partition k n 0).re
theorem normPartition_char {k:ℕ} (hk:0<k) (n:ℕ) :
    normPartition k n=(fun m=>(charFun (law k n) m).re) := by
  have := law_prob hk n;funext m
  rw [normPartition,char_representation hk,char_representation hk,charFun_zero]
  simp [Complex.mul_re,(fredholm_pos hk n).ne']

lemma law_Lp {k p:ℕ} (hk:0<k) (n:ℕ) (hp:p≠0) : MemLp id p (law k n) := by
  apply (integrable_norm_rpow_iff (by fun_prop) (by exact_mod_cast hp) (by simp)).mp
  simp only [ENNReal.toReal_natCast,Real.rpow_natCast]
  rw [law,integrable_map_measure (by fun_prop) (@obs_cont n).measurable.aemeasurable]
  rw [ensemble,integrable_withDensity_iff_integrable_smul' (dens_meas hk n) (.of_forall fun _=>ENNReal.ofReal_lt_top)]
  simp_rw [dens_real hk,smul_eq_mul]
  convert (moments_int hk n p).div_const ((2:ℝ)^p*mass k n) using 1
  funext x;change minor k x/mass k n*‖observable x‖^p=_
  rw [observable,Real.norm_eq_abs,abs_div,abs_neg,abs_of_pos (by norm_num : (0:ℝ)<2),div_pow];ring

lemma it_re {f:ℝ→ℂ} (n:ℕ) (h:ContDiff ℝ n f) :
    iteratedDeriv n (fun x=>(f x).re)=fun x=>(iteratedDeriv n f x).re := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [iteratedDeriv_succ,iteratedDeriv_succ,ih (h.of_le (by exact_mod_cast Nat.le_succ n))]
    funext x;exact (re_has ((h.differentiable_iteratedDeriv' n x).hasDerivAt)).deriv

theorem normalized_deriv {k p:ℕ} (hk:0<k) (n:ℕ) (hp:p≠0) :
    iteratedDeriv p (normPartition k n) 0 =
      (Complex.I^p*(∫x:Vec n,(observable x)^p ∂ensemble k n : ℝ)).re := by
  have := law_prob hk n
  have h:=law_Lp hk n hp
  rw [normPartition_char hk,it_re p (contDiff_charFun h)]
  simp only [iteratedDeriv_charFun_zero h]
  rw [law,integral_map (@obs_cont n).measurable.aemeasurable (by fun_prop)]

def moment (k n p:ℕ) := ∫x:Vec n,(total x)^p ∂ensemble k n

theorem second_moment {k:ℕ} (hk:0<k) (n:ℕ) :
    iteratedDeriv 2 (normPartition k n) 0= -moment k n 2/4 := by
  rw [normalized_deriv hk n (by decide)];simp only [Complex.I_sq,neg_one_mul,Complex.neg_re,Complex.ofReal_re]
  rw [moment,neg_div,←integral_div];congr 1;apply integral_congr_ae;exact .of_forall fun x=>by unfold observable;ring

theorem fourth_moment {k:ℕ} (hk:0<k) (n:ℕ) :
    iteratedDeriv 4 (normPartition k n) 0=moment k n 4/16 := by
  rw [normalized_deriv hk n (by decide)]
  rw [show Complex.I^4=1 by rw [show (4:ℕ)=2*2 by decide,pow_mul,Complex.I_sq];norm_num,one_mul,Complex.ofReal_re,moment,←integral_div]
  apply integral_congr_ae;exact .of_forall fun x=>by unfold observable;ring

/-- A strictly positive second moment, from an open neighbourhood of a
positive, noncolliding eigenvalue configuration of the actual minor. -/
theorem second_positive {k n:ℕ} (hk:0<k) (hn:0<n) : 0<moment k n 2 := by
  let x (i:Fin n):ℝ := (i.val:ℝ)+1
  have hi : Function.Injective x := by intro i j h;apply Fin.ext;dsimp [x] at h;exact_mod_cast (add_right_cancel h)
  have ht : 0<total x := by
    haveI : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
    exact Finset.sum_pos (fun i _=>show 0<(i.val:ℝ)+1 by positivity) Finset.univ_nonempty
  have hx : 0<minor k x := by rw [minor_eq_boltzmann hk hi];positivity
  have H : 0<∫y:Vec n,|total y|^2*minor k y :=
    integral_pos_of_integrable_nonneg_ne_zero (((@total_cont n).abs.pow 2).mul (continuous_minor hk))
      (moments_int hk n 2) (fun y=>mul_nonneg (by positivity) (minor_bounds hk y).1)
      (mul_pos (sq_pos_of_pos (abs_pos.mpr ht.ne')) hx).ne'
  rw [moment,ensemble_integral hk];simp only [smul_eq_mul]
  convert div_pos H (mass_pos hk n) using 1
  rw [←integral_div];apply integral_congr_ae;exact .of_forall fun y=>by dsimp;rw [sq_abs];ring

end AdS4CFT3.MassGas
