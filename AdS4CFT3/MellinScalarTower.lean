import AdS4CFT3.PrimaryAxis
import AdS4CFT3.StressRadialBridge
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! # The actual N=8 Mellin scalar exchange tower
The tree-level Mellin exchange prescription is physical input as in Chester
arXiv:1803.01379, (17)–(21). The infinite descendant sum, its Gamma-function
resummation below threshold, and the fixed moments entering spin 1 and 2
are proved rather than assigned as data. -/
namespace AdS4CFT3.MellinScalarTower
open JacobiNorm BallJacobi Real Set MeasureTheory Filter
open scoped Topology
noncomputable section

def weight (m:ℕ) := rising (1/2) m/m.factorial
def pole (m:ℕ) :ℝ:=2*m+1
theorem weight_pos (m:ℕ) : 0<weight m:=div_pos (rising_pos (by norm_num) _) (by positivity)
theorem pole_pos (m:ℕ) : 0<pole m:=by unfold pole;positivity

theorem coeff (x:ℝ) (n:ℕ) : Ring.choose (x+n-1) n=rising x n/n.factorial := by
  rw [←Ring.multichoose_eq]
  apply (eq_div_iff (by exact_mod_cast n.factorial_ne_zero)).mpr
  rw [mul_comm,←nsmul_eq_mul,Ring.factorial_nsmul_multichoose_eq_ascPochhammer,Polynomial.ascPochhammer_smeval_eq_eval]
  induction n with
  | zero=>simp [rising]
  | succ n ih=>rw [ascPochhammer_succ_right,Polynomial.eval_mul,Polynomial.eval_add,Polynomial.eval_X,Polynomial.eval_natCast,ih,rising_succ_right];ring

theorem generating {x:ℝ} (hx:0<x) (ht:x<1) :
    HasSum (fun m:ℕ=>weight m*x^m) (1/(1-x)^(1/2:ℝ)) := by
  have hm : x∈Metric.eball (0:ℝ) 1 := by rw [←ENNReal.ofReal_one,Metric.eball_ofReal];simpa [Real.norm_eq_abs,abs_of_pos hx] using ht
  have h:=(Real.one_div_one_sub_rpow_hasFPowerSeriesOnBall_zero (1/2)).hasSum_sub hm
  simp only [sub_zero,FormalMultilinearSeries.ofScalars_apply_eq,coeff,smul_eq_mul] at h
  exact h.congr_fun fun n=>by simp only [weight] <;>ring

def beta (u:ℝ) :=Gamma u*Gamma (1/2)/Gamma (u+1/2)
theorem beta_pos {u:ℝ} (hu:0<u) : 0<beta u:=div_pos (mul_pos (Gamma_pos_of_pos hu) (Gamma_pos_of_pos (by norm_num))) (Gamma_pos_of_pos (by positivity))

theorem beta_sum {u:ℝ} (hu:0<u) :
    HasSum (fun m:ℕ=>weight m/(u+m)) (beta u) := by
  let μ:=volume.restrict (Ioo (0:ℝ) 1)
  let f (m:ℕ) (x:ℝ):=x^(u-1)*(weight m*x^m)
  let F (x:ℝ):=x^(u-1)*(1-x)^((1/2:ℝ)-1)
  have ha : ∀ᵐ x ∂μ,x∈Ioo (0:ℝ) 1 := ae_restrict_mem measurableSet_Ioo
  have hh : ∀ᵐ x ∂μ,HasSum (fun m=>f m x) (F x) := by
    filter_upwards [ha] with x hx
    have h:=(generating hx.1 hx.2).mul_left (x^(u-1))
    have hh' : (1-x)^((1/2:ℝ)-1)=1/(1-x)^(1/2:ℝ) := by rw [show ((1/2:ℝ)-1)= -(1/2:ℝ) by ring,Real.rpow_neg (sub_pos.mpr hx.2).le];simp
    simpa only [f,F,hh'] using h
  have hF : (∫x,F x ∂μ)=beta u := by
    change (∫x in Ioo (0:ℝ) 1,F x)=_
    rw [←integral_Ioc_eq_integral_Ioo,←intervalIntegral.integral_of_le zero_le_one]
    exact beta_integral hu (by norm_num)
  have hInt : Integrable F μ := Integrable.of_integral_ne_zero (hF.trans_ne (beta_pos hu).ne')
  have hm (m:ℕ) : AEStronglyMeasurable (f m) μ :=by unfold f;fun_prop
  have hnn m : ∀ᵐ x ∂μ,‖f m x‖≤f m x :=by
    filter_upwards [ha] with x hx
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (Real.rpow_nonneg hx.1.le _) (mul_nonneg (weight_pos m).le (pow_nonneg hx.1.le m)))]
  have H:=hasSum_integral_of_dominated_convergence f hm hnn (hh.mono fun _ h=>h.summable)
    (hInt.congr (hh.mono fun _ h=>h.tsum_eq.symm)) hh
  rw [hF] at H
  apply H.congr_fun;intro m
  have hm' : 0<u+(m:ℝ):=by positivity
  have eqn : f m=ᵐ[μ] fun x=>weight m*x^(u+(m:ℝ)-1) := by
    filter_upwards [ha] with x hx
    unfold f
    rw [show u+(m:ℝ)-1=(u-1)+m by ring,Real.rpow_add hx.1,Real.rpow_natCast];ring
  rw [integral_congr_ae eqn,integral_const_mul]
  symm
  change weight m*(∫ x in Ioo (0:ℝ) 1,x^(u+(m:ℝ)-1))=_
  rw [←integral_Ioc_eq_integral_Ioo,←intervalIntegral.integral_of_le zero_le_one,
    integral_rpow (Or.inl (by linarith)),show u+(m:ℝ)-1+1=u+m by ring,one_rpow,Real.zero_rpow hm'.ne',sub_zero];ring

/-- Scalar exchange in the Mellin normalization with unit m=0 residue. -/
def term (s:ℂ) (m:ℕ) := (weight m:ℂ)/(s-(pole m:ℂ))
def F (s:ℂ) :=∑' m,term s m

theorem below {s:ℝ} (hs:s<1) :
    HasSum (fun m=>term s m) ((-(1/2:ℝ)*beta ((1-s)/2):ℝ):ℂ) := by
  have H:=(beta_sum (show 0<(1-s)/2 by linarith)).mul_left (-(1/2:ℝ))
  apply (Complex.hasSum_ofReal.mpr H).congr_fun
  intro m;unfold term pole
  push_cast
  have hp : (s:ℂ)-(2*m+1)≠0:=by
    exact_mod_cast (show s-(2*(m:ℝ)+1)≠0 by have := Nat.cast_nonneg (α:=ℝ) m;linarith)
  have hq : ((1-(s:ℂ))/2+m)≠0:=by
    exact_mod_cast (show (1-s)/2+(m:ℝ)≠0 by have := Nat.cast_nonneg (α:=ℝ) m;linarith)
  rw [show ((1-(s:ℂ))/2+m)= -((s:ℂ)-(2*m+1))/2 by ring,div_div_eq_mul_div,div_neg];ring

theorem closed {s:ℝ} (hs:s<1) :
    F s=((-(sqrt π)/2*Gamma ((1-s)/2)/Gamma (1-s/2):ℝ):ℂ) := by
  rw [F,(below hs).tsum_eq,beta,Real.Gamma_one_half_eq,show (1-s)/2+1/2=1-s/2 by ring];push_cast;ring

theorem moment₁ : HasSum (fun m=>weight m/pole m) (π/2) := by
  have h:=(beta_sum (show (0:ℝ)<1/2 by norm_num)).mul_left (1/2:ℝ)
  rw [beta,show (1/2:ℝ)+1/2=1 by norm_num,Real.Gamma_one,Real.Gamma_one_half_eq,
    ←sq,Real.sq_sqrt pi_pos.le,div_one,one_div_mul_eq_div] at h
  exact h.congr_fun fun m=>by unfold pole;field_simp [show (1/2:ℝ)+m≠0 by positivity,show 2*(m:ℝ)+1≠0 by positivity] <;>ring

theorem moment₃ : HasSum (fun m=>weight m/(pole m+2)) (π/4) := by
  have h:=(beta_sum (show (0:ℝ)<3/2 by norm_num)).mul_left (1/2:ℝ)
  rw [beta,show (3/2:ℝ)+1/2=2 by norm_num,Real.Gamma_two,
    show (3/2:ℝ)=1/2+1 by norm_num,Real.Gamma_add_one (by norm_num : (1/2:ℝ)≠0),Real.Gamma_one_half_eq] at h
  convert h using 1
  · funext m;unfold pole;field_simp [show (1/2:ℝ)+1+m≠0 by positivity,show 2*(m:ℝ)+1+2≠0 by positivity] <;>ring
  · nlinarith [Real.sq_sqrt pi_pos.le]

#print axioms closed
#print axioms moment₃
end
end AdS4CFT3.MellinScalarTower
