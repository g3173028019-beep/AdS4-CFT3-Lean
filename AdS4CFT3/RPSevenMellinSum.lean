import AdS4CFT3.RPSevenEtaRegularization
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Analysis.PSeries
/-! Justified termwise Mellin transformation of the convergent signed
spherical Dirac mode sum. Absolute integral bounds are proved from
the exact polynomial multiplicities and the Gamma integral. -/
noncomputable section
namespace AdS4CFT3.RPSevenMellinSum
open MeasureTheory Set RPSevenEtaRegularization
open scoped Topology

def mass (n:ℕ):ℝ:=(n:ℝ)+7/2
def coefficient (n:ℕ):ℝ:=(RPSevenDirac.signed 0 n:ℝ)
theorem mass_pos (n:ℕ):0<mass n:=by unfold mass;positivity
theorem coefficient_bound (d:ℕ):|coefficient d|≤8*((d:ℝ)+1)^6:=by
  have h:((d+6).choose 6:ℝ)≤((d:ℝ)+1)^6:=by exact_mod_cast Nat.choose_add_le_add_one_pow d 6
  unfold coefficient;rw [RPSevenDirac.standard];push_cast; simp [abs_mul,abs_pow];linarith

theorem absolute {x:ℝ} (hs:7<x):Summable fun n:ℕ=>|coefficient n| *(1/mass n)^x:=by
  have hh:Summable (fun n:ℕ=>((n:ℝ)+1)^(6-x)):=by
    simpa using (summable_nat_add_iff (f:=fun n:ℕ=>(n:ℝ)^(6-x)) 1).mpr (Real.summable_nat_rpow.mpr (by linarith))
  apply (hh.mul_left 8).of_nonneg_of_le
  · intro n;exact mul_nonneg (abs_nonneg _) (Real.rpow_nonneg (by unfold mass;positivity) _)
  · intro n
    have hn:0<(n:ℝ)+1:=by positivity
    have he: (1/mass n)^x≤((n:ℝ)+1)^(-x):=by
      rw [one_div,←Real.rpow_neg_eq_inv_rpow];exact Real.rpow_le_rpow_of_nonpos hn (by unfold mass;linarith) (by linarith)
    calc
      _ ≤ (8*((n:ℝ)+1)^6)*(((n:ℝ)+1)^(-x)) :=mul_le_mul (coefficient_bound n) he (Real.rpow_nonneg (one_div_nonneg.mpr (mass_pos _).le) _) (by positivity)
      _ = 8*(((n:ℝ)+1)^(6-x)) :=by rw [sub_eq_add_neg,Real.rpow_add hn,show ((n:ℝ)+1)^(6:ℝ)=((n:ℝ)+1)^6 by norm_num];ring

def integrand (s:ℂ) (x:ℝ) (t:ℝ):ℂ:=(t:ℂ)^(s-1)*(Real.exp (-(x*t)):ℝ)
theorem norm_integrand (s:ℂ) (x:ℝ) {t:ℝ} (ht:0<t):‖integrand s x t‖=t^(s.re-1)*Real.exp (-(x*t)):=by
  rw [integrand,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),Complex.norm_cpow_eq_rpow_re_of_pos ht,Complex.sub_re,Complex.one_re]

theorem integrable {s:ℂ} {x:ℝ} (hs:0<s.re) (hx:0<x):IntegrableOn (integrand s x) (Ioi 0):=by
  have h:IntegrableOn (fun t:ℝ=>t^(s.re-1)*Real.exp (-(x*t))) (Ioi 0):=by
    simpa [neg_mul] using integrableOn_rpow_mul_exp_neg_mul_rpow (p:=1) (s:=s.re-1) (by linarith) zero_lt_one hx
  apply h.mono'
  · apply ContinuousOn.aestronglyMeasurable _ measurableSet_Ioi
    intro t ht
    unfold integrand
    have hc:ContinuousAt (fun v:ℝ=>(v:ℂ)^(s-1)) t:=by
      apply Complex.continuousAt_ofReal_cpow_const _ _; exact Or.inr (ne_of_gt (show 0<t from ht))
    exact (hc.mul (by fun_prop)).continuousWithinAt
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht; exact (norm_integrand _ _ ht).le

theorem integral_term {s:ℂ} {x:ℝ} (hs:0<s.re) (hx:0<x):
    ∫ t:ℝ in Ioi 0,integrand s x t=(1/(x:ℂ))^s*Complex.Gamma s:=by
  simpa [integrand,Complex.ofReal_exp] using Complex.integral_cpow_mul_exp_neg_mul_Ioi hs hx

theorem integral_norm {s:ℂ} {x:ℝ} (hs:0<s.re) (hx:0<x):
    ∫ t:ℝ in Ioi 0,‖integrand s x t‖=(1/x)^s.re*Real.Gamma s.re:=by
  exact (setIntegral_congr_fun measurableSet_Ioi fun t ht=>norm_integrand _ _ ht).trans (Real.integral_rpow_mul_exp_neg_mul_Ioi hs hx)

theorem termwise {s:ℂ} (hs:7<s.re):
  HasSum (fun n:ℕ=>(coefficient n:ℂ)*(1/(mass n:ℂ))^s*Complex.Gamma s)
    (mellin (fun t:ℝ=>(kernel t:ℂ)) s):=by
  have hs':0<s.re:=by linarith
  let F:=fun (n:ℕ) (t:ℝ)=>(coefficient n:ℂ)*integrand s (mass n) t
  have hi (n:ℕ):IntegrableOn (F n) (Ioi 0):=(integrable hs' (mass_pos n)).const_mul _
  have hN (n:ℕ):(∫ t in Ioi 0,‖F n t‖)=|coefficient n| *((1/mass n)^s.re*Real.Gamma s.re):=by
    simp_rw [F,norm_mul,Complex.norm_real,Real.norm_eq_abs,integral_const_mul,integral_norm hs' (mass_pos n)]
  have H:=hasSum_integral_of_summable_integral_norm hi (by
    simp_rw [hN,←mul_assoc]
    exact (absolute hs).mul_right (Real.Gamma s.re))
  convert H using 1
  · funext n;simp_rw [F,integral_const_mul,integral_term hs' (mass_pos n),mul_assoc]
  · apply setIntegral_congr_fun measurableSet_Ioi
    intro t ht
    have q:=((Complex.hasSum_ofReal.mpr (series ht))).mul_left ((t:ℂ)^(s-1))
    change (t:ℂ)^(s-1)*(kernel t:ℂ) = ∑' n:ℕ,F n t
    rw [←q.tsum_eq];apply tsum_congr;intro n
    simp only [F,integrand,mass,coefficient,Complex.ofReal_mul,neg_mul];ring

end AdS4CFT3.RPSevenMellinSum
#print axioms AdS4CFT3.RPSevenMellinSum.termwise
