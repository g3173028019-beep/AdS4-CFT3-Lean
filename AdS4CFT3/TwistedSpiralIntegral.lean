import AdS4CFT3.TwistedSpiral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
/-! # Exact finite-interval integral on a logarithmic spiral
A moving gauge phase remains in the exponential. Termwise integration yields
the true complex dilogarithm divided by the complex slope, with exponentially
small endpoint loss, uniformly in the angular velocity. -/
noncomputable section
namespace AdS4CFT3.Twisted.RadialBethe
open Finset Set Complex Filter MeasureTheory
open scoped Topology
def liMode (θ D w A:ℝ)(n:ℕ):ℂ:=phase θ^n/(n:ℂ)^2*Complex.exp (((n:ℂ)*slope D w)*(A:ℂ))
def liDisk (θ D w A:ℝ):ℂ:=∑'n:ℕ,liMode θ D w A n
def unitLi (θ:ℝ):ℂ:=∑'n:ℕ,phase θ^n/(n:ℂ)^2
def logMode (θ D w:ℝ)(n:ℕ)(s:ℝ):ℂ:=phase θ^n/(n:ℂ)*Complex.exp (((n:ℂ)*slope D w)*(s:ℂ))
theorem slope_re (D w:ℝ):(slope D w).re= -D:=by simp [slope]
private theorem nre (D w:ℝ)(n:ℕ):((n:ℂ)*slope D w).re= -(n:ℝ)*D:=by simp [Complex.mul_re,slope_re]
private theorem norm_mode (θ D w x:ℝ)(n:ℕ):‖logMode θ D w n x‖=1/(n:ℝ)*Real.exp ((-(n:ℝ)*D)*x):=by
  unfold logMode;rw [norm_mul,norm_div,norm_pow,norm_phase,one_pow,Complex.norm_natCast,Complex.norm_exp,Complex.mul_re,nre];simp
private theorem norm_li (θ D w x:ℝ)(n:ℕ):‖liMode θ D w x n‖=1/(n:ℝ)^2*Real.exp ((-(n:ℝ)*D)*x):=by
  unfold liMode;rw [norm_mul,norm_div,norm_pow,norm_pow,norm_phase,one_pow,Complex.norm_natCast,Complex.norm_exp,Complex.mul_re,nre];simp
theorem unitLi_bound {θ D w A:ℝ}(hD:0<D)(hA:0≤A)(n:ℕ):
    ‖liMode θ D w A n‖≤Real.exp (-D*A)*(1/(n:ℝ)^2):=by
  rw [norm_li,mul_comm (Real.exp _)]
  by_cases hn:n=0
  · simp [hn]
  · have hr:1≤(n:ℝ):=by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
    gcongr <;>nlinarith [mul_nonneg (sub_nonneg.mpr hr) hD.le]
private theorem liSummable {θ D w A:ℝ}(hD:0<D)(hA:0≤A):Summable (liMode θ D w A):=
  (((Real.summable_one_div_nat_pow.mpr (by decide:1<2)).mul_left (Real.exp (-D*A))).of_norm_bounded (unitLi_bound hD hA))
theorem liDisk_bound {θ D w A:ℝ}(hD:0<D)(hA:0≤A):
    ‖liDisk θ D w A‖≤Real.exp (-D*A)*(∑'n:ℕ,1/(n:ℝ)^2):=by
  rw [←tsum_mul_left];apply (norm_tsum_le_tsum_norm (liSummable (θ:=θ) (w:=w) hD hA).norm).trans
  exact ((liSummable hD hA).norm.tsum_le_tsum (unitLi_bound hD hA)
    ((Real.summable_one_div_nat_pow.mpr (by decide:1<2)).mul_left _))
@[simp] theorem liDisk_zero (θ D w:ℝ):liDisk θ D w 0=unitLi θ:=by simp [liDisk,liMode,unitLi]
private theorem logMode_eq (θ D w s:ℝ)(n:ℕ):wave θ D w s^n/(n:ℂ)=logMode θ D w n s:=by
  unfold wave logMode;rw [mul_pow,←Complex.exp_nat_mul];rw [mul_assoc (n:ℂ)];ring
private theorem modeInt {D:ℝ}(hD:0<D)(θ w:ℝ)(n:ℕ)(A:ℝ):
    IntegrableOn (logMode θ D w n) (Ioi A):=by
  by_cases hn:n=0
  · subst n;rw [show logMode θ D w 0=(fun _ : ℝ=> (0:ℂ)) by funext x;simp [logMode]];exact integrable_zero ..
  · have hr:0<(n:ℝ):=by exact_mod_cast Nat.pos_of_ne_zero hn
    apply Integrable.const_mul;apply integrableOn_exp_mul_complex_Ioi;rw [nre];exact mul_neg_of_neg_of_pos (neg_lt_zero.mpr hr) hD
private theorem absMode {D A:ℝ}(hD:0<D)(θ w:ℝ)(n:ℕ):
    (∫x:ℝ in Ioc 0 A,‖logMode θ D w n x‖)≤(1/D)*(1/(n:ℝ)^2):=by
  by_cases hn:n=0
  · simp [hn,logMode]
  · have hr:0<(n:ℝ):=by exact_mod_cast Nat.pos_of_ne_zero hn
    have hb: -(n:ℝ)*D<0:=mul_neg_of_neg_of_pos (neg_lt_zero.mpr hr) hD
    calc
      _≤∫x:ℝ in Ioi 0,‖logMode θ D w n x‖:=setIntegral_mono_set (modeInt hD θ w n 0).norm
        (Filter.Eventually.of_forall (fun x=>norm_nonneg _)) (Filter.Eventually.of_forall (fun x (hx:x∈Set.Ioc (0:ℝ) A)=>hx.1))
      _=_:=by simp_rw [norm_mode];rw [integral_const_mul,integral_exp_mul_Ioi hb];simp;ring
private theorem mode_eval {D A:ℝ}(hD:0<D)(θ w:ℝ)(hA:0≤A)(n:ℕ):
    (∫x:ℝ in Ioc 0 A,logMode θ D w n x)=(liMode θ D w A n-liMode θ D w 0 n)/slope D w:=by
  by_cases hn:n=0
  · simp [hn,logMode,liMode]
  · have hr:0<(n:ℝ):=by exact_mod_cast Nat.pos_of_ne_zero hn
    have hv:slope D w≠0:=by intro h;have e:=slope_re D w;rw [h] at e;simp at e;linarith
    have hn':(n:ℂ)≠0:=by exact_mod_cast hn
    rw [←intervalIntegral.integral_of_le hA]
    unfold logMode liMode;rw [intervalIntegral.integral_const_mul,integral_exp_mul_complex (mul_ne_zero hn' hv)]
    simp only [Complex.ofReal_zero,mul_zero,Complex.exp_zero,mul_one]
    field_simp
theorem spiral_integral {D A:ℝ}(hD:0<D)(θ w:ℝ)(hA:0≤A):
    (∫x:ℝ in (0:ℝ)..A,spiral θ D w x)=(liDisk θ D w A-unitLi θ)/slope D w:=by
  rw [intervalIntegral.integral_of_le hA]
  have E:(∫x:ℝ in Ioc 0 A,spiral θ D w x)=∫x:ℝ in Ioc 0 A,∑'n:ℕ,logMode θ D w n x:=by
    apply setIntegral_congr_fun measurableSet_Ioc;intro x hx
    have hn:‖wave θ D w x‖<1:=by rw [norm_wave,Real.exp_lt_one_iff];exact mul_neg_of_neg_of_pos (neg_lt_zero.mpr hD) hx.1
    have hz:=Complex.hasSum_taylorSeries_neg_log hn;simp_rw [logMode_eq] at hz;exact hz.tsum_eq.symm
  rw [E,←integral_tsum_of_summable_integral_norm (fun n=>(modeInt hD θ w n 0).mono_set (show Set.Ioc (0:ℝ) A⊆Set.Ioi 0 from fun _ hx=>hx.1))
    (Summable.of_nonneg_of_le (fun _=>integral_nonneg (fun _=>norm_nonneg _)) (absMode hD θ w)
      ((Real.summable_one_div_nat_pow.mpr (by decide:1<2)).mul_left (1/D)))]
  simp_rw [mode_eval hD θ w hA];rw [tsum_div_const,(liSummable hD hA).tsum_sub (liSummable hD le_rfl)]
  change _=(liDisk θ D w A-unitLi θ)/slope D w;rw [←liDisk_zero θ D w];rfl
theorem unitLi_re {θ:ℝ}(hθ:θ∈Icc 0 (2*Real.pi)):(unitLi θ).re=gp 1 Real.pi θ/2:=by
  have hz:=Complex.hasSum_re (liSummable (θ:=θ) (w:=0) (A:=0) (by norm_num:0<(1:ℝ)) le_rfl).hasSum
  change HasSum _ (liDisk θ 1 0 0).re at hz;rw [liDisk_zero] at hz
  have H (n:ℕ):(liMode θ 1 0 0 n).re=Real.cos (n*θ)/(n:ℝ)^2:=by
    have eq:phase θ^n=phase (n*θ):=by rw [unit_cis,unit_cis,←Complex.exp_nat_mul];push_cast;congr 1;ring
    simp [liMode,eq,←Nat.cast_pow,Complex.div_natCast_re,phase_re]
  simp_rw [H] at hz;exact hz.unique (di_fourier hθ.1 hθ.2)
#print axioms spiral_integral
#print axioms unitLi_re
end AdS4CFT3.Twisted.RadialBethe
