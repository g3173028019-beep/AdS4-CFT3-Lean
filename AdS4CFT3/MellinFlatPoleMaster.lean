import Mathlib.Analysis.Real.Pi.Wallis
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic
/-! # A discrete one-loop Mellin pole master as a positive angular integral

For the k=2 N=8 R|R⁴ and R⁴|R⁴ amplitudes of Alday–Chester–Raj
(arXiv:2107.10274v4), write the pole coordinate as s = -2X. The weights of
the convergent hypergeometric pole part are m!/(3/2)ₘ. We derive their
generating series and sum the collection of poles at all integer X ≥ 0.
No statement here replaces the finite-radius poles by a continuous cut. -/
namespace AdS4CFT3.MellinFlatPoleMaster
open Real MeasureTheory Set Filter Finset
noncomputable section
def ray (b:ℝ):Measure ℝ:=volume.restrict (Ioo 0 b)
theorem ray_int {b:ℝ}(hb:0≤b)(f:ℝ→ℝ):
    (∫r,f r ∂ray b)=∫r in 0..b,f r:=by
  rw [intervalIntegral.integral_of_le hb,integral_Ioc_eq_integral_Ioo];rfl
theorem ci {b:ℝ}(hb:0≤b){f:ℝ→ℝ}(hf:ContinuousOn f (Icc 0 b)):Integrable f (ray b):=
  (intervalIntegrable_iff_integrableOn_Ioo_of_le hb).1 (hf.intervalIntegrable_of_Icc hb)
def w (m:ℕ):ℝ:=∫r,(1-r^2)^m ∂ray 1
theorem w_zero:w 0=1:=by rw [w,ray_int zero_le_one];simp
theorem w_pos (m:ℕ):0≤w m:=by
  apply integral_nonneg_of_ae;filter_upwards [ae_restrict_mem (μ:=volume) (s:=Ioo (0:ℝ) 1) measurableSet_Ioo] with r hr
  exact pow_nonneg (by nlinarith [hr.1,hr.2,mul_nonneg hr.1.le (sub_nonneg.mpr hr.2.le)]) _
theorem w_rec (m:ℕ):(2*(m:ℝ)+3)*w (m+1)=2*(m+1)*w m:=by
  let F:=fun r:ℝ=>r*(1-r^2)^(m+1)
  let d:=fun r:ℝ=>(2*(m:ℝ)+3)*(1-r^2)^(m+1)-2*(m+1)*(1-r^2)^m
  have hd (r:ℝ):HasDerivAt F (d r) r:=by
    dsimp [F,d]
    convert! (hasDerivAt_id r).mul (((hasDerivAt_const r (1:ℝ)).sub ((hasDerivAt_id r).pow 2)).pow (m+1)) using 1
    all_goals simp [pow_succ] <;> ring
  have t:=intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=0) (b:=1) (fun r _=>hd r)
    (show IntervalIntegrable d volume 0 1 from (by fun_prop : Continuous d).intervalIntegrable ..)
  rw [←ray_int zero_le_one] at t
  unfold d at t
  rw [integral_sub ((ci zero_le_one (by fun_prop))) ((ci zero_le_one (by fun_prop))),
    integral_const_mul,integral_const_mul] at t
  change _*w (m+1)-_*w m=F 1-F 0 at t
  apply sub_eq_zero.mp
  simpa [F] using t
theorem positive_exchange {b:ℝ}{F:ℕ→ℝ→ℝ}{f:ℝ→ℝ}
    (hm:∀i,AEStronglyMeasurable (F i) (ray b))(hi:Integrable f (ray b))
    (hs:∀ᵐ r ∂ray b, HasSum (fun i=>F i r) (f r) ∧ ∀i,0≤F i r):
    HasSum (fun i=>∫r,F i r ∂ray b) (∫r,f r ∂ray b):=by
  apply hasSum_integral_of_dominated_convergence F hm
  · intro i;filter_upwards [hs] with r hr;rw [Real.norm_of_nonneg (hr.2 i)]
  · filter_upwards [hs] with r hr;exact hr.1.summable
  · apply hi.congr;filter_upwards [hs] with r hr;exact hr.1.tsum_eq.symm
  · filter_upwards [hs] with r hr;exact hr.1
theorem generator_raw {t:ℝ}(ht:0≤t)(ht':t<1):
    HasSum (fun m=>w m*t^m) (∫r,(1-t*(1-r^2))⁻¹ ∂ray 1):=by
  have hden:∀r∈Icc (0:ℝ) 1,1-t*(1-r^2)≠0:=fun r _=>by nlinarith [mul_nonneg ht (sq_nonneg r)]
  have h:=positive_exchange (F:=fun m r=>(1-r^2)^m*t^m) (f:=fun r=>(1-t*(1-r^2))⁻¹)
    (fun m=>(by fun_prop:Continuous _).aestronglyMeasurable)
    (ci zero_le_one (by fun_prop (disch:=exact hden))) (by
      filter_upwards [ae_restrict_mem (μ:=volume) (s:=Ioo (0:ℝ) 1) measurableSet_Ioo] with r hr
      have hpos:0≤1-r^2:=by nlinarith [hr.1,hr.2,mul_nonneg hr.1.le (sub_nonneg.mpr hr.2.le)]
      constructor
      · simpa [mul_pow,mul_comm t] using hasSum_geometric_of_lt_one (mul_nonneg ht hpos) (by nlinarith [mul_nonneg ht (sq_nonneg r)]:t*(1-r^2)<1)
      · intro i;positivity)
  simpa only [integral_mul_const,w] using h
theorem trig_gen {x:ℝ}(hx:0<x)(hx':x<π/2):
    HasSum (fun m=>w m*(sin x^2)^m) (x/(sin x*cos x)):=by
  have A:=sin_pos_of_pos_of_lt_pi hx (by linarith [pi_pos])
  have B:=cos_pos_of_mem_Ioo ⟨by linarith [pi_pos],hx'⟩
  have AB:=sin_sq_add_cos_sq x
  have k:=generator_raw (sq_nonneg (sin x)) (by nlinarith [sq_pos_of_pos B])
  have hden (r:ℝ):1-sin x^2*(1-r^2)≠0:=by nlinarith [mul_nonneg (sq_nonneg (sin x)) (sq_nonneg r),sq_pos_of_pos B]
  let F:=fun r:ℝ=>arctan (r*(sin x/cos x))/(sin x*cos x)
  have d (r:ℝ):HasDerivAt F ((1-sin x^2*(1-r^2))⁻¹) r:=by
    dsimp [F]
    convert! (((hasDerivAt_id r).mul_const (sin x/cos x)).arctan.div_const (sin x*cos x)) using 1
    simp only [id_eq,one_mul];field_simp [B.ne',A.ne',hden r] <;> first | positivity | linear_combination sin x * AB | linear_combination cos x * sin x * AB | nlinarith [sq_pos_of_pos B]
  have c:Continuous (fun r:ℝ=>(1-sin x^2*(1-r^2))⁻¹):=by fun_prop (disch:=exact hden _)
  rw [ray_int zero_le_one,intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _=>d r) (c.intervalIntegrable ..)] at k
  simpa [F,←tan_eq_sin_div_cos,arctan_tan (by linarith [pi_pos]:-(π/2)<x) hx'] using k
def moment (N:ℕ):ℝ:=∫x,x*sin x^(2*N) ∂ray (π/2)
def term (X:ℝ)(m:ℕ):ℝ:=w m/(2*((m:ℝ)+X+1))
def master (X:ℝ):ℝ:=∑'m,term X m
theorem single (m N:ℕ):(∫x,sin x^(2*(m+N)+1)*cos x ∂ray (π/2))=1/(2*((m:ℝ)+N+1)):=by
  let k:=2*(m+N)+1
  let F:=fun x:ℝ=>sin x^(k+1)/((k:ℝ)+1)
  have hd (x:ℝ):HasDerivAt F (sin x^k*cos x) x:=by
    dsimp [F];convert! ((hasDerivAt_sin x).pow (k+1)).div_const ((k:ℝ)+1) using 1
    push_cast;field_simp <;>ring
  have hc:Continuous (fun x:ℝ=>sin x^k*cos x):=by fun_prop
  rw [ray_int pi_div_two_pos.le,intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _=>hd x) (hc.intervalIntegrable ..)]
  dsimp [F,k];push_cast;simp;field_simp;ring
theorem angular (N:ℕ):HasSum (term N) (moment N):=by
  let F:=fun (m:ℕ)(x:ℝ)=>w m*(sin x^(2*(m+N)+1)*cos x)
  have h:=positive_exchange (F:=F) (f:=fun x=>x*sin x^(2*N))
    (fun m=>(by fun_prop:Continuous (F m)).aestronglyMeasurable) (ci pi_div_two_pos.le (by fun_prop)) (by
      filter_upwards [ae_restrict_mem (μ:=volume) (s:=Ioo (0:ℝ) (π/2)) measurableSet_Ioo] with x hx
      have A:=sin_pos_of_pos_of_lt_pi hx.1 (by linarith [hx.2,pi_pos])
      have B:=cos_pos_of_mem_Ioo ⟨by linarith [hx.1,pi_pos],hx.2⟩
      constructor
      · convert (trig_gen hx.1 hx.2).mul_right (sin x^(2*N+1)*cos x) using 1
        · funext m;dsimp [F];rw [Nat.mul_add,pow_succ,pow_add,pow_succ,pow_mul];ring
        · rw [pow_succ];field_simp <;>ring
      · intro m;dsimp [F];positivity [w_pos m])
  change HasSum (fun m=>term N m) (moment N)
  simpa only [F,integral_const_mul,single,term,mul_div_assoc,mul_one_div,moment] using h
theorem master_nat (N:ℕ):master N=moment N:=(angular N).tsum_eq
#print axioms w_rec
#print axioms master_nat
end
end AdS4CFT3.MellinFlatPoleMaster
