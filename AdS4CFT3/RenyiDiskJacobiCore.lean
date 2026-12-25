import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic
/-! # Actual AdS₄ disk Jacobi solution for a boundary shape Fourier harmonic
Write x=z/√(z²+ρ²) on the time-symmetric Poincaré half-space and take u=log√(z²+ρ²).
The dimensionless quadratic area in one angular mode is ∫[p U'²+n² w U²]dx.
We solve the Euler–Lagrange ODE and integrate this regulated action; no boundary
shape-response coefficient is assumed. cf. Mezei, arXiv:1411.7011. -/
noncomputable section
namespace AdS4CFT3.Renyi.Disk
open Real Filter Set
open scoped Topology
def ratio(x:ℝ):=(1-x)/(1+x)
def B(n x:ℝ):=(ratio x)^(n/2)
def U(n x:ℝ):=B n x*(1+n*x)
def p(x:ℝ):=(1-x^2)/x^2
def w(x:ℝ):=1/(x^2*(1-x^2))
def vel(n x:ℝ):= -n*(n+x)*x/(1-x^2)*B n x
def J(n x:ℝ):= -n*((n+x)/x)*B n x
def energy(n x:ℝ):=p x*(deriv (U n) x)^2+n^2*w x*(U n x)^2
def endFlux(n x:ℝ):= -(U n x*J n x)
lemma pos {x:ℝ}(a:0≤x)(b:x<1):0<ratio x:=by unfold ratio;exact div_pos (by linarith) (by linarith)
lemma gap{x:ℝ}(a:0≤x)(b:x<1):0<1-x^2:=by nlinarith [mul_pos (sub_pos.mpr b) (show 0<1+x by linarith)]
lemma ratioD {x:ℝ}(a:0≤x):HasDerivAt ratio (-2/(1+x)^2) x:=by
  have d:=(hasDerivAt_id' x);apply ((d.const_sub 1).fun_div (d.const_add 1) (by dsimp;linarith)).congr_deriv
  ring
lemma BD(n:ℝ){x:ℝ}(a:0≤x)(b:x<1):HasDerivAt (B n) (-(n/(1-x^2))*B n x) x:=by
  have h:=pos a b;have den:1+x≠0:=by linarith
  apply ((ratioD a).rpow_const (p:=n/2) (Or.inl h.ne')).congr_deriv
  rw [rpow_sub h _ _,rpow_one];unfold B;set t:=(ratio x)^(n/2)
  unfold ratio;field_simp [(gap a b).ne',den,(sub_pos.mpr b).ne'] <;> ring
theorem UD(n:ℝ){x:ℝ}(a:0≤x)(b:x<1):HasDerivAt (U n) (vel n x) x:=by
  have d:=(((hasDerivAt_id' x).const_mul n).const_add 1)
  have d':HasDerivAt (fun t:ℝ=>1+n*t) n x:=by simpa using d
  apply ((BD n a b).fun_mul d').congr_deriv;unfold vel
  field_simp [(gap a b).ne'] <;> ring
theorem current(n:ℝ){x:ℝ}(a:0<x)(b:x<1):p x*deriv (U n) x=J n x:=by
  rw [(UD n a.le b).deriv];unfold p vel J;field_simp [a.ne',(gap a.le b).ne'] <;> ring
lemma JD(n:ℝ){x:ℝ}(a:0<x)(b:x<1):HasDerivAt (J n) (n^2*w x*U n x) x:=by
  have d:=hasDerivAt_id' x
  have k:HasDerivAt (fun t:ℝ=>(n+t)/t) ((-n)/x^2) x:=by
    apply ((d.const_add n).fun_div d a.ne').congr_deriv
    field_simp [a.ne'] <;> ring
  apply ((k.const_mul (-n)).fun_mul (BD n a.le b)).congr_deriv
  unfold w U;field_simp [a.ne',(gap a.le b).ne'] <;> ring
theorem jacobi(n:ℝ){x:ℝ}(a:0<x)(b:x<1):HasDerivAt (fun t=>p t*deriv (U n) t) (n^2*w x*U n x) x:=by
  apply (JD n a b).congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds a b] with t ht;exact current n ht.1 ht.2
lemma primitive(n:ℝ){x:ℝ}(a:0<x)(b:x<1):HasDerivAt (endFlux n) (-energy n x) x:=by
  apply (((UD n a.le b).fun_mul (JD n a b)).neg).congr_deriv
  unfold energy;rw [←current n a b,(UD n a.le b).deriv];ring
lemma energy_cont(n:ℝ){x:ℝ}(a:0<x)(b:x<1):ContinuousAt (energy n) x:=by
  apply ContinuousAt.congr_of_eventuallyEq (f:=fun t=>p t*(vel n t)^2+n^2*w t*(U n t)^2) ?_ ?_
  · have c:ContinuousAt (B n) x:=(BD n a.le b).continuousAt
    have u:ContinuousAt (U n) x:=(UD n a.le b).continuousAt
    unfold p vel w;fun_prop (disch:=first | exact (gap a.le b).ne' | exact mul_ne_zero (pow_ne_zero 2 a.ne') (gap a.le b).ne' | exact a.ne' | positivity)
  · filter_upwards [Ioo_mem_nhds a b] with t ht;simp [energy,(UD n ht.1.le ht.2).deriv]
theorem regulated_action(n:ℝ){a b:ℝ}(ha:0<a)(hab:a≤b)(hb:b<1):
    ∫ x in a..b,energy n x=endFlux n a-endFlux n b:=by
  have h:ContinuousOn (energy n) (uIcc a b):=by
    intro y hy;rw [uIcc_of_le hab] at hy;exact (energy_cont n (ha.trans_le hy.1) (hy.2.trans_lt hb)).continuousWithinAt
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f:=fun x=> -endFlux n x)
    (fun x hx=>by rw [uIcc_of_le hab] at hx;simpa only [Pi.neg_def,neg_neg] using (primitive n (ha.trans_le hx.1) (hx.2.trans_lt hb)).neg) h.intervalIntegrable];ring
lemma U_zero(n:ℝ):U n 0=1:=by simp [U,B,ratio]
lemma center {n:ℝ}(hn:0<n):ContinuousAt (U n) 1 ∧ U n 1=0 ∧
    ContinuousAt (endFlux n) 1 ∧ endFlux n 1=0:=by
  have r:ContinuousAt ratio 1:=(ratioD (x:=1) (by norm_num)).continuousAt
  have c:ContinuousAt (B n) 1:=r.rpow_const (Or.inr (by positivity))
  have u:ContinuousAt (U n) 1:=by unfold U;fun_prop
  have j:ContinuousAt (J n) 1:=by unfold J;fun_prop (disch:=norm_num)
  have z:U n 1=0:=by simp [U,B,ratio,Real.zero_rpow (ne_of_gt (half_pos hn))]
  exact ⟨u,z,(u.mul j).neg,by simp [endFlux,z]⟩
/-- The center is not an additional contribution to the cutoff action. -/
theorem cutoff_action {n a:ℝ}(hn:0<n)(ha:0<a)(hb:a<1):
    Tendsto (fun t=>∫x in a..t,energy n x) (𝓝[<] 1) (𝓝 (endFlux n a)):=by
  obtain ⟨_,_,c,e⟩:=center hn
  have t:=tendsto_const_nhds (x:=endFlux n a) (f:=𝓝[<] (1:ℝ))
  have l:=t.sub (c.tendsto.mono_left nhdsWithin_le_nhds);rw [e,sub_zero] at l
  apply l.congr';filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hb)] with t h1 h2
  exact (regulated_action n ha (le_of_lt h2) h1).symm
end AdS4CFT3.Renyi.Disk
