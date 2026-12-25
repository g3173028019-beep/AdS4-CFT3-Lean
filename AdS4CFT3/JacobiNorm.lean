import AdS4CFT3.BallJacobi
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta

/-! # The exact norm of the radial Jacobi polynomial in the KG weight
A genuine Sturm–Liouville energy identity reduces the norm by one
excitation and shifts both endpoint exponents by one. -/
namespace AdS4CFT3.JacobiNorm
open BallJacobi GlobalSpectrum RadialOrthogonality Polynomial MeasureTheory Set
open scoped Polynomial BigOperators
noncomputable section

def α (l : ℕ) : ℝ := l+3/2
def β (Δ : ℝ) := Δ-1/2
def JNorm (Δ : ℝ) (l n : ℕ) : ℝ :=
  ∫ x in (0:ℝ)..1, weight Δ l x*((hyperPoly Δ l n).eval x)^2

theorem hyper_coeff (Δ : ℝ) (l n j : ℕ) : (hyperPoly Δ l n).coeff j=a Δ l n j := by
  rw [hyperPoly,truncPoly_coeff]
  split_ifs with h
  · rfl
  · have ha : a Δ l n (n+1)=0 := by simp [a,coeff_succ]
    have hb : n+1≤j := by omega
    have ht := coeff_tail_zero _ _ _ ha (j-(n+1))
    simpa [a,Nat.add_sub_of_le hb] using ht.symm

theorem hyper_ode (Δ : ℝ) (l n : ℕ) : pODE Δ l n (hyperPoly Δ l n) := by
  have ha : paramA Δ (Δ+l+2*n) l= -(n:ℝ) := by unfold paramA;ring
  have hb : paramB Δ (Δ+l+2*n) l= Δ+l+n := by unfold paramB;ring
  unfold pODE
  rw [ha,hb,hyperOp_zero_iff]
  intro j
  rw [hyper_coeff,hyper_coeff]
  exact coefficient_equation _ _ _ (by unfold paramC;positivity) j

theorem rising_succ_right (x : ℝ) (j : ℕ) : rising x (j+1)=(x+j)*rising x j := by
  simp [rising,Finset.prod_range_succ,mul_comm]

theorem rising_succ_left (x : ℝ) (j : ℕ) : rising x (j+1)=x*rising (x+1) j := by
  rw [rising,Finset.prod_range_succ']
  simp only [rising,Nat.cast_add,Nat.cast_one,Nat.cast_succ,show ∀i:ℝ,x+(i+1)=(x+1)+i by intro i;ring]
  ring

theorem rising_pos {x : ℝ} (hx : 0<x) (j : ℕ) : 0<rising x j :=
  Finset.prod_pos fun i hi => by positivity

theorem coeff_shift (A B C : ℝ) (hC : 0<C) (j : ℕ) :
    GlobalSpectrum.coeff A B C (j+1)*(j+1)=
      (A*B/C)*GlobalSpectrum.coeff (A+1) (B+1) (C+1) j := by
  rw [hyper_coeff_prod,hyper_coeff_prod,rising_succ_left A,rising_succ_left B,
    rising_succ_right (1:ℝ),rising_succ_left C]
  have h1 := (rising_pos zero_lt_one j).ne'
  have hc := (rising_pos (show 0<C+1 by positivity) j).ne'
  have hj : 1+(j:ℝ)≠0 := by positivity
  field_simp [h1,hc,hC.ne',hj];ring

/-- Derivative of the actual normalized polynomial, not an assumed Jacobi identity. -/
theorem derivative_shift (Δ : ℝ) (l n : ℕ) :
    derivative (hyperPoly Δ l (n+1))=
      Polynomial.C (-eigen Δ l (n+1)/α l)*hyperPoly (Δ+1) (l+1) n := by
  ext j
  rw [coeff_derivative,coeff_C_mul,hyper_coeff,hyper_coeff]
  have h := coeff_shift (-((n:ℝ)+1)) (Δ+l+(n+1)) (l+3/2) (by positivity) j
  unfold a eigen α
  push_cast
  rw [h,show -((n:ℝ)+1)+1= -(n:ℝ) by ring,
    show Δ+l+((n:ℝ)+1)+1=Δ+1+((l:ℝ)+1)+n by ring,
    show (l:ℝ)+3/2+1=l+1+3/2 by ring];ring

/-- Flux differentiated under the original Sturm–Liouville equation. -/
theorem flux_derivative (Δ : ℝ) (l n : ℕ) (p : Polynomial ℝ) (hp : pODE Δ l n p)
    {x : ℝ} (hx : 0<x) (h1 : x<1) :
    HasDerivAt (fun y=>leadingWeight Δ l y*(p.derivative.eval y*p.eval y))
      (leadingWeight Δ l x*(p.derivative.eval x)^2-eigen Δ l n*(weight Δ l x*(p.eval x)^2)) x := by
  apply ((leadingWeight_hasDerivAt Δ l hx h1).mul ((p.derivative.hasDerivAt x).mul (p.hasDerivAt x))).congr_deriv
  rw [leadingWeight_eq Δ l hx h1]
  simp only [Pi.mul_apply]
  linear_combination (weight Δ l x*p.eval x)*equation_at Δ l n p hp x

theorem green (Δ : ℝ) (l n : ℕ) (hΔ : 1/2<Δ) (p : Polynomial ℝ) (hp : pODE Δ l n p) :
    (∫ x in (0:ℝ)..1,leadingWeight Δ l x*(p.derivative.eval x)^2)=
       eigen Δ l n*(∫ x in (0:ℝ)..1,weight Δ l x*(p.eval x)^2) := by
  have h1 : 0<Δ-1/2 := by linarith
  have h0 : 0<(l:ℝ)+3/2 := by positivity
  have hc : Continuous (leadingWeight Δ l) :=
    (Real.continuous_rpow_const h0.le).mul
      ((Real.continuous_rpow_const h1.le).comp (continuous_const.sub continuous_id))
  have hf : Continuous (fun y=>leadingWeight Δ l y*(p.derivative.eval y*p.eval y)) :=
    hc.mul (p.derivative.differentiable.continuous.mul p.differentiable.continuous)
  have hi : IntervalIntegrable (fun x=>leadingWeight Δ l x*(p.derivative.eval x)^2) volume 0 1 :=
    (hc.mul (p.derivative.differentiable.continuous.pow 2)).intervalIntegrable _ _
  have hj : IntervalIntegrable (fun x=>weight Δ l x*(p.eval x)^2) volume 0 1 :=
    (weight_integrable Δ l hΔ).mul_continuousOn (p.differentiable.continuous.pow 2).continuousOn
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by norm_num : (0:ℝ)≤1)
    hf.continuousOn (fun x hx => flux_derivative Δ l n p hp hx.1 hx.2) (hi.sub (hj.const_mul _))
  have hz : leadingWeight Δ l 0=0 := by simp [leadingWeight,Real.zero_rpow h0.ne']
  have ho : leadingWeight Δ l 1=0 := by
    unfold leadingWeight
    rw [show (1:ℝ)-1=0 by norm_num,Real.zero_rpow h1.ne',mul_zero]
  rw [hz,ho,zero_mul,zero_mul,sub_self,intervalIntegral.integral_sub hi (hj.const_mul _),
    intervalIntegral.integral_const_mul] at h
  exact sub_eq_zero.mp h

theorem weight_shift (Δ : ℝ) (l : ℕ) (x : ℝ) : leadingWeight Δ l x=weight (Δ+1) (l+1) x := by
  unfold leadingWeight weight
  push_cast
  rw [show (l:ℝ)+1+1/2=l+3/2 by ring,show Δ+1-3/2=Δ-1/2 by ring]

theorem norm_recurrence {Δ : ℝ} (hΔ : 1/2<Δ) (l n : ℕ) :
    JNorm Δ l (n+1)=eigen Δ l (n+1)/(α l)^2*JNorm (Δ+1) (l+1) n := by
  have h := green Δ l (n+1) hΔ _ (hyper_ode Δ l (n+1))
  change _=eigen Δ l (n+1)*JNorm Δ l (n+1) at h
  have hf : (∫ x in (0:ℝ)..1,leadingWeight Δ l x*((hyperPoly Δ l (n+1)).derivative.eval x)^2)=
      (-eigen Δ l (n+1)/α l)^2*JNorm (Δ+1) (l+1) n := by
    unfold JNorm
    rw [←intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro x hx
    dsimp only
    rw [derivative_shift,eval_mul,eval_C,weight_shift]
    ring
  rw [hf] at h
  have he : eigen Δ l (n+1)≠0 := by
    unfold eigen
    have : 0<Δ := by linarith
    positivity
  have ha : α l≠0 := by unfold α;positivity
  apply mul_left_cancel₀ he
  rw [←h];ring


/-- Real beta integral with both endpoints in their convergence range. -/
theorem beta_integral {u v : ℝ} (hu : 0<u) (hv : 0<v) :
    (∫ x in (0:ℝ)..1,x^(u-1)*(1-x)^(v-1))=Real.Gamma u*Real.Gamma v/Real.Gamma (u+v) := by
  apply Complex.ofReal_injective
  have h : ((∫ x in (0:ℝ)..1,x^(u-1)*(1-x)^(v-1):ℝ):ℂ)=Complex.betaIntegral u v := by
    rw [←intervalIntegral.integral_ofReal,Complex.betaIntegral]
    apply intervalIntegral.integral_congr
    intro x hx
    rw [Set.uIcc_of_le (by norm_num : (0:ℝ)≤1)] at hx
    dsimp only
    rw [Complex.ofReal_mul,Complex.ofReal_cpow hx.1,Complex.ofReal_cpow (sub_nonneg.mpr hx.2)]
    push_cast;rfl
  rw [h,Complex.betaIntegral_eq_Gamma_mul_div _ _ (by simpa) (by simpa)]
  simp only [←Complex.ofReal_add,Complex.Gamma_ofReal,Complex.ofReal_div,Complex.ofReal_mul]

theorem norm_zero {Δ : ℝ} (hΔ : 1/2<Δ) (l : ℕ) :
    JNorm Δ l 0=Real.Gamma (α l)*Real.Gamma (β Δ)/Real.Gamma (α l+β Δ) := by
  have hp : hyperPoly Δ l 0=1 := by simp [hyperPoly,truncPoly,coeff_zero]
  unfold JNorm
  simp only [hp,eval_one,one_pow,mul_one]
  have hf : weight Δ l=fun x:ℝ=>x^(α l-1)*(1-x)^(β Δ-1) := by
    funext x;unfold weight α β
    rw [show (l:ℝ)+3/2-1=l+1/2 by ring,show Δ-1/2-1=Δ-3/2 by ring]
  rw [hf,beta_integral (by unfold α;positivity) (by unfold β;linarith)]

/-- Norm solved exactly from the positive radial integral, using the
Beta function and ordinary rising products only. -/
theorem norm_beta {Δ : ℝ} (hΔ : 1/2<Δ) (l n : ℕ) :
    JNorm Δ l n=n.factorial*rising (Δ+l+n) n/(rising (α l) n)^2*
      (Real.Gamma (α l+n)*Real.Gamma (β Δ+n)/Real.Gamma ((α l+n)+(β Δ+n))) := by
  induction n generalizing Δ l with
  | zero => simpa [rising] using norm_zero hΔ l
  | succ n ih =>
    rw [norm_recurrence hΔ,ih (by linarith),rising_succ_left,rising_succ_left,Nat.factorial_succ]
    have ha : 0<α l := by unfold α;positivity
    have hr : rising (α l+1) n≠0 := (rising_pos (by positivity) _).ne'
    have hf : α (l+1)=α l+1 := by unfold α;push_cast;ring
    have hg : β (Δ+1)=β Δ+1 := by unfold β;ring
    rw [hf,hg];unfold eigen
    push_cast
    rw [show (α l+1)+(n:ℝ)=α l+(n+1) by ring,show (β Δ+1)+(n:ℝ)=β Δ+(n+1) by ring,
      show Δ+1+((l:ℝ)+1)+n=(Δ+l+((n:ℝ)+1))+1 by ring]
    ring

theorem rising_gamma {x : ℝ} (hx : 0<x) (n : ℕ) :
    rising x n=Real.Gamma (x+n)/Real.Gamma x := by
  induction n with
  | zero => simp [rising,(Real.Gamma_pos_of_pos hx).ne']
  | succ n ih =>
    rw [rising_succ_right,ih,Nat.cast_succ,←add_assoc,Real.Gamma_add_one (by positivity : x+(n:ℝ)≠0)]
    ring

/-- Classical Jacobi norm with P_n(0)=1, including endpoint weights,
derived from the project's own Sturm–Liouville equation. -/
theorem norm_gamma {Δ : ℝ} (hΔ : 1/2<Δ) (l n : ℕ) :
    JNorm Δ l n=n.factorial*(Real.Gamma (α l))^2*Real.Gamma (β Δ+n)/
      ((Δ+freq l n)*Real.Gamma (α l+n)*Real.Gamma (Δ+l+n)) := by
  have hd : 0<Δ := by linarith
  have ha : 0<α l := by unfold α;positivity
  have hq : 0<Δ+l+n := by positivity
  have he : 0<Δ+freq l n := by positivity
  have hs : Δ+l+n+n=Δ+freq l n := by unfold freq;push_cast;ring
  have ht : α l+n+(β Δ+n)=(Δ+freq l n)+1 := by unfold α β freq;push_cast;ring
  rw [norm_beta hΔ,rising_gamma hq,rising_gamma ha,hs,ht,Real.Gamma_add_one he.ne']
  have hn : 0<α l+n := by positivity
  field_simp [(Real.Gamma_pos_of_pos hn).ne',(Real.Gamma_pos_of_pos hq).ne',
    (Real.Gamma_pos_of_pos ha).ne',(Real.Gamma_pos_of_pos he).ne',he.ne'] <;> ring

#print axioms norm_gamma

#print axioms norm_recurrence
end
end AdS4CFT3.JacobiNorm

