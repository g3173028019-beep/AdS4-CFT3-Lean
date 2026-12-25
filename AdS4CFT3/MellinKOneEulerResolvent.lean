import AdS4CFT3.MellinOddKKHalfSpinProjection
import Mathlib.RingTheory.Polynomial.ShiftedLegendre
import Mathlib.Analysis.Calculus.Deriv.Polynomial
/-!
# Identify the physical k=1 lightcone kernel without a legacy build

The crossed protected, mixed semishort and anomalous spectra all use
the same SL₂ Euler kernel. Its defining integral is positive in the
physical domain; it is not defined by the signed Legendre sum used for
its evaluation. Establish their equality in a small independently
buildable module so the physical odd-twist inversion has no source-
resummation hypothesis in its mathematical kernel.
-/
namespace AdS4CFT3.MellinKOneEulerResolvent
open Real MeasureTheory Set Polynomial Finset
open MellinOddKKHalfResolvent (unit)
open MellinOddKKHalfSpinProjection (leg)
noncomputable section

def seed (n:ℕ) : ℝ[X] := X^n*(1-X)^n
def jet (n i:ℕ) : ℝ[X] := derivative^[i] (seed n)
def polynomial (n:ℕ) : ℝ[X] := (shiftedLegendre n).map (Int.castRingHom ℝ)
def legendre (n:ℕ) (t:ℝ) : ℝ := ∑ k∈range (n+1),(leg n k:ℝ)*t^k
def euler (n:ℕ) (x:ℝ) : ℝ := ∫t,t^n*(1-t)^n/(x+t)^(n+1) ∂unit
def resolvent (n m:ℕ) (x:ℝ) : ℝ := ∫t,legendre n t*t^m/(x+t) ∂unit

theorem eval_poly (n:ℕ) (t:ℝ) : (polynomial n).eval t=legendre n t := by
  simp only [polynomial,shiftedLegendre,Polynomial.map_sum,Polynomial.map_mul,
    Polynomial.map_C,Polynomial.map_pow,Polynomial.map_X,eval_finsetSum,
    eval_mul,eval_pow,eval_X,eval_C,legendre,leg]
  push_cast
  simp

theorem endpoints (n i:ℕ) (hi:i<n) : (jet n i).eval 0=0 ∧ (jet n i).eval 1=0 := by
  have h0:X^n ∣ seed n:=⟨(1-X)^n,rfl⟩
  have h1:(1-X)^n ∣ seed n:=⟨X^n,mul_comm _ _⟩
  obtain ⟨f,ef⟩:=pow_sub_dvd_iterate_derivative_of_pow_dvd i h0
  obtain ⟨g,eg⟩:=pow_sub_dvd_iterate_derivative_of_pow_dvd i h1
  have h:n-i≠0:=by omega
  constructor
  · simp only [jet,ef,eval_mul,eval_pow,eval_X,zero_pow h,zero_mul]
  · simp only [jet,eg,eval_mul,eval_pow,eval_sub,eval_one,eval_X,sub_self,zero_pow h,zero_mul]

theorem rodrigues (n:ℕ) : jet n n=(n.factorial:ℝ[X])*polynomial n := by
  have E:=congrArg (fun p:ℤ[X]=>p.map (Int.castRingHom ℝ)) (factorial_mul_shiftedLegendre_eq n)
  simpa only [jet,seed,polynomial,←iterate_derivative_map,Polynomial.map_mul,
    Polynomial.map_pow,Polynomial.map_sub,Polynomial.map_X,Polynomial.map_one,
    Polynomial.map_natCast] using E.symm

theorem next (n i:ℕ) : (jet n i).derivative=jet n (i+1) := by
  simp only [jet,Function.iterate_succ_apply']
theorem unit_integrable {f:ℝ→ℝ} (hf:ContinuousOn f (Set.Icc 0 1)) : Integrable f unit :=
  (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).1 (hf.intervalIntegrable_of_Icc zero_le_one)

def rational (p:ℝ[X]) (m:ℕ) (x:ℝ) := ∫t,p.eval t/(x+t)^m ∂unit

theorem transfer (p:ℝ[X]) (m:ℕ) {x:ℝ} (hx:0<x) (z:p.eval 0=0) (o:p.eval 1=0):
    ((m:ℝ)+1)*rational p (m+2) x=rational p.derivative (m+1) x:=by
  let f(t:ℝ):=p.eval t/(x+t)^(m+1)
  have hd:∀t∈Set.Icc (0:ℝ) 1,x+t≠0:=fun t ht=>by linarith [ht.1]
  have d (t:ℝ) (ht:t∈Set.Icc 0 1) : HasDerivAt f
      (p.derivative.eval t/(x+t)^(m+1)-((m:ℝ)+1)*(p.eval t/(x+t)^(m+2))) t:=by
    have st:0<x+t:=by linarith [ht.1]
    have D:=(p.hasDerivAt t).div (((hasDerivAt_id t).const_add x).pow (m+1))
      (by change (x+t)^(m+1)≠0;positivity)
    convert! D using 1
    simp only [id_eq,Nat.add_one_sub_one,Pi.pow_apply,Pi.add_apply]
    push_cast
    rw [show m+2=(m+1)+1 by omega]
    simp only [pow_succ];field_simp [st.ne'] <;> ring
  have int (p:ℝ[X]) (k:ℕ):Integrable (fun t=>p.eval t/(x+t)^k) unit:=
    unit_integrable (by fun_prop (disch:=intro t ht;exact pow_ne_zero _ (hd t ht)))
  have E:=intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one
    (f:=f) (by unfold f;fun_prop (disch:=intro t ht;exact pow_ne_zero _ (hd t ht)))
    (fun t ht=>d t (Ioo_subset_Icc_self ht))
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).2
      ((int p.derivative (m+1)).sub ((int p (m+2)).const_mul _)))
  rw [intervalIntegral.integral_of_le zero_le_one,integral_Ioc_eq_integral_Ioo] at E
  change (∫t,p.derivative.eval t/(x+t)^(m+1)-((m:ℝ)+1)*(p.eval t/(x+t)^(m+2)) ∂unit)=f 1-f 0 at E
  rw [integral_sub (int p.derivative _) ((int p _).const_mul _),integral_const_mul] at E
  dsimp [f] at E
  rw [o,z,zero_div,zero_div,sub_self] at E
  unfold rational
  linear_combination -E

theorem iterated (n i m:ℕ) (total:i+m=n) {x:ℝ} (hx:0<x):
    (m.factorial:ℝ)*rational (jet n i) (m+1) x=rational (jet n n) 1 x:=by
  induction m generalizing i with
  | zero=>simp_all
  | succ m ih=>
    have edge:=endpoints n i (by omega)
    have step:=transfer (jet n i) m hx edge.1 edge.2
    have nextStep:=ih (i+1) (by omega)
    rw [next] at step
    rw [Nat.factorial_succ];push_cast
    linear_combination (m.factorial:ℝ)*step+nextStep

/-- Equality for the standard Euler integral itself. -/
theorem physical (n:ℕ) {x:ℝ} (hx:0<x) : euler n x=resolvent n 0 x:=by
  have H:=iterated n 0 n (by omega) hx
  have start:rational (jet n 0) (n+1) x=euler n x:=by unfold rational jet seed euler;simp
  have stop:rational (jet n n) 1 x=(n.factorial:ℝ)*resolvent n 0 x:=by
    rw [rodrigues]
    unfold rational resolvent
    rw [←integral_const_mul];apply integral_congr_ae
    filter_upwards with t
    simp [eval_poly,div_eq_mul_inv]
    ring
  rw [start,stop] at H
  exact mul_left_cancel₀ (by positivity:(n.factorial:ℝ)≠0) H
#print axioms physical
end
end AdS4CFT3.MellinKOneEulerResolvent
