import AdS4CFT3.MellinKOneEulerResolvent
/-!
# Derive every finite subtraction needed by the odd k=1 inversion

Half-integer Stieltjes moments are not individually absolutely
convergent before the low monomials vanish. Show their vanishing
using the endpoints of the actual Rodrigues numerator. The physical
Euler block therefore satisfies the kernel gate at every integral
spin, not just at the three published example spins.
-/
namespace AdS4CFT3.MellinKOneEulerOrthogonality
open Real MeasureTheory Set Polynomial Finset
open MellinOddKKHalfResolvent (unit mono)
open MellinOddKKHalfSpinProjection (EulerKernel leg)
open MellinKOneEulerResolvent (seed jet polynomial legendre next euler resolvent unit_integrable)
noncomputable section

def test (p:ℝ[X]) (m:ℕ) := ∫t,p.eval t*t^m ∂unit

theorem derivative_test (p:ℝ[X]) (m:ℕ) (zero:p.eval 0=0) (one:p.eval 1=0):
    test p.derivative m= -(m:ℝ)*test p (m-1):=by
  let f(t:ℝ):=p.eval t*t^m
  have deriv (t:ℝ):HasDerivAt f
      (p.derivative.eval t*t^m+(m:ℝ)*(p.eval t*t^(m-1))) t:=by
    have D:=(p.hasDerivAt t).mul (hasDerivAt_pow m t)
    convert! D using 1
    ring
  have integr (p:ℝ[X]) (q:ℕ):Integrable (fun t=>p.eval t*t^q) unit:=
    unit_integrable (by fun_prop)
  have E:=intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one
    (f:=f) (by unfold f;fun_prop) (fun t _=>deriv t)
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).2
      ((integr p.derivative m).add ((integr p (m-1)).const_mul _)))
  rw [intervalIntegral.integral_of_le zero_le_one,integral_Ioc_eq_integral_Ioo] at E
  change (∫t,p.derivative.eval t*t^m+(m:ℝ)*(p.eval t*t^(m-1)) ∂unit)=f 1-f 0 at E
  rw [integral_add (integr p.derivative _) ((integr p _).const_mul _),integral_const_mul] at E
  simp only [f,one,zero,zero_mul,sub_self] at E
  unfold test
  linear_combination E

theorem vanishing (n i m:ℕ) (hi : i ≤ n) (hm : m < i) :
    test (jet n i) m=0:=by
  induction i generalizing m with
  | zero=>omega
  | succ i ih=>
    have boundary:=MellinKOneEulerResolvent.endpoints n i (by omega)
    have step:=derivative_test (jet n i) m boundary.1 boundary.2
    rw [next] at step
    rw [step]
    cases m with
    | zero=>simp
    | succ m=>simp only [Nat.add_sub_cancel];rw [ih m (by omega) (by omega)];simp

theorem orthogonal (n m:ℕ) (lt:m<n):
    ∫t,legendre n t*t^m ∂unit=0:=by
  have R:=vanishing n n m le_rfl lt
  rw [MellinKOneEulerResolvent.rodrigues] at R
  unfold test at R
  have rewrite:(fun t=>(↑n.factorial*polynomial n:ℝ[X]).eval t*t^m)=
      fun t=>(n.factorial:ℝ)*(legendre n t*t^m):=by
    funext t
    simp [MellinKOneEulerResolvent.eval_poly,mul_assoc]
  rw [rewrite,integral_const_mul,mul_eq_zero] at R
  exact R.resolve_left (by positivity)

@[fun_prop] theorem legendre_cont (n:ℕ):Continuous (legendre n):=by
  unfold legendre;fun_prop

theorem move_power (n m:ℕ) (less:m<n) {x:ℝ} (hx:0<x):
    x*resolvent n m x+resolvent n (m+1) x=0:=by
  have side:∀t∈Set.Icc (0:ℝ) 1,x+t≠0:=fun t ht=>by linarith [ht.1]
  have int (a:ℕ):Integrable (fun t=>legendre n t*t^a/(x+t)) unit:=
    unit_integrable (by fun_prop (disch:=exact side))
  unfold MellinKOneEulerResolvent.resolvent
  rw [←integral_const_mul,←integral_add ((int m).const_mul x) (int _),←orthogonal n m less]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  have pos:0<t:=ht.1
  rw [pow_succ]
  field_simp [show x+t≠0 by positivity] <;> ring

theorem shifted (n m:ℕ) (le:m≤n) {x:ℝ} (hx:0<x):
    x^m*euler n x=(-1:ℝ)^m*resolvent n m x:=by
  rw [MellinKOneEulerResolvent.physical n hx]
  induction m with
  | zero=>simp
  | succ m ih=>
    rw [pow_succ,pow_succ,show x^m*x*resolvent n 0 x=x*(x^m*resolvent n 0 x) by ring,ih (by omega)]
    linear_combination (-1:ℝ)^m*move_power n m (by omega) hx

theorem expand (n m:ℕ) {x:ℝ} (hx:0<x):
    resolvent n m x=∑k∈Finset.range (n+1),(leg n k:ℝ)*mono (k+m) x:=by
  have int (a:ℕ):Integrable (fun t:ℝ=>t^a/(x+t)) unit:=
    unit_integrable (by fun_prop (disch:=intro t ht;linarith [ht.1]))
  have point (t:ℝ):legendre n t*t^m/(x+t)=
      ∑k∈Finset.range (n+1),(leg n k:ℝ)*(t^(k+m)/(x+t)):=by
    simp only [legendre,sum_mul,sum_div,pow_add]
    apply sum_congr rfl
    intro k _
    ring
  unfold MellinKOneEulerResolvent.resolvent mono
  simp_rw [point]
  rw [integral_finsetSum _ (fun k _ =>(int (k+m)).const_mul _)]
  simp only [integral_const_mul]

theorem actual_kernel (n:ℕ):EulerKernel n (euler n):=by
  intro m hm x hx
  rw [shifted n m hm hx,expand n m hx]

/-- For a standard Euler block and a true square-root polynomial cut,
there are no unproved Mellin kernel identities left. -/
theorem odd_transform {d n:ℕ} (q:Fin d→ℚ) (reg:d≤n) (N:ℝ):
    (N/π^2)*∫x,euler n x*(9*π*(sqrt x*MellinOddKKHalfSpinProjection.polynomial q x))
      ∂MellinOddKKHalfResolvent.ray=6*N*(MellinOddKKHalfSpinProjection.shadow n q:ℝ):=
  MellinOddKKHalfSpinProjection.normalized q reg (actual_kernel n) N
#print axioms actual_kernel
#print axioms odd_transform
end
end AdS4CFT3.MellinKOneEulerOrthogonality
