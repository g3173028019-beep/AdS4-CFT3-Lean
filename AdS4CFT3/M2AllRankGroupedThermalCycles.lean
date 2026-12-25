import AdS4CFT3.M2AllRankExtremalQuadraticGenerator
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.Algebra.BigOperators.NatAntidiagonal
/-! # Exact Newton recursion for all grouped quadratic local correlators
Each cycle of j alternating null-polarized operators contributes exactly
the Cartan trace S_j = Σ_ab sech^(2j)((x_a−x_b)/2). Logarithmically
differentiating the **true, normalized formal Gaussian** yields every
coefficient using only these physical cycle powers. The proof works
inside ℝ[[X]] rather than assigning an analytic logarithm or square
root. This exposes which connected diagrams survive large rank. -/
noncomputable section
open scoped Classical PowerSeries
namespace AdS4CFT3.M2AllRankOrdered
open Finset PowerSeries Oscillatory

def cycleResolvent (z:ℝ):WickSeries:=PowerSeries.mk fun j=>z^(j+1)
def thermalCycle {N:ℕ}(x:Vec N)(r:ℕ):ℝ:=∑p:Block N,(thermalSquare x p)^r

theorem formal_resolvent (z:ℝ):cycleResolvent z*linkDen z=PowerSeries.C z:=by
  unfold linkDen
  rw [mul_sub,mul_one,←mul_assoc]
  ext j
  cases j with
  | zero=>simp [cycleResolvent,coeff_zero_mul_X]
  | succ j=>rw [map_sub,coeff_succ_mul_X,coeff_mul_C,coeff_C,if_neg (by omega),cycleResolvent,coeff_mk,coeff_mk,pow_succ _ (j+1)];ring

theorem half_link_logarithmic_ode (z:ℝ):
    2*PowerSeries.derivative (halfLink z)=halfLink z*cycleResolvent z:=by
  let h:=halfLink z
  let l:=linkDen z
  let r:=cycleResolvent z
  have e:h^2*l=1:=inverse_square_root_link z
  have q:r*l=PowerSeries.C z:=formal_resolvent z
  have nh:h≠0:=by rintro H;rw [H,zero_pow (by decide:2≠0),zero_mul] at e;exact zero_ne_one e
  have nl:l≠0:=by rintro H;rw [H,mul_zero] at e;exact zero_ne_one e
  have dl:PowerSeries.derivative l= -PowerSeries.C z:=by simp [l,linkDen,PowerSeries.derivative_C_mul_X]
  have d:=congrArg (fun f:WickSeries=>PowerSeries.derivative f) e
  simp only [Derivation.leibniz,smul_eq_mul,PowerSeries.derivative_pow,show 2-1=1 by decide,pow_one,dl,PowerSeries.derivative_one,Nat.cast_ofNat] at d
  change 2*PowerSeries.derivative h=h*r
  apply (mul_left_inj' (mul_ne_zero nh nl)).mp
  calc (2*PowerSeries.derivative h)*(h*l)=h^2*PowerSeries.C z:=by linear_combination d
       _=(h*r)*(h*l):=by rw [←q];ring

theorem finite_thermal_loop_ode {I:Type*}(A:Finset I)(h:I→ℝ):
    2*PowerSeries.derivative (∏i∈A,halfLink (h i))=
      (∑i∈A,cycleResolvent (h i))*(∏i∈A,halfLink (h i)):=by
  induction A using Finset.induction_on with
  | empty=>simp [PowerSeries.derivative_one]
  | insert i A ni ih=>
    simp only [prod_insert ni,sum_insert ni,Derivation.leibniz,smul_eq_mul]
    linear_combination (∏j∈A,halfLink (h j))*half_link_logarithmic_ode (h i)+(halfLink (h i))*ih

theorem literal_thermal_cycle_recursion {N:ℕ}(x:Vec N)(m:ℕ):
    2*((m:ℝ)+1)*coeff (m+1) (extremalSeries x)=
      ∑j∈range (m+1),thermalCycle x (j+1)*coeff (m-j) (extremalSeries x):=by
  have e:=congrArg (coeff m) (finite_thermal_loop_ode univ (thermalSquare x))
  change coeff m (2*PowerSeries.derivative (extremalSeries x))=coeff m ((∑p:Block N,cycleResolvent (thermalSquare x p))*extremalSeries x) at e
  rw [coeff_ofNat_mul,coeff_derivative,coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b=>coeff a (∑p:Block N,cycleResolvent (thermalSquare x p))*coeff b (extremalSeries x))] at e
  simp only [map_sum,cycleResolvent,coeff_mk] at e
  unfold thermalCycle;linear_combination e

theorem power_trace_le_first {N:ℕ}(x:Vec N)(j:ℕ):
    0≤thermalCycle x (j+1) ∧ thermalCycle x (j+1)≤thermalCycle x 1:=by
  have b(p:Block N):0≤thermalSquare x p ∧ thermalSquare x p≤1:=by
    exact ⟨sq_nonneg _,pow_le_one₀ (M2FIRankTwo.sech_pos _).le (M2FIRankTwo.sech_at_most_one _)⟩
  constructor
  · exact sum_nonneg (fun p _=>pow_nonneg (b p).1 _)
  · apply sum_le_sum;intro p _
    rw [pow_succ,pow_one]
    exact mul_le_of_le_one_left (b p).1 (pow_le_one₀ (b p).1 (b p).2)

theorem physical_first_cycle {N:ℕ}(x:Vec N):thermalCycle x 1=2*quadraticWick x:=by
  simp only [thermalCycle,pow_one,thermalSquare,quadratic_integrand,pairGap];ring

theorem nonnegative_whole_grouped_source {N:ℕ}(x:Vec N)(m:ℕ):0≤coeff m (extremalSeries x):=by
  induction m using Nat.strong_induction_on with
  | ind m ih=>
    cases m with
    | zero=>rw [coeff_zero_eq_constantCoeff_apply,vacuum_normalized_series];norm_num
    | succ n=>
      have e:=literal_thermal_cycle_recursion x n
      have h:0≤∑j∈range (n+1),thermalCycle x (j+1)*coeff (n-j) (extremalSeries x):=sum_nonneg
        (fun j _=>mul_nonneg (power_trace_le_first x j).1 (ih (n-j) (by omega)))
      have pos:0<(2*((n:ℝ)+1)):=by positivity
      exact (nonneg_of_mul_nonneg_right (e.symm ▸ h) pos)

#print axioms half_link_logarithmic_ode
#print axioms literal_thermal_cycle_recursion
end AdS4CFT3.M2AllRankOrdered
