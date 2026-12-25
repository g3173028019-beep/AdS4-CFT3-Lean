import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

/-!
# Exact zero-balanced scalar hypergeometric coefficient recurrence

For the unit-horizon hyperbolic vacuum with BF mass -9/4,
x=1-r⁻² and φ=x^(z/2) r^(-3/2) F(x). The scalar Gauss equation has
c=z+1, ab=((z+1)^2+λ-1/4)/4 and a+b=c. Its real recurrence is
  (n+1)(n+c) a_(n+1)=(n²+cn+ab) a_n.
For positive λ and real z≥0 the latter multiplier is positive,
including conjugate Gauss parameters. The zero-balanced asymptotic
coefficient K=lim n a_n is finite and strictly positive; no Gamma
formula or assumed BF source is used in this coefficient proof.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.BF.ZeroBalanced
open Set Filter Real
open scoped Topology

def cpar (z : ℝ):=z+1
def productPar (lam z : ℝ):=((z+1)^2+lam-1/4)/4

def weighted (c q : ℝ):ℕ→ℝ
  | 0=>q/c
  | n+1=>weighted c q n*(1+q/((n+1:ℕ)*( (n+1:ℕ)+c)))

def coeff (c q : ℝ):ℕ→ℝ
  | 0=>1
  | n+1=>weighted c q n/(n+1:ℕ)

theorem physical_params {lam z : ℝ} (lp : 0<lam) (zp : 0≤z):
    1≤cpar z ∧ 0<productPar lam z:=by
  dsimp [cpar,productPar];constructor <;> nlinarith

theorem weighted_positive {c q : ℝ} (cp : 0<c) (qp : 0<q) :
    ∀n,0<weighted c q n:=by
  intro n;induction n with
  | zero=>exact div_pos qp cp
  | succ n ih=>
    rw [weighted];exact mul_pos ih (add_pos_of_pos_of_nonneg (by norm_num) (div_nonneg qp.le (by positivity)))

theorem weighted_step {c q : ℝ} (cp : 0<c) (qp : 0<q) (n : ℕ):
    weighted c q (n+1)-weighted c q n=weighted c q n*q/((n+1:ℕ)*((n+1:ℕ)+c)):=by
  rw [weighted];ring

theorem weighted_monotone {c q : ℝ} (cp : 0<c) (qp : 0<q): Monotone (weighted c q):=by
  apply monotone_nat_of_le_succ;intro n
  have e:=weighted_step cp qp n
  have p:0≤weighted c q n*q/((n+1:ℕ)*((n+1:ℕ)+c)):=div_nonneg
    (mul_nonneg (weighted_positive cp qp n).le qp.le) (by positivity)
  linarith

theorem telescope (n : ℕ):
    1/((n+1:ℕ):ℝ)-1/((n+2:ℕ):ℝ)=1/(((n+1:ℕ):ℝ)*((n+2:ℕ):ℝ)):=by
  push_cast;field_simp <;> ring

theorem factor_bound {c q : ℝ} (cp : 1≤c) (qp : 0<q) (n : ℕ) :
    q/((n+1:ℕ)*((n+1:ℕ)+c))≤q/((n+1:ℕ)*((n+2:ℕ):ℝ)):=by
  have x:0<((n+1:ℕ):ℝ):=by positivity
  apply div_le_div_of_nonneg_left qp.le (by positivity)
  apply mul_le_mul_of_nonneg_left _ x.le
  push_cast;linarith

theorem bounded_weighted {c q : ℝ} (cp : 1≤c) (qp : 0<q):
    ∀n,weighted c q n≤(q/c)*exp (q*(1-1/((n+1:ℕ):ℝ))) :=by
  have cpos:0<c:=by linarith
  intro n;induction n with
  | zero=>simp [weighted]
  | succ n ih=>
    have bound:=factor_bound cp qp n
    have exponent: q*(1-1/((n+1:ℕ):ℝ))+q/(((n+1:ℕ):ℝ)*((n+2:ℕ):ℝ))=
        q*(1-1/(((n+1)+1:ℕ):ℝ)):=by
      push_cast;field_simp <;> ring
    have next:1+q/((n+1:ℕ)*((n+1:ℕ)+c))≤exp (q/(((n+1:ℕ):ℝ)*((n+2:ℕ):ℝ))):=by
      have e:=Real.add_one_le_exp (q/(((n+1:ℕ):ℝ)*((n+2:ℕ):ℝ)))
      linarith
    have fact:0≤1+q/((n+1:ℕ)*((n+1:ℕ)+c)):=by positivity
    have pos:0≤q/c*exp (q*(1-1/((n+1:ℕ):ℝ))):=by positivity
    have e:=mul_le_mul ih next fact pos
    rw [mul_assoc,←exp_add,exponent] at e
    exact e

theorem weighted_bdd {c q : ℝ} (cp : 1≤c) (qp : 0<q):BddAbove (range (weighted c q)):=by
  refine ⟨(q/c)*exp q,?_⟩;rintro _ ⟨n,rfl⟩
  apply (bounded_weighted cp qp n).trans
  apply mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) (div_nonneg qp.le (by linarith : 0≤c))
  exact mul_le_of_le_one_right qp.le (sub_le_self _ (by positivity))

def logCoefficient (c q : ℝ):=⨆n : ℕ,weighted c q n

theorem weighted_limit {c q : ℝ} (cp : 1≤c) (qp : 0<q):
    Tendsto (weighted c q) atTop (𝓝 (logCoefficient c q)):=
  tendsto_atTop_ciSup (weighted_monotone (by linarith : 0<c) qp) (weighted_bdd cp qp)

theorem coefficient_bound {c q : ℝ} (cp : 1≤c) (qp : 0<q) (n : ℕ):
    weighted c q n≤logCoefficient c q:=le_ciSup (weighted_bdd cp qp) n

theorem logCoefficient_positive {c q : ℝ} (cp : 1≤c) (qp : 0<q):
    0<logCoefficient c q:=(weighted_positive (by linarith : 0<c) qp 0).trans_le (coefficient_bound cp qp 0)

theorem tail_step_bound {c q : ℝ} (cp : 1≤c) (qp : 0<q) (n : ℕ):
    weighted c q (n+1)-weighted c q n≤logCoefficient c q*q*
      (1/((n+1:ℕ):ℝ)-1/((n+2:ℕ):ℝ)):=by
  rw [weighted_step (by linarith : 0<c) qp,telescope]
  rw [mul_div_assoc]
  calc weighted c q n*(q/((n+1:ℕ)*((n+1:ℕ)+c))) ≤ weighted c q n*(q/(((n+1:ℕ):ℝ)*((n+2:ℕ):ℝ))) :=
      mul_le_mul_of_nonneg_left (factor_bound cp qp n) (weighted_positive (by linarith : 0<c) qp n).le
    _≤logCoefficient c q*q*(1/(((n+1:ℕ):ℝ)*((n+2:ℕ):ℝ))):=by
      rw [div_eq_mul_inv,←mul_assoc,one_div]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (coefficient_bound cp qp n) qp.le) (by positivity)

theorem finite_tail_bound {c q : ℝ} (cp : 1≤c) (qp : 0<q) {n m : ℕ} (nm : n≤m):
    weighted c q m-weighted c q n≤logCoefficient c q*q*(1/((n+1:ℕ):ℝ)-1/((m+1:ℕ):ℝ)):=by
  induction m,nm using Nat.le_induction with
  | base=>simp
  | succ m hm ih=>
    have t:=tail_step_bound cp qp m
    push_cast at t ih ⊢
    ring_nf at t ih ⊢
    linarith

theorem sharp_tail_bound {c q : ℝ} (cp : 1≤c) (qp : 0<q) (n : ℕ):
    0≤logCoefficient c q-weighted c q n ∧
      logCoefficient c q-weighted c q n≤logCoefficient c q*q/((n+1:ℕ):ℝ):=by
  refine ⟨sub_nonneg.mpr (coefficient_bound cp qp n),?_⟩
  have A: Tendsto (fun m=>weighted c q m-weighted c q n) atTop (𝓝 (logCoefficient c q-weighted c q n)):=
    (weighted_limit cp qp).sub_const _
  have e:∀ᶠ m in atTop,weighted c q m-weighted c q n≤logCoefficient c q*q/((n+1:ℕ):ℝ):=
    (eventually_ge_atTop n).mono (fun m h=>by
      have k:=finite_tail_bound cp qp h
      have s:0≤logCoefficient c q*q*(1/((m+1:ℕ):ℝ)):=mul_nonneg (mul_nonneg (logCoefficient_positive cp qp).le qp.le) (by positivity)
      rw [mul_sub,mul_one_div] at k
      linarith)
  exact le_of_tendsto A e

theorem coefficient_recurrence {c q : ℝ} (cp : 1≤c) (n : ℕ):
    ((n:ℝ)+1)*((n:ℝ)+c)*coeff c q (n+1)=((n:ℝ)^2+c*n+q)*coeff c q n:=by
  have cn:c≠0:=by linarith
  cases n with
  | zero=>simp [coeff,weighted];field_simp [cn] <;> ring
  | succ n=>
    dsimp [coeff,weighted];push_cast
    field_simp <;> ring

#print axioms physical_params
#print axioms weighted_limit
#print axioms sharp_tail_bound
#print axioms coefficient_recurrence
end AdS4CFT3.Scalar.Thermal.BF.ZeroBalanced
