import AdS4CFT3.D4FluxAllSpinRefinedPolarizations
import Mathlib.Algebra.Polynomial.Roots

/-! # Exact charge multiplicities of the complete round M2 multiplet

Summing actual Weyl characters with their proper on-shell helicity
multiplicities is a fixed-level operation. We identify the resulting
finite polynomial, not merely its value at the identity: charge q of either
statistics is 32 times the sum of scalar-harmonic charges q−2, q, q+2,
with the middle term counted twice. This gives arbitrary winding and
also the endpoint weights, including angular levels 0 and 1. -/
noncomputable section
namespace AdS4CFT3.D4FluxFullKKChargeConvolution
open Polynomial (X C)
open D4FluxElevenDimensionalKKFields (Label table chargeBound primary allowed helicities fermion)
open D4FluxSpinEightAxialWeyl (P character multiplicity)
open D4FluxAllSpinRefinedPolarizations (onShell value)
def high (n:ℕ):ℤ:=n+2
theorem ceiling (n:ℕ) (j:Fin 15):chargeBound (primary n (table j))≤high n := by
  fin_cases j <;>simp [high,chargeBound,primary,table,Matrix.cons_val_succ] <;>omega
theorem scalar_bound (n:ℕ):chargeBound (primary n (table 0))=n := by simp [table,chargeBound,primary]
def shifted (h:ℤ) (w:Label):P:=X^(h-chargeBound w).toNat*character w
def common (n:ℕ) (f:Bool):P:=∑j:Fin 15,if allowed n (table j) ∧fermion (table j)=f
  then C (helicities n (table j):ℚ)*shifted (high n) (primary n (table j)) else 0
def harmonic (n:ℕ):P:=character (primary n (table 0))
theorem eval_shifted (z:ℚ) (Z:z≠0) (h:ℤ) (w:Label) (H:chargeBound w≤h):
    (shifted h w).eval z=z^h*value z w := by
  simp only [shifted,Polynomial.eval_mul,Polynomial.eval_pow,Polynomial.eval_X,value]
  rw [←zpow_natCast,Int.toNat_of_nonneg (sub_nonneg.mpr H),sub_eq_add_neg,zpow_add₀ Z];ring
theorem physical_eval (n:ℕ) (f:Bool) (z:ℚ) (Z:z≠0):(common n f).eval z=z^high n*onShell n f z := by
  rw [common,Polynomial.eval_finsetSum,onShell,Finset.mul_sum]
  apply Finset.sum_congr rfl;intro j _
  split_ifs with H
  · rw [Polynomial.eval_mul,Polynomial.eval_C,eval_shifted z Z _ _ (ceiling n j)];ring
  · simp
theorem physical_polynomial (n:ℕ) (f:Bool):common n f=C 32*((1+X^2)^2)*harmonic n := by
  apply Polynomial.eq_of_infinite_eval_eq
  apply (Set.Ioi_infinite (1:ℚ)).mono;intro z Z
  have Z':1<z:=Z;have P:z≠0:=by linarith
  change (common n f).eval z=_
  rw [physical_eval n f z P,D4FluxAllSpinRefinedPolarizations.complete n f z Z',value,scalar_bound]
  simp only [Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_pow,Polynomial.eval_add,Polynomial.eval_one,Polynomial.eval_X,harmonic]
  rw [high,zpow_add₀ P,zpow_neg,zpow_ofNat]
  field_simp [zpow_ne_zero _ P];ring
/-- Integer-graded coefficient, defined as zero at negative polynomial degree. -/
def weight (p:P) (d:ℤ):ℚ:=if 0≤d then p.coeff d.toNat else 0
theorem shifted_weight (p:P) (s:ℕ) (q:ℤ):weight (X^s*p) q=weight p (q-s) := by
  by_cases H:0≤q
  · rw [weight,if_pos H,Polynomial.coeff_X_pow_mul']
    by_cases J:(s:ℤ)≤q
    · have A:s≤q.toNat:=by omega
      have B:q.toNat-s=(q-s).toNat:=by omega
      simp [weight,A,sub_nonneg.mpr J,B]
    · have A:¬s≤q.toNat:=by omega
      have B:¬0≤q-s:=by omega
      simp [weight,A,B]
  · have B:¬0≤q-s:=by omega
    simp [weight,H,B]
theorem weight_add (p q:P) (s:ℤ):weight (p+q) s=weight p s+weight q s := by
  unfold weight;split_ifs <;>simp
theorem weight_scale (a:ℚ) (p:P) (s:ℤ):weight (C a*p) s=a*weight p s := by
  unfold weight;split_ifs <;>simp
theorem weight_sum {ι:Type*} (S:Finset ι) (p:ι→P) (q:ℤ):weight (∑j∈S,p j) q=∑j∈S,weight (p j) q := by
  classical
  induction S using Finset.induction_on with
  | empty=>simp [weight]
  | insert a s H IH=>rw [Finset.sum_insert H,Finset.sum_insert H,weight_add,IH]
def states (n:ℕ) (f:Bool) (q:ℤ):ℚ:=∑j:Fin 15,if allowed n (table j) ∧fermion (table j)=f
  then (helicities n (table j):ℚ)*multiplicity (primary n (table j)) q else 0
theorem actual (n:ℕ) (f:Bool) (q:ℤ):
    weight (common n f) (q+high n)=states n f q := by
  rw [common,weight_sum,states]
  apply Finset.sum_congr rfl;intro j _
  split_ifs with H
  · rw [weight_scale,shifted,shifted_weight]
    have A:=Int.toNat_of_nonneg (sub_nonneg.mpr (ceiling n j))
    rw [A,show q+high n-(high n-chargeBound (primary n (table j)))=q+chargeBound (primary n (table j)) by ring];rfl
  · simp [weight]
def scalar (n:ℕ) (q:ℤ):ℚ:=multiplicity (primary n (table 0)) q
theorem scalar_read (n:ℕ) (q:ℤ):weight (harmonic n) (q+n)=scalar n q:=by
  simp only [harmonic,weight,scalar,multiplicity,scalar_bound]
theorem physical_charges (n:ℕ) (f:Bool) (q:ℤ):
    states n f q=32*(scalar n (q-2)+2*scalar n q+scalar n (q+2)) := by
  rw [←actual,physical_polynomial]
  have P:(C (32:ℚ)*((1+X^2)^2)*harmonic n:P)=
      C 32*(X^4*harmonic n+C 2*(X^2*harmonic n)+harmonic n):=by push_cast;ring
  rw [P,weight_scale,weight_add,weight_add,weight_scale,shifted_weight,shifted_weight]
  simp only [high]
  rw [show q+((n:ℤ)+2)-4=q-2+n by ring,show q+((n:ℤ)+2)-2=q+n by ring,
    show q+((n:ℤ)+2)=q+2+n by ring,scalar_read,scalar_read,scalar_read]
theorem same_charge (n:ℕ) (q:ℤ):states n true q=states n false q:=by rw [physical_charges,physical_charges]
end AdS4CFT3.D4FluxFullKKChargeConvolution
#print axioms AdS4CFT3.D4FluxFullKKChargeConvolution.physical_charges
