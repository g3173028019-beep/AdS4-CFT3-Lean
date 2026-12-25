import AdS4CFT3.D4FluxAllSpinOrbifoldTrace
import AdS4CFT3.D4FluxAllSpinPolarizationNumerator

/-! # Angular chemical potential for all propagating supergravity polarizations

Evaluating at arbitrary positive rational z>1 avoids singular intermediate
divisions; equality for such z determines the finite Laurent character.
The normalized D₄-axis Weyl polynomial, not an unvalidated SU(4) branching
lookup per spin, is connected to the explicit circle probe on each of the
fifteen physical fields. The complete fixed-level result keeps the charge
fugacity: both bosonic and fermionic traces are the scalar harmonic character
times 32(z²+2+z⁻²). This is at fixed spherical harmonic level, not fixed
AdS energy; different spins in the short multiplet do have different energies. -/
noncomputable section
namespace AdS4CFT3.D4FluxAllSpinRefinedPolarizations
open D4FluxElevenDimensionalKKFields (Label Family table allowed primary fermion helicities chargeBound)
open D4FluxSpinEightAxialWeyl (character numerator denominator exponents minor vandermonde)
open D4FluxAxialCharacterDivision (Dominant)
open D4FluxAllSpinPolarizationNumerator (offsets cofactor response physical shifted)
def cosine (z:ℚ) (q:ℤ):ℚ:=z^q+z^(-q)
def measure (z:ℚ):ℚ:=z^6/(1-z^2)^6
def value (z:ℚ) (w:Label):ℚ:=z^(-chargeBound w)*(character w).eval z
def raw (z:ℚ) (w:Label):ℚ:=∑i:Fin 4,minor (exponents w) i/768*cosine z (exponents w i)
theorem numerator_value (w:Label) (H:Dominant w) (z:ℚ) (Z:z≠0):
    (numerator w).eval z=z^(exponents w 0)*raw z w := by
  rw [numerator,Polynomial.eval_finsetSum,raw,Finset.mul_sum]
  apply Finset.sum_congr rfl;intro i _
  have E:=D4FluxAxialCharacterDivision.paired w H i
  have pos:0≤exponents w 0+exponents w i:=by omega
  have neg:0≤exponents w 0-exponents w i:=by omega
  simp only [Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_add,Polynomial.eval_pow,Polynomial.eval_X,cosine]
  rw [←zpow_natCast,Int.toNat_of_nonneg pos,←zpow_natCast,Int.toNat_of_nonneg neg,zpow_add₀ Z,zpow_sub₀ Z];rw [zpow_neg];ring
theorem normalized (w:Label) (H:Dominant w) (z:ℚ) (Z:1<z):value z w=measure z*raw z w := by
  have Z₀:z≠0:=by linarith
  have N:1-z^2≠0:=by nlinarith [sq_nonneg (z-1)]
  have E:=congrArg (Polynomial.eval z) (D4FluxAxialCharacterDivision.isCharacter w H)
  change ((character w)*denominator).eval z=(numerator w).eval z at E
  rw [Polynomial.eval_mul,numerator_value w H z Z₀] at E
  have D:denominator.eval z=(1-z^2)^6:=by simp [denominator]
  rw [D] at E;change _=z^(chargeBound w+6)*_ at E
  rw [zpow_add₀ Z₀] at E
  have U:(character w).eval z=z^(chargeBound w)*z^6*raw z w/(1-z^2)^6:=by
    apply (eq_div_iff (pow_ne_zero _ N)).2;exact E
  rw [value,U,measure,zpow_neg];field_simp [zpow_ne_zero _ Z₀];ring
theorem axes (n:ℕ) (s:Family) (i:Fin 4):exponents (primary n s) i=(n:ℤ)+offsets s i:=by
  fin_cases i <;>simp [exponents,offsets,primary,chargeBound,Matrix.cons_val_succ] <;>ring
theorem residual (n:ℕ) (a b c:ℤ):
    vandermonde ((n:ℚ)+a) ((n:ℚ)+b) ((n:ℚ)+c)/768=cofactor n a b c := by unfold vandermonde cofactor;ring
theorem packet (z:ℚ) (n:ℕ) (s:Family):raw z (primary n s)=response n s (fun d=>cosine z (n+d)) := by
  simp only [raw,Fin.sum_univ_four,minor,response,Matrix.cons_val_zero,Matrix.cons_val_succ,Matrix.cons_val_fin_one,axes]
  push_cast
  simp only [←neg_div,residual];ring
def onShell (n:ℕ) (f:Bool) (z:ℚ):ℚ:=∑j:Fin 15,if allowed n (table j) ∧fermion (table j)=f
  then (helicities n (table j):ℚ)*value z (primary n (table j)) else 0
theorem all_numerators (n:ℕ) (f:Bool) (z:ℚ) (Z:1<z):
    onShell n f z=measure z*physical n f (fun d=>cosine z (n+d)) := by
  rw [onShell,physical,Finset.mul_sum];apply Finset.sum_congr rfl;intro i _
  split_ifs with A
  · rw [normalized _ (D4FluxAllSpinOrbifoldTrace.field_dominance n i A.1) z Z,packet];ring
  · ring
theorem symmetric (n:ℕ) (z:ℚ) (d:ℤ):cosine z ((n:ℤ)+(-2*n-d))=cosine z ((n:ℤ)+d):=by
  rw [show (n:ℤ)+(-2*n-d)= -(n+d) by ring];simp [cosine,add_comm]
theorem shift (z:ℚ) (Z:z≠0) (n:ℕ) (d:ℤ):
    shifted (fun a=>cosine z (n+a)) d=32*(z^2+2+(z^2)⁻¹)*cosine z (n+d) := by
  unfold shifted cosine
  simp only [show (n:ℤ)+(d-2)=(n+d)-2 by ring,show (n:ℤ)+(d+2)=(n+d)+2 by ring,
    neg_sub,neg_add_rev,zpow_add₀ Z,zpow_sub₀ Z,zpow_neg,zpow_ofNat]
  field_simp [zpow_ne_zero _ Z];ring
theorem linear (n:ℚ) (s:Family) (c:ℚ) (F:ℤ→ℚ):
    response n s (fun d=>c*F d)=c*response n s F:=by unfold response;ring
theorem complete (n:ℕ) (f:Bool) (z:ℚ) (Z:1<z):
    onShell n f z=32*(z^2+2+(z^2)⁻¹)*value z (primary n (table 0)) := by
  have H:Dominant (primary n (table 0)):=D4FluxAllSpinOrbifoldTrace.field_dominance n 0 (Nat.zero_le _)
  have Z₀:z≠0:=by linarith
  rw [all_numerators n f z Z,D4FluxAllSpinPolarizationNumerator.complete n f _ (symmetric n z),
    normalized _ H z Z,packet]
  have S:shifted (fun a=>cosine z ((n:ℤ)+a))=fun d=>32*(z^2+2+(z^2)⁻¹)*cosine z (n+d):=funext (shift z Z₀ n)
  rw [S,linear];ring
end AdS4CFT3.D4FluxAllSpinRefinedPolarizations
#print axioms AdS4CFT3.D4FluxAllSpinRefinedPolarizations.complete
