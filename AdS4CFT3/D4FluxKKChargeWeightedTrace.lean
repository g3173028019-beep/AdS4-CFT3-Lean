import AdS4CFT3.D4FluxFullKKChargeConvolution
import AdS4CFT3.D4FluxMasslessSupergravityOrbifold

/-! # Complete propagating spectra on the ABJM lens at finite k

Rather than discarding every non-neutral mode, average over the actual
cyclic deck action. The little-group weighted count of all 15 KK families,
for either statistics, reduces to three scalar-harmonic sectors: two
copies of charge zero modulo k and one each of residues +2 and −2.
Those two sectors coincide at k=4 and every sector coincides at k=1,2;
they should not be thrown away even at very high harmonic level. -/
noncomputable section
namespace AdS4CFT3.D4FluxKKChargeWeightedTrace
open Polynomial (X C)
open D4FluxElevenDimensionalKKFields (table allowed primary fermion helicities chargeBound)
open D4FluxSpinEightAxialWeyl (P character)
open D4FluxAllSpinOrbifoldTrace (retained packet field physicalTrace)
open D4FluxFullKKChargeConvolution (high shifted common harmonic)
open D4FluxMasslessSupergravityOrbifold (atom add)
theorem linear (k:ℕ) (p:P) (t:ℤ) (c:ℚ):retained k (C c*p) t=c*retained k p t := by
  induction p using Polynomial.induction_on' with
  | add a b ha hb=>rw [mul_add,add,add,ha,hb,mul_add]
  | monomial n a=>
    rw [←Polynomial.C_mul_X_pow_eq_monomial,←mul_assoc,←map_mul,atom,atom]
    split_ifs <;>simp
theorem translate (k:ℕ) (p:P) (t:ℤ) (s:ℕ):
    retained k (X^s*p) t=retained k p (t-s) := by
  induction p using Polynomial.induction_on' with
  | add a b ha hb=>rw [mul_add,add,add,ha,hb]
  | monomial n a=>
    rw [←Polynomial.C_mul_X_pow_eq_monomial,mul_left_comm,←pow_add,atom,atom,Nat.cast_add]
    congr 1
    rw [show (s:ℤ)+n-t=n-(t-s) by ring]
theorem zero (k:ℕ) (q:ℤ):retained k 0 q=0:=by simp [retained]
theorem finite {ι:Type*} (k:ℕ) (t:ℤ) (S:Finset ι) (p:ι→P):
    retained k (∑i∈S,p i) t=∑i∈S,retained k (p i) t := by
  classical
  induction S using Finset.induction_on with
  | empty=>simp [zero]
  | insert x s H IH=>rw [Finset.sum_insert H,Finset.sum_insert H,add,IH]
def onLens (k n:ℕ) (f:Bool):ℚ:=
  ∑j:Fin 15,if fermion (table j)=f then (helicities n (table j):ℚ)*field k n j else 0
def actualTrace (k n:ℕ) (f:Bool):ℂ:=
  ∑j:Fin 15,if fermion (table j)=f then (helicities n (table j):ℂ)*physicalTrace k n j else 0
theorem compact_trace (k:ℕ) [NeZero k] (n:ℕ) (f:Bool):actualTrace k n f=(onLens k n f:ℂ) := by
  rw [actualTrace,onLens];push_cast;apply Finset.sum_congr rfl;intro i _
  rw [D4FluxAllSpinOrbifoldTrace.all_fields];split_ifs <;>simp
theorem parent_sphere (k n:ℕ) (f:Bool):retained k (common n f) (high n)=onLens k n f := by
  rw [common,finite,onLens];apply Finset.sum_congr rfl;intro j _
  by_cases A:allowed n (table j) <;>by_cases S:fermion (table j)=f <;>simp [A,S,field,zero]
  rw [linear,shifted,translate,Int.toNat_of_nonneg (sub_nonneg.mpr (D4FluxFullKKChargeConvolution.ceiling n j))]
  simp
/-- The integer residue m labels a sector of the scalar-harmonic Hopf charge.
A coefficient indexed by i has charge i−n on the cover. -/
def scalarSector (k n:ℕ) (m:ℤ):ℚ:=retained k (harmonic n) ((n:ℤ)+m)
theorem quotient (k n:ℕ) (f:Bool):
    onLens k n f=32*(scalarSector k n (-2)+2*scalarSector k n 0+scalarSector k n 2) := by
  rw [←parent_sphere,D4FluxFullKKChargeConvolution.physical_polynomial]
  have E:(C (32:ℚ)*(1+X^2)^2*harmonic n:P)=C 32*(X^4*harmonic n+C 2*(X^2*harmonic n)+harmonic n):=by push_cast;ring
  rw [E,linear,add,add,linear,translate,translate]
  unfold high scalarSector
  rw [show (n:ℤ)+2-4=(n:ℤ)+(-2) by ring,show (n:ℤ)+2-2=(n:ℤ)+0 by ring]
theorem paired (k n:ℕ):onLens k n true=onLens k n false:=by rw [quotient,quotient]
theorem coefficient_period (k:ℕ) (p:P) (a b:ℤ) (D:(k:ℤ)∣a-b):retained k p a=retained k p b := by
  unfold retained;apply Finset.sum_congr rfl;intro j _
  have E:(k:ℤ)∣(j:ℤ)-a ↔(k:ℤ)∣(j:ℤ)-b:=by
    constructor
    · intro h;convert dvd_add h D using 1 <;>ring
    · intro h;convert dvd_sub h D using 1 <;>ring
  rw [E]
theorem residual (k n:ℕ) (a b:ℤ) (D:(k:ℤ)∣a-b):scalarSector k n a=scalarSector k n b := by
  apply coefficient_period;convert D using 1 <;>ring
theorem enhancement (k n:ℕ) (K:k∣2) (f:Bool):onLens k n f=128*scalarSector k n 0 := by
  have K':(k:ℤ)∣2:=by exact_mod_cast K
  have P:=residual k n 2 0 (by simpa using K')
  have M:=residual k n (-2) 0 (by simpa using K')
  rw [quotient,P,M];ring
theorem four (n:ℕ) (f:Bool):onLens 4 n f=64*(scalarSector 4 n 0+scalarSector 4 n 2) := by
  have E:=residual 4 n (-2) 2 (by norm_num)
  rw [quotient,E];ring
theorem odd_levels (k n:ℕ) (K:Even k) (N:Odd n) (f:Bool):onLens k n f=0 := by
  unfold onLens;apply Finset.sum_eq_zero;intro j _
  rw [D4FluxAllSpinOrbifoldTrace.odd_removed k n K N];simp
theorem actual_counts (k:ℕ) [NeZero k] (n:ℕ) (f:Bool):
    actualTrace k n f=((32*(scalarSector k n (-2)+2*scalarSector k n 0+scalarSector k n 2):ℚ):ℂ) := by
  rw [compact_trace,quotient]
end AdS4CFT3.D4FluxKKChargeWeightedTrace
#print axioms AdS4CFT3.D4FluxKKChargeWeightedTrace.actual_counts
