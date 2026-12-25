import AdS4CFT3.D4FluxAxialCharacterDivision
import AdS4CFT3.D4FluxThreeFormHopfBranching

/-! # Finite orbifold trace across all fifteen physical M2 KK families

This is a weight-by-weight prescription at *any* level and any positive
orbifold order, from the same normalized triality/Weyl character. An
untwisted bosonic or canonical-spin supergravity field survives the standard
M-theory-circle deck projection exactly in integral multiples of k. The
natural spin structure is assumed throughout: twisting it on an even quotient
would change the fermion projection. We prove the full antipodal selection
and disappearance of every odd spherical level at any even k. -/
noncomputable section
namespace AdS4CFT3.D4FluxAllSpinOrbifoldTrace
open Polynomial (X C)
open RankOneBF (T ch rootMean)
open D4FluxElevenDimensionalKKFields (Label allowed primary table chargeBound hopf_parity)
open D4FluxSpinEightAxialWeyl (P IsCharacter denominator numerator character unique)
open D4FluxAxialCharacterDivision (Dominant)
def packet (p:P) (shift:ℤ) (z:T):ℂ:=∑i∈p.support,(p.coeff i:ℂ)*ch ((i:ℤ)-shift) z
def retained (k:ℕ) (p:P) (shift:ℤ):ℚ:=∑i∈p.support,if (k:ℤ)∣(i:ℤ)-shift then p.coeff i else 0
theorem chemical (k:ℕ) [NeZero k] (p:P) (shift:ℤ) (z:T):
    rootMean k z (packet p shift)=∑i∈p.support,if (k:ℤ)∣(i:ℤ)-shift then (p.coeff i:ℂ)*ch ((i:ℤ)-shift) z else 0 := by
  rw [packet,D4FluxThreeFormHopfBranching.finite_mean];apply Finset.sum_congr rfl;intro j _
  rw [D4FluxThreeFormHopfBranching.constant_mul,RankOneBF.mean_character];split_ifs <;>simp
theorem compact_trace (k:ℕ) [NeZero k] (p:P) (shift:ℤ):rootMean k 0 (packet p shift)=(retained k p shift:ℂ) := by
  rw [chemical,retained];push_cast;apply Finset.sum_congr rfl;intro i _;split_ifs <;>simp [AddCircle.fourier_eval_zero]
theorem even_poly (w:Label) (H:Dominant w):(character w).comp (-X)=character w := by
  apply unique
  have E:=congrArg (fun f:P=>f.comp (-X)) (D4FluxAxialCharacterDivision.isCharacter w H)
  change ((character w*denominator).comp (-X))=(numerator w).comp (-X) at E
  have D:denominator.comp (-X)=denominator:=by simp [denominator,Polynomial.pow_comp,Polynomial.sub_comp]
  have N:(numerator w).comp (-X)=numerator w:=by
    rw [D4FluxAxialCharacterDivision.unfold_axis w H,Polynomial.comp_assoc,Polynomial.pow_comp];simp
  rw [Polynomial.mul_comp,D,N] at E;exact E
theorem only_even (w:Label) (H:Dominant w) (i:ℕ) (J:i∈(character w).support):Even i:=by
  by_contra P
  have O:Odd i:=Nat.not_even_iff_odd.mp P
  have E:=congrArg (fun f:P=>f.coeff i) (even_poly w H)
  change ((character w).comp (-X)).coeff i=(character w).coeff i at E
  rw [show (-X:P)=C (-1)*X by simp,Polynomial.comp_C_mul_X_coeff,O.neg_one_pow] at E
  exact (Polynomial.mem_support_iff.mp J) (by linarith)
theorem field_dominance (n:ℕ) (j:Fin 15) (A:allowed n (table j)):Dominant (primary n (table j)) := by
  have h:0≤(primary n (table j)).a:=(D4FluxElevenDimensionalKKFields.dominant j n).1 A
  refine ⟨h,?_⟩;fin_cases j <;>decide
def field (k n:ℕ) (j:Fin 15):ℚ:=
  if allowed n (table j) then retained k (character (primary n (table j))) (chargeBound (primary n (table j))) else 0
def physicalTrace (k n:ℕ) (j:Fin 15) :ℂ:=
  if allowed n (table j) then rootMean k 0 (packet (character (primary n (table j))) (chargeBound (primary n (table j)))) else 0
theorem all_fields (k:ℕ) [NeZero k] (n:ℕ) (j:Fin 15):physicalTrace k n j=(field k n j:ℂ) := by
  unfold physicalTrace field;split_ifs;exact compact_trace _ _ _;simp
theorem weight_parity (n:ℕ) (j:Fin 15) (A:allowed n (table j)) (i:ℕ)
    (h:i∈(character (primary n (table j))).support):
    (2:ℤ)∣(i:ℤ)-chargeBound (primary n (table j))-(n:ℤ) := by
  obtain ⟨a,E⟩:=only_even _ (field_dominance n j A) i h
  obtain ⟨b,Q⟩:=hopf_parity n j
  use (a:ℤ)-b-n;omega
theorem odd_removed (k n:ℕ) (K:Even k) (N:Odd n) (j:Fin 15):field k n j=0 := by
  rw [field];split_ifs with A
  · unfold retained;apply Finset.sum_eq_zero;intro i H
    obtain ⟨a,E⟩:=K;obtain ⟨b,J⟩:=N
    have W:=weight_parity n j A i H
    have D:(2:ℤ)∣(k:ℤ):=by use a;omega
    rw [if_neg];intro C;have T:=D.trans C;omega
  · rfl
theorem even_retained (n:ℕ) (N:Even n) (j:Fin 15) (A:allowed n (table j)):
    field 2 n j=(character (primary n (table j))).eval 1 := by
  rw [field,if_pos A,retained,Polynomial.eval_eq_sum]
  unfold Polynomial.sum
  apply Finset.sum_congr rfl;intro i H
  obtain ⟨b,J⟩:=N;have W:=weight_parity n j A i H
  have D:(2:ℤ)∣(i:ℤ)-chargeBound (primary n (table j)):=by omega
  simp [D]
end AdS4CFT3.D4FluxAllSpinOrbifoldTrace
#print axioms AdS4CFT3.D4FluxAllSpinOrbifoldTrace.all_fields
#print axioms AdS4CFT3.D4FluxAllSpinOrbifoldTrace.odd_removed
