import AdS4CFT3.D4FluxNonabelianMagneticWindow

/-! # The ordinary finite-N ABJM index: a finite formula at every order

The absolute twice-degree D is shared by two independent unbounded
integer GNO vectors, ordered individually into their Weyl chambers.
Subtract the signed zero-point shift, then require all Cartan Gauss
laws in the previously derived actual Haar integral. At order D,
*each* flux obeys k|mᵢ|≤D−2ε₀, even when m and m̃ are unequal
as multisets. Hence the all-sector trace is exactly a finite sum over
the proved box; no exchange of a divergent infinite series is used. -/
noncomputable section
namespace AdS4CFT3.D4FluxCompleteIndexFiniteSum
open D4FluxNonabelianOrdinaryIndexShell (Flux exponent2)
open D4FluxNonabelianHolonomyShell (projected mismatch)
open D4FluxNonabelianMagneticWindow (size sector)
open D4FluxBareCasimirCuts (epsilon)
open D4FluxBareCasimirMatching (nonneg matched)
def atDegree {n:ℕ} (D k:ℕ) (m t:Flux n) (r s:ℂ):ℂ:=
  if 2*epsilon m t≤(D:ℤ) then projected ((D:ℤ)-2*epsilon m t).toNat k m t r s else 0
theorem available {n:ℕ} (D k:ℕ) (m t:Flux n) (r s:ℂ) (H:atDegree D k m t r s≠0):
    ∃d:ℕ,exponent2 m t d=D ∧ projected d k m t r s≠0 := by
  unfold atDegree at H;split at H
  · rename_i e;refine ⟨_,?_,H⟩;unfold exponent2;rw [Int.toNat_of_nonneg (by omega)];omega
  · contradiction
theorem center {n:ℕ} (D k:ℕ) [NeZero k] (m t:Flux n) (r s:ℂ) (H:atDegree D k m t r s≠0):
    (∑i,m i)=∑i,t i := by
  obtain ⟨d,_,N⟩:=available D k m t r s H
  by_contra ne;exact N (mismatch d k m t r s ne)
theorem triangle {n:ℕ} (m t:Flux n) (G:(∑i,m i)=∑i,t i) (i:Fin n):
    2*|m i|≤size m+size t := by
  let S:Finset (Fin n):=Finset.univ.erase i
  have A:m i+(∑j∈S,m j)=∑j,m j:=Finset.add_sum_erase _ m (Finset.mem_univ i)
  have B:|m i|+(∑j∈S,|m j|)=size m:=Finset.add_sum_erase _ (fun j=>|m j|) (Finset.mem_univ i)
  have E:m i=(∑j,t j)-(∑j∈S,m j):=by omega
  have C:|m i|≤size t+(∑j∈S,|m j|):=by
    rw [E];exact (abs_sub _ _).trans (add_le_add (Finset.abs_sum_le_sum_abs _ _) (Finset.abs_sum_le_sum_abs _ _))
  omega
theorem cutoff {n:ℕ} (D k:ℕ) [NeZero k] (m t:Flux n) (r s:ℂ) (H:atDegree D k m t r s≠0) (i:Fin n):
    (k:ℤ)*|m i|+2*epsilon m t≤D ∧ (k:ℤ)*|t i|+2*epsilon m t≤D := by
  obtain ⟨d,E,N⟩:=available D k m t r s H
  have e:=sector d k m t r s N;have G:=center D k m t r s H
  have M:=mul_le_mul_of_nonneg_left (triangle m t G i) (Nat.cast_nonneg k:0≤(k:ℤ))
  have T:=mul_le_mul_of_nonneg_left (triangle t m G.symm i) (Nat.cast_nonneg k:0≤(k:ℤ))
  rw [add_comm (size t) (size m)] at T;unfold exponent2 at E
  constructor <;>nlinarith
def exactWindow (n k D:ℕ):Finset (Flux n):=Fintype.piFinset (fun _:Fin n=>Finset.Icc (-((D/k:ℕ):ℤ)) ((D/k:ℕ):ℤ))
theorem bounded {n:ℕ} (D k:ℕ) [NeZero k] (m t:Flux n) (r s:ℂ) (H:atDegree D k m t r s≠0):
    m∈exactWindow n k D ∧ t∈exactWindow n k D := by
  have point {x:ℤ} (e:(k:ℤ)*|x|+2*epsilon m t≤D):
      x∈Finset.Icc (-((D/k:ℕ):ℤ)) ((D/k:ℕ):ℤ):=by
    have P:=nonneg m t;have B:(k:ℤ)*(x.natAbs:ℤ)≤(D:ℤ):=by rw [Int.natCast_natAbs];omega
    have c:k*x.natAbs≤D:=by exact_mod_cast B
    have h:x.natAbs≤D/k:=(Nat.le_div_iff_mul_le (NeZero.pos k)).mpr (by simpa [Nat.mul_comm] using c)
    have v:|x|≤((D/k:ℕ):ℤ):=by rw [←Int.natCast_natAbs];exact_mod_cast h
    exact Finset.mem_Icc.mpr (abs_le.mp v)
  constructor
  · apply Fintype.mem_piFinset.mpr;intro i;exact point (cutoff D k m t r s H i).1
  · apply Fintype.mem_piFinset.mpr;intro i;exact point (cutoff D k m t r s H i).2
abbrev Sector (n:ℕ):=Flux n×Flux n
open Classical in
def summand {n:ℕ} (D k:ℕ) (r s:ℂ) (z:Sector n):ℂ:=
  if Antitone z.1 ∧ Antitone z.2 then atDegree D k z.1 z.2 r s else 0
def exactBox (n k D:ℕ):Finset (Sector n):=(exactWindow n k D)×ˢ(exactWindow n k D)
def full (n k D:ℕ) (r s:ℂ):ℂ:=∑'z:Sector n,summand D k r s z
theorem all_sectors (n k D:ℕ) [NeZero k] (r s:ℂ):
    full n k D r s=∑z∈exactBox n k D,summand D k r s z := by
  classical
  apply tsum_eq_sum;intro z nz
  unfold summand;split_ifs
  · by_contra A;exact nz (Finset.mem_product.mpr (bounded D k z.1 z.2 r s A))
  · rfl
theorem forbidden_below_level {n:ℕ} (k D:ℕ) [NeZero k] (K:D<k) (m t:Flux n) (r s:ℂ)
    (N:m≠0 ∨ t≠0):atDegree D k m t r s=0 := by
  by_contra H
  obtain ⟨a,b⟩:=bounded D k m t r s H
  have Z (x:Flux n) (h:x∈exactWindow n k D):x=0:=by
    funext i;have R:=Finset.mem_Icc.mp (Fintype.mem_piFinset.mp h i)
    change x i=0
    simp [Nat.div_eq_of_lt K] at R;omega
  exact N.elim (fun h=>h (Z m a)) (fun h=>h (Z t b))
end AdS4CFT3.D4FluxCompleteIndexFiniteSum
#print axioms AdS4CFT3.D4FluxCompleteIndexFiniteSum.all_sectors
#print axioms AdS4CFT3.D4FluxCompleteIndexFiniteSum.forbidden_below_level
