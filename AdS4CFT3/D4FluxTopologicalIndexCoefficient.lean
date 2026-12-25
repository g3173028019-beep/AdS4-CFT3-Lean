import AdS4CFT3.D4FluxIndexPerturbativeWindow
import AdS4CFT3.D4FluxArbitraryGNOSectorParity

/-! # U(1)_T-refined complete ordinary index at finite N

The conserved magnetic charge Q=Σmᵢ=Σm̃ᵢ is an *additional*
fugacity grading, not either of the two matter flavor Cartans or
the individual GNO labels. Each coefficient in twice-energy D is
a finite Laurent sum in y, of degree at most ⌊D/k⌋ in both signs
and supported on D≡kQ modulo 2. Forgetting the new fugacity gives
back the independently defined unrestricted all-sector trace. -/
noncomputable section
namespace AdS4CFT3.D4FluxTopologicalIndexCoefficient
open D4FluxNonabelianOrdinaryIndexShell (Flux exponent2)
open D4FluxNonabelianMagneticWindow (size sector)
open D4FluxCompleteIndexFiniteSum
open D4FluxBareCasimirCuts (epsilon)
open D4FluxBareCasimirMatching (nonneg)
def charge {n:ℕ} (m:Flux n):ℤ:=∑i,m i
theorem size_ge {n:ℕ} (m:Flux n):|charge m|≤size m:=Finset.abs_sum_le_sum_abs _ _
theorem support {n:ℕ} (D k:ℕ) [NeZero k] (m t:Flux n) (r s:ℂ) (H:atDegree D k m t r s≠0):
    (k:ℤ)*|charge m|+2*epsilon m t≤D := by
  obtain ⟨d,E,a⟩:=available D k m t r s H
  have T:charge m=charge t:=center D k m t r s H
  have tB:=size_ge t;rw [←T] at tB
  have e:=mul_le_mul_of_nonneg_left (add_le_add (size_ge m) tB) (Nat.cast_nonneg k:0≤(k:ℤ))
  have b:=sector d k m t r s a;unfold exponent2 at E;nlinarith
theorem lattice {n:ℕ} (D k:ℕ) (m t:Flux n) (r s:ℂ) (H:atDegree D k m t r s≠0):
    (2:ℤ)∣(D:ℤ)-(k:ℤ)*charge m := by
  obtain ⟨d,E,a⟩:=available D k m t r s H
  have p:(2:ℤ)∣(d:ℤ)-(k:ℤ)*charge m:=by
    by_contra ne;exact a (D4FluxArbitraryGNOSectorParity.vanishes m t d k r s ne)
  obtain ⟨z,l⟩:=p;refine ⟨epsilon m t+z,?_⟩;unfold exponent2 at E;omega
theorem actual {n:ℕ} (D k:ℕ) (r s:ℂ) (z:Sector n) (S:summand D k r s z≠0):atDegree D k z.1 z.2 r s≠0:=by
  unfold summand at S;split at S
  · exact S
  · contradiction
def band (k D:ℕ):Finset ℤ:=Finset.Icc (-((D/k:ℕ):ℤ)) ((D/k:ℕ):ℤ)
theorem in_band {n:ℕ} (D k:ℕ) [NeZero k] (r s:ℂ) (z:Sector n) (S:summand D k r s z≠0):
    charge z.1∈band k D := by
  have B:=support D k z.1 z.2 r s (actual D k r s z S)
  have p:=nonneg z.1 z.2;have e:(k:ℤ)*((charge z.1).natAbs:ℤ)≤D:=by rw [Int.natCast_natAbs];omega
  have f:k*(charge z.1).natAbs≤D:=by exact_mod_cast e
  have g:(charge z.1).natAbs≤D/k:=(Nat.le_div_iff_mul_le (NeZero.pos k)).mpr (by simpa [Nat.mul_comm] using f)
  apply Finset.mem_Icc.mpr;apply abs_le.mp;rw [←Int.natCast_natAbs];exact_mod_cast g
def refined (n k D:ℕ) (r s:ℂ):ℤ→₀ℂ:=∑z∈exactBox n k D,Finsupp.single (charge z.1) (summand D k r s z)
theorem coefficient (n k D:ℕ) (r s:ℂ) (Q:ℤ):
    refined n k D r s Q=∑z∈exactBox n k D,if charge z.1=Q then summand D k r s z else 0 := by
  classical
  simp [refined,Finsupp.single_apply,eq_comm]
theorem physical_support (n k D:ℕ) [NeZero k] (r s:ℂ) (Q:ℤ) (H:refined n k D r s Q≠0):
    Q∈band k D ∧ (2:ℤ)∣(D:ℤ)-(k:ℤ)*Q := by
  rw [coefficient] at H
  obtain ⟨z,_,hz⟩:=Finset.exists_ne_zero_of_sum_ne_zero H
  split at hz
  · rename_i E;subst Q
    exact ⟨in_band D k r s z hz,lattice D k z.1 z.2 r s (actual D k r s z hz)⟩
  · contradiction
theorem forget (n k D:ℕ) [NeZero k] (r s:ℂ):∑Q∈band k D,refined n k D r s Q=full n k D r s := by
  classical
  simp_rw [coefficient];rw [Finset.sum_comm,all_sectors]
  apply Finset.sum_congr rfl;intro z _;by_cases h:summand D k r s z=0
  · simp [h]
  · simp [in_band D k r s z h]
theorem odd_absent (n k D:ℕ) [NeZero k] (K:Even k) (H:Odd D) (r s:ℂ):full n k D r s=0 := by
  rw [←forget];apply Finset.sum_eq_zero;intro Q _
  by_contra A;obtain ⟨_,⟨c,C⟩⟩:=physical_support n k D r s Q A
  obtain ⟨a,ha⟩:=K;obtain ⟨b,hb⟩:=H;have c:((k:ℤ))=(a:ℤ)+a:=by exact_mod_cast ha
  have b':(D:ℤ)=2*(b:ℤ)+1:=by exact_mod_cast hb
  rw [c,add_mul,b'] at C;omega
end AdS4CFT3.D4FluxTopologicalIndexCoefficient
#print axioms AdS4CFT3.D4FluxTopologicalIndexCoefficient.physical_support
#print axioms AdS4CFT3.D4FluxTopologicalIndexCoefficient.forget
