import AdS4CFT3.TwistedABJMReciprocalStrictWeights
/-! # Noncancellation of the entire regular uninserted index on a compact flavor torus
This is a sum over *all* two-node regular Bethe solutions, not only
a selected center orbit or a single numerical saddle. Each occupation
has the same genus-three sign. Thus |Z| equals the sum of the individual
absolute weights, exactly at finite rank. Occupations cease at N>k;
emptiness here concerns the ordinary regular Bethe sum and does not
include possible nonregular residues at special holonomies. -/
noncomputable section
open scoped Classical
namespace AdS4CFT3.Twisted.CyclicSector
open Finset Complex
variable {N k:ℕ}{ω:ℂ}

theorem complete_paired_support_size (w:IsPrimitiveRoot ω k)(hk:0<k)(N:ℕ)(τ:ℂ)(nt:τ≠0):
    (twoRootLists ω k hk N τ).card=(k.choose N)^2:=by
  rw [twoRootLists,card_product,card_powersetCard,card_powersetCard,phase_circle_size w hk one_ne_zero,
    phase_circle_size w hk (inv_ne_zero nt),pow_two]

theorem occupation_support_exists (w:IsPrimitiveRoot ω k)(hk:0<k)(N:ℕ)(τ:ℂ)(nt:τ≠0):
    (twoRootLists ω k hk N τ).Nonempty↔N≤k:=by
  rw [←card_pos,complete_paired_support_size w hk N τ nt]
  constructor
  · intro pos;by_contra hn;rw [Nat.choose_eq_zero_of_lt (lt_of_not_ge hn)] at pos;norm_num at pos
  · exact fun n=>pow_pos (Nat.choose_pos n) _

theorem empty_beyond_filling (w:IsPrimitiveRoot ω k)(hk:0<k){a b τ:ℂ}
    (na:a≠0)(nb:b≠0)(nt:τ≠0)(A:τ⁻¹≠a^k)(B:τ⁻¹≠b^k)(full:k<N):
    fullPairedSum w hk N na nb nt A B=0:=by
  have no:¬(twoRootLists ω k hk N τ).Nonempty:=fun h=>full.not_ge ((occupation_support_exists w hk N τ nt).mp h)
  haveI:IsEmpty ↥(twoRootLists ω k hk N τ):=⟨fun p=>no ⟨p.val,p.property⟩⟩
  exact Finset.sum_eq_zero (fun i _=>isEmptyElim i)

theorem compact_fugacity_nonzero {c:ℂ}(u:‖c‖=1):c≠0:=by
  intro z;rw [z,norm_zero] at u;exact zero_ne_one u

theorem no_cancellation_full_regular_sum (w:IsPrimitiveRoot ω k)(hk:0<k)(N:ℕ){a b τ:ℂ}
    (A:‖a‖=1)(B:‖b‖=1)(T:‖τ‖=1)(safeA:τ⁻¹≠a^k)(safeB:τ⁻¹≠b^k):
    let e:=occupationEquiv w hk N (compact_fugacity_nonzero A) (compact_fugacity_nonzero B)
      (compact_fugacity_nonzero T) safeA safeB
    let Z:=fullPairedSum w hk N (compact_fugacity_nonzero A) (compact_fugacity_nonzero B)
      (compact_fugacity_nonzero T) safeA safeB
    Z=(-1:ℂ)^(N^2)*((∑Q:↥(twoRootLists ω k hk N τ),‖labelledOccupation (e.symm Q)‖:ℝ):ℂ) ∧
      ‖Z‖=∑Q:↥(twoRootLists ω k hk N τ),‖labelledOccupation (e.symm Q)‖:=by
  let e:=occupationEquiv w hk N (compact_fugacity_nonzero A) (compact_fugacity_nonzero B)
    (compact_fugacity_nonzero T) safeA safeB
  let P(Q:↥(twoRootLists ω k hk N τ)):=labelledOccupation (e.symm Q)
  have same(Q):P Q=(-1:ℂ)^(N^2)*((‖P Q‖:ℝ):ℂ):=by
    obtain ⟨z,zp,eq⟩:=genuine_occupation_has_one_phase hk A B T (e.symm Q)
    change labelledOccupation (e.symm Q)=_ at eq
    change labelledOccupation (e.symm Q)=(-1:ℂ)^(N^2)*((‖labelledOccupation (e.symm Q)‖:ℝ):ℂ)
    rw [eq];simp [norm_mul,norm_pow,Real.norm_eq_abs,abs_of_pos zp]
  have all:(∑Q,P Q)=(-1:ℂ)^(N^2)*((∑Q,‖P Q‖:ℝ):ℂ):=by
    rw [Complex.ofReal_sum,Finset.mul_sum];apply Finset.sum_congr rfl;intro i _;exact same i
  refine ⟨all,?_⟩;change ‖∑Q,P Q‖=∑Q,‖P Q‖
  rw [all,norm_mul,norm_pow,norm_neg,norm_one,one_pow,one_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (Finset.sum_nonneg (fun _ _=>norm_nonneg _))]

theorem original_full_index_nonzero_exactly_until_filling (w:IsPrimitiveRoot ω k)(hk:0<k)(N:ℕ){a b τ:ℂ}
    (A:‖a‖=1)(B:‖b‖=1)(T:‖τ‖=1)(safeA:τ⁻¹≠a^k)(safeB:τ⁻¹≠b^k):
    fullPairedSum w hk N (compact_fugacity_nonzero A) (compact_fugacity_nonzero B)
      (compact_fugacity_nonzero T) safeA safeB≠0 ↔ N≤k:=by
  let na:=compact_fugacity_nonzero A;let nb:=compact_fugacity_nonzero B;let nt:=compact_fugacity_nonzero T
  let e:=occupationEquiv w hk N na nb nt safeA safeB
  constructor
  · intro nz;by_contra h;exact nz (empty_beyond_filling w hk na nb nt safeA safeB (lt_of_not_ge h))
  · intro n
    obtain ⟨p,hp⟩:=(occupation_support_exists w hk N τ nt).mpr n
    letI:Nonempty ↥(twoRootLists ω k hk N τ):=⟨⟨p,hp⟩⟩
    apply norm_pos_iff.mp;rw [(no_cancellation_full_regular_sum w hk N A B T safeA safeB).2]
    apply Finset.sum_pos (fun q _=>?_) Finset.univ_nonempty
    obtain ⟨r,rp,eq⟩:=genuine_occupation_has_one_phase hk A B T (e.symm q)
    change 0<‖labelledOccupation (e.symm q)‖;rw [eq]
    exact norm_pos_iff.mpr (mul_ne_zero (pow_ne_zero _ (by norm_num)) (Complex.ofReal_ne_zero.mpr rp.ne'))

#print axioms no_cancellation_full_regular_sum
#print axioms original_full_index_nonzero_exactly_until_filling
end AdS4CFT3.Twisted.CyclicSector
