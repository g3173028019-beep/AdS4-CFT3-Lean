import AdS4CFT3.D4FluxHalfBPSFiniteRankTrace
import Mathlib.SetTheory.Cardinal.Finite

/-! # Sharp first finite-N deficit in the polarized ABJM monopole spectrum

The rectangle-stripping bijection restricts to a disjoint union at each
fixed integer magnetic excitation J. This yields the actual coefficient
recursion, stability for rank at least J, and the first missing state:
rank N and rank N+1 have identical multiplicity through J=N; at J=N+1
the difference is exactly one. At gauge level k>0 this onset is electric
R-charge k(N+1), or Δ=k(N+1)/2, not the cover value unless k=1. -/
noncomputable section
namespace AdS4CFT3.D4FluxHalfBPSFiniteRankExclusion
open D4FluxHalfBPSFermiSea (GNO boxes RCharge)
open D4FluxHalfBPSFiniteRankTrace (insert tail rectangle restore tail_insert)
abbrev Grade (N J:ℕ):={m:GNO N // boxes m=J}
theorem entry_le {N J:ℕ} (m:Grade N J) (i:Fin N):(m.val.val i)≤J := by
  exact (Finset.single_le_sum (fun j (_:j∈Finset.univ)=>Nat.zero_le (m.val.val j)) (Finset.mem_univ i)).trans (le_of_eq m.property)
def bounded {N J:ℕ} (m:Grade N J) (i:Fin N):Fin (J+1):=⟨m.val.val i,Nat.lt_succ_of_le (entry_le m i)⟩
theorem encoded (N J:ℕ):Function.Injective (bounded (N:=N) (J:=J)) := by
  intro m p E;apply Subtype.ext;apply Subtype.ext;funext i;exact congrArg Fin.val (congrFun E i)
instance finite (N J:ℕ):Finite (Grade N J):=Finite.of_injective _ (encoded N J)
def multiplicity (N J:ℕ):ℕ:=Nat.card (Grade N J)
/-- At fixed flux J a rectangle of maximal height N+1 has multiplicity
c≤floor(J/(N+1)); the remaining charge labels a smaller-rank state. -/
abbrev Column (N J:ℕ):=Fin (J/(N+1)+1)
abbrev Remainder (N J:ℕ) (c:Column N J):=Grade N (J-(N+1)*c.val)
theorem rectangle_le (N J:ℕ) (c:Column N J):(N+1)*c.val≤J := by
  rw [Nat.mul_comm];exact (Nat.le_div_iff_mul_le (Nat.succ_pos _)).mp (Nat.le_of_lt_succ c.isLt)
def join (N J:ℕ) (p:Σ c:Column N J,Remainder N J c):Grade (N+1) J:=
  ⟨insert p.1.val p.2.val,by rw [rectangle,p.2.property];have L:=rectangle_le N J p.1;omega⟩
theorem joined (N J:ℕ):Function.Injective (join N J) := by
  rintro ⟨c,m⟩ ⟨b,v⟩ H
  have E:insert c.val m.val=insert b.val v.val:=congrArg Subtype.val H
  have C:c=b:=Fin.ext (congrArg (fun u:GNO (N+1)=>u.val 0) E)
  subst b;have M:m=v:=by apply Subtype.ext;simpa only [tail_insert] using congrArg tail E
  subst v;rfl
theorem exhausted (N J:ℕ):Function.Surjective (join N J) := by
  intro m;let c:=m.val.val 0;let v:=tail m.val
  have E:insert c v=m.val:=restore m.val
  have A:(N+1)*c+boxes v=J:=by rw [←rectangle,E,m.property]
  have L:c*(N+1)≤J:=by rw [Nat.mul_comm];omega
  let d:Column N J:=⟨c,Nat.lt_succ_of_le ((Nat.le_div_iff_mul_le (Nat.succ_pos _)).mpr L)⟩
  refine ⟨⟨d,⟨v,?_⟩⟩,Subtype.ext E⟩
  change boxes v=J-(N+1)*c;omega
def decomposition (N J:ℕ):(Σ c:Column N J,Remainder N J c)≃Grade (N+1) J:=
  Equiv.ofBijective (join N J) ⟨joined N J,exhausted N J⟩
theorem coefficients (N J:ℕ):multiplicity (N+1) J=∑c:Column N J,multiplicity N (J-(N+1)*c.val) := by
  rw [multiplicity,←Nat.card_congr (decomposition N J),Nat.card_sigma];rfl
def vacuum (N:ℕ):Grade N 0:=⟨⟨fun _=>0,monotone_const⟩,by simp [boxes]⟩
theorem unique_vacuum (N:ℕ):multiplicity N 0=1 := by
  let e:Grade N 0≃PUnit.{1}:=
    { toFun:=fun _=>PUnit.unit
      invFun:=fun _=>vacuum N
      left_inv:=by intro p;apply Subtype.ext;apply Subtype.ext;funext i;exact (Nat.eq_zero_of_le_zero (entry_le p i)).symm
      right_inv:=by intro u;cases u;rfl }
  rw [multiplicity,Nat.card_congr e];simp
theorem stable (N J:ℕ) (H:J≤N):multiplicity (N+1) J=multiplicity N J := by
  rw [coefficients];simp only [Column,Nat.div_eq_of_lt (Nat.lt_succ_of_le H)]
  simp [Fin.sum_univ_succ,Nat.div_eq_of_lt (Nat.lt_succ_of_le H)]
theorem onset (N:ℕ):multiplicity (N+1) (N+1)=multiplicity N (N+1)+1 := by
  rw [coefficients];simp only [Column,Nat.div_self (Nat.succ_pos N)]
  simp [Fin.sum_univ_succ,unique_vacuum]
theorem stable_above (J r d:ℕ) (H:J≤r):multiplicity (r+d) J=multiplicity r J := by
  induction d with
  | zero=>rfl
  | succ d IH=>rw [Nat.add_succ,stable _ _ (by omega),IH]
/-- Consequently the electric grading moves the *first* finite-rank
exclusion to J_e=k(N+1); the preceding statement is strict stability
at all smaller magnetic grades, not a total asymptotic bound. -/
theorem electric_onset (N k:ℕ) (K:0<k):
    (∀j:ℕ,k*j<k*(N+1)→multiplicity (N+1) j=multiplicity N j) ∧
    multiplicity (N+1) (N+1)=multiplicity N (N+1)+1 := by
  refine ⟨fun j H=>stable _ _ (Nat.le_of_lt_succ ((Nat.mul_lt_mul_left K).mp H)),onset N⟩
end AdS4CFT3.D4FluxHalfBPSFiniteRankExclusion
#print axioms AdS4CFT3.D4FluxHalfBPSFiniteRankExclusion.electric_onset
