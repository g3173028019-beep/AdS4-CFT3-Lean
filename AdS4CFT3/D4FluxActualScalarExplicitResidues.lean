import AdS4CFT3.D4FluxActualScalarNullBidegreeCount

/-! # Explicit finite scalar harmonic residue multiplicities

The genuine charge count vanishes unless a nonnegative
holomorphic/antiholomorphic bidegree has the required sum
and difference. The actual scalar lens residue rank is hence
the finite sum of the proved biform dimensions over allowed
holomorphic degrees. This replaces the general finite
shell-label cardinality formula by explicit binomial counts
for the same actual Hilbert layers.
-/
noncomputable section
namespace AdS4CFT3.D4FluxActualScalarExplicitResidues
open D4FluxActualNullFormBasisCharge (tensorWeight exteriorWeight polynomialWeight)
open D4FluxActualNullFormGradedShell (ShellLabel)
open D4FluxActualChargedHarmonicRank (harmon harmonic_charge_rank)
open D4FluxActualScalarLensRanks (scalarWindow actual_scalar_lens_rank)
open D4FluxActualScalarWeakLensTower (lens)
open D4FluxActualFiniteChargeSubspaceDecomposition (residues)
open D4FluxActualScalarNullBidegreeCount (split degree_split weight_split actual_bidegree_rank)

def biformRank (a b:ℕ):ℕ:=(a+3).choose 3*(b+3).choose 3-(a+2).choose 3*(b+2).choose 3
def charge (n a:ℕ):ℤ:=(a:ℤ)-((n-a:ℕ):ℤ)
def allowed (n k:ℕ) (m:ℤ):Finset ℕ:=
  (Finset.range (n+1)).filter (fun a=>(k:ℤ)∣charge n a-m)
theorem shell_implies_bidegree {n:ℕ} {q:ℤ} (x:ShellLabel n 0 q):
    ∃a b:ℕ,a+b=n∧(a:ℤ)-(b:ℤ)=q:=by
  let a:ℕ:=(split x.1.1.1).1.degree
  let b:ℕ:=(split x.1.1.1).2.degree
  have D:=degree_split x.1.1.1
  have Q:=weight_split x.1.1.1
  have G:x.1.2.1=∅:=Finset.card_eq_zero.mp x.1.2.2
  have W:=x.2
  rw [tensorWeight,G,exteriorWeight,Finset.sum_empty,add_zero] at W
  exact ⟨a,b,by rw [←D,x.1.1.2],by rw [←Q,W]⟩
theorem shell_no_bidegree_zero {n:ℕ} {q:ℤ}
    (H:¬∃a b:ℕ,a+b=n∧(a:ℤ)-(b:ℤ)=q):Fintype.card (ShellLabel n 0 q)=0:=by
  suffices I:IsEmpty (ShellLabel n 0 q) by
    letI := I
    exact Fintype.card_eq_zero
  exact ⟨fun x=>H (shell_implies_bidegree x)⟩
theorem harmonic_no_bidegree_zero {n:ℕ} {q:ℤ}
    (H:¬∃a b:ℕ,a+b=n∧(a:ℤ)-(b:ℤ)=q):
    Module.finrank ℂ (harmon n 0 q)=0:=by
  rw [harmonic_charge_rank,shell_no_bidegree_zero H,Nat.zero_sub]
theorem bidegree_charge_rep {n:ℕ} {q:ℤ} :
    (∃a b:ℕ,a+b=n∧(a:ℤ)-(b:ℤ)=q)↔∃a:ℕ,a≤n∧charge n a=q:=by
  constructor
  · rintro ⟨a,b,E,Q⟩
    exact ⟨a,by omega,by unfold charge;rw [show n-a=b by omega];exact Q⟩
  · rintro ⟨a,h,Q⟩
    exact ⟨a,n-a,by omega,Q⟩
theorem actual_rank_at_charge {n a:ℕ} (h:a≤n):
    Module.finrank ℂ (harmon n 0 (charge n a))=biformRank a (n-a):=by
  have E:=actual_bidegree_rank a (n-a)
  rw [show a+(n-a)=n by omega] at E
  exact E
theorem allowed_image_subset (n k:ℕ) (m:ℤ):
    (allowed n k m).image (charge n)⊆residues (scalarWindow n) k m:=by
  intro q hq
  obtain ⟨a,ha,rfl⟩:=Finset.mem_image.mp hq
  obtain ⟨A,B⟩:=Finset.mem_filter.mp ha
  have H:a≤n:=Nat.le_of_lt_succ (Finset.mem_range.mp A)
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_Icc.mpr ⟨?_,?_⟩,B⟩ <;>unfold charge <;>omega
theorem charge_injOn (n k:ℕ) (m:ℤ):Set.InjOn (charge n) (allowed n k m) :=by
  intro a ha b hb E
  have A:a≤n:=Nat.le_of_lt_succ (Finset.mem_range.mp (Finset.mem_filter.mp ha).1)
  have B:b≤n:=Nat.le_of_lt_succ (Finset.mem_range.mp (Finset.mem_filter.mp hb).1)
  unfold charge at E
  omega
theorem excluded_zero (n k:ℕ) (m q:ℤ) (hq:q∈residues (scalarWindow n) k m)
    (h:q∉(allowed n k m).image (charge n)):
    Module.finrank ℂ (harmon n 0 q)=0:=by
  apply harmonic_no_bidegree_zero
  intro H
  obtain ⟨a,A,E⟩:=bidegree_charge_rep.mp H
  have Q: (k:ℤ)∣charge n a-m:=by rw [E];exact (Finset.mem_filter.mp hq).2
  exact h (Finset.mem_image.mpr ⟨a,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),Q⟩,E⟩)
theorem explicit_scalar_lens_rank (n:ℕ) {k:ℕ} (hk:0<k) (m:ℤ):
    Module.finrank ℂ (lens n k m)=∑a∈allowed n k m,biformRank a (n-a):=by
  rw [actual_scalar_lens_rank n hk m]
  calc
    _=∑q∈residues (scalarWindow n) k m,Module.finrank ℂ (harmon n 0 q):=by
      apply Finset.sum_congr rfl
      intro q _
      exact (harmonic_charge_rank n 0 q).symm
    _=∑q∈(allowed n k m).image (charge n),Module.finrank ℂ (harmon n 0 q):=
      (Finset.sum_subset (allowed_image_subset n k m) (fun q hq hn=>excluded_zero n k m q hq hn)).symm
    _=∑a∈allowed n k m,Module.finrank ℂ (harmon n 0 (charge n a)):=by
      rw [Finset.sum_image]
      exact charge_injOn n k m
    _=_:=by
      apply Finset.sum_congr rfl
      intro a ha
      exact actual_rank_at_charge (Nat.le_of_lt_succ (Finset.mem_range.mp (Finset.mem_filter.mp ha).1))
end D4FluxActualScalarExplicitResidues
#print axioms AdS4CFT3.D4FluxActualScalarExplicitResidues.explicit_scalar_lens_rank
