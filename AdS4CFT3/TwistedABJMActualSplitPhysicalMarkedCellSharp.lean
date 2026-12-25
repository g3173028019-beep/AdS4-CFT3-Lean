import AdS4CFT3.TwistedABJMActualSplitPhysicalMarkedRecovery
/-! # Sharp true variable-mark cell recovery with exact cubic coefficient

Periodic Jensen permits a single cell mean angle even when
the microscopic marks on the trial lattice vary arbitrarily.
The two finite periodic arms have one center term and the
remaining points bound by the actual integrated positive
kernel on the half-line. This gives exactly the original
physical cubic mass constant, with just the finite diagonal
correction and a nonnegative remainder.
-/
noncomputable section
open scoped Classical
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Finset Set
open AdS4CFT3.Twisted
variable {a b α:ℝ}

theorem actual_split_physical_periodic_arms_cap(P:actualSplitNaturalParameters a b)
    (A:α∈actualSplitAllowedAngles a b){s:ℝ}(s0:0<s){m:ℕ}(hm:0<m):
    (∑j:Fin m,(actualSplitPhysicalKernel a b α (s*(j.val:ℝ))+
        actualSplitPhysicalKernel a b α (s*((m:ℝ)-(j.val:ℝ)))))≤
      actualSplitPhysicalKernel a b α 0+
        bethePoly (actualSplitCenteredCharges a b) α/(2*Real.pi*s):=by
  let g(n:ℕ):ℝ:=actualSplitPhysicalTail a b α (s*((n+1:ℕ):ℝ))
  have H:∀t:ℝ,0≤t→actualSplitPhysicalKernel a b α t=actualSplitPhysicalTail a b α t:=
    fun t T=>by unfold actualSplitPhysicalKernel;rw [abs_of_nonneg T]
  have E1:(∑j:Fin m,actualSplitPhysicalKernel a b α (s*(j.val:ℝ)))=
      actualSplitPhysicalKernel a b α 0+∑n∈range (m-1),g n:=by
    obtain ⟨v,rfl⟩:=Nat.exists_eq_succ_of_ne_zero hm.ne'
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero,Nat.cast_zero,mul_zero,Nat.succ_sub_one]
    congr 1
    rw [←Fin.sum_univ_eq_sum_range]
    exact Finset.sum_congr rfl fun i _=>by
      simp only [Fin.val_succ,g]
      exact H _ (by positivity)
  have E2:(∑j:Fin m,actualSplitPhysicalKernel a b α (s*((m:ℝ)-(j.val:ℝ))))=
      ∑n∈range m,g n:=by
    rw [←Fin.sum_univ_eq_sum_range]
    rw [←Equiv.sum_comp Fin.revPerm
      (fun j:Fin m=>actualSplitPhysicalKernel a b α (s*((m:ℝ)-(j.val:ℝ))))]
    apply Finset.sum_congr rfl
    intro j _
    have E:((j.rev.val:ℕ):ℝ)=(m:ℝ)-1-(j.val:ℝ):=by
      rw [Fin.val_rev,Nat.cast_sub (by omega),Nat.cast_add,Nat.cast_one];ring
    have Q:(m:ℝ)-(j.rev.val:ℝ)=((j.val+1:ℕ):ℝ):=by rw [E,Nat.cast_add,Nat.cast_one];ring
    simp only [Fin.revPerm_apply]
    rw [Q]
    exact H _ (by positivity)
  rw [Finset.sum_add_distrib,E1,E2]
  have F1:=actual_split_physical_lattice_tail_sum P A s0 (m-1)
  have F2:=actual_split_physical_lattice_tail_sum P A s0 m
  change (∑n∈range (m-1),g n)≤_ at F1
  change (∑n∈range m,g n)≤_ at F2
  have T:=add_le_add (add_le_add (show actualSplitPhysicalKernel a b α 0≤actualSplitPhysicalKernel a b α 0 from le_rfl) F1) F2
  convert T using 1 <;>ring

theorem actual_split_marked_lattice_pair_sharp(P:actualSplitNaturalParameters a b)
    {m:ℕ}(hm:0<m)(δ:Fin m→ℝ)(OK:∀i,δ i∈actualSplitAllowedAngles a b){s:ℝ}(s0:0<s):
    (∑i:Fin m,∑j:Fin m,actualSplitPhysicalKernel a b ((δ i+δ j)/2) (s*(j.val:ℝ)-s*(i.val:ℝ)))≤
      (m:ℝ)*(actualSplitPhysicalKernel a b (actualSplitMarkedMean δ) 0+
        bethePoly (actualSplitCenteredCharges a b) (actualSplitMarkedMean δ)/(2*Real.pi*s)):=by
  have A:=actual_split_marked_mean_allowed hm δ OK
  exact (actual_split_periodic_marked_pair_upper hm P δ OK s0).trans
    (mul_le_mul_of_nonneg_left (actual_split_physical_periodic_arms_cap P A s0 hm) (by positivity))

#print axioms actual_split_marked_lattice_pair_sharp
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
