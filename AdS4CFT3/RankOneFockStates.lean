import AdS4CFT3.RankOneFockCharacter
/-! Make the Hilbert/grading labels of the oscillator character
explicit: fermionic occupation is 0 or 1, parity is their total
occupation mod 2, and only the specified cyclic charge sector enters. -/
noncomputable section
namespace AdS4CFT3.FockStates
open Complex Filter DiscreteFock RankOneBFMolien
open scoped BigOperators Topology
variable {ι:Type*} [Fintype ι] [DecidableEq ι]
def allowed (f:ι→Bool) (p:ι→ℕ):Prop:=∀i,f i=true→p i≤1
def number (f:ι→Bool) (p:ι→ℕ):ℕ:=∑i,if f i then p i else 0
def stateSet (k:ℕ) (f:ι→Bool) (q:ι→ℤ) (Q:ℤ):Set (ι→ℕ):=
  {p | allowed f p ∧ (k:ℤ)∣charge q Q p}
abbrev Physical (k:ℕ) (f:ι→Bool) (q:ι→ℤ) (Q:ℤ):=↥(stateSet k f q Q)
def amplitude (f:ι→Bool) (x:ι→ℂ) (p:ι→ℕ):ℂ:=(-1:ℂ)^(number f p)*∏i,x i^(p i)
theorem admit (f:ι→Bool) (x:ι→ℂ) (p:ι→ℕ) [Decidable (allowed f p)]:
    coefficient f x p=if allowed f p then amplitude f x p else 0:=by
  classical
  unfold coefficient tensor
  split_ifs with h
  · have l (i:ι):line (f i) (x i) (p i)=(-1:ℂ)^(if f i then p i else 0)*x i^(p i):=by
      cases e:f i with
      | false=>simp [line]
      | true=>
        have hp:=h i e
        rcases (show p i=0∨p i=1 by omega) with r|r <;>simp [line,r]
    simp_rw [l];rw [Finset.prod_mul_distrib,Finset.prod_pow_eq_pow_sum];rfl
  · unfold allowed at h;push_neg at h;obtain ⟨i,hi,far⟩:=h
    apply Finset.prod_eq_zero (Finset.mem_univ i);simp [hi,line,show p i≠0 by omega,show p i≠1 by omega]
theorem physical_sum (k:ℕ) [NeZero k] (f:ι→Bool) (x:ι→ℂ) (q:ι→ℤ) (Q:ℤ) (h:∀i,f i=false→‖x i‖<1):
    HasSum (fun p:Physical k f q Q=>amplitude f x p.val) (avg k (character f x q Q)):=by
  classical
  have e:(stateSet k f q Q).indicator (amplitude f x)=projected k f x q Q:=by
    funext p;by_cases a:allowed f p <;>by_cases c:(k:ℤ)∣charge q Q p <;>simp [Set.indicator,stateSet,a,c,projected,admit]
  exact hasSum_subtype_iff_indicator.mpr (e ▸ supertrace k f x q Q h)
end AdS4CFT3.FockStates
#print axioms AdS4CFT3.FockStates.physical_sum
