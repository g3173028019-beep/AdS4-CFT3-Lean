import AdS4CFT3.D4FluxFirstExcitedLetterContent

/-! # Only three Fock families at first subleading order

The two possible neutral-flux scalar quanta cannot point in the
same direction: the residual zero-flux block has zero CS charge.
Tracing its left Gauss constraint removes any internal root current.
Combined with the exact excitation budget this leaves three and
only three eligible occupation profiles: one fermionic replacement,
one wrongly oriented nonzero-flux boson, or one neutral scalar of
each orientation. The statement is necessary support; Weyl and
fermion signs may cancel some projected terms. -/
namespace AdS4CFT3.D4FluxFirstExcitedNeutralBalance
open D4FluxAllRankIndexLetterBound
open D4FluxAllRankSignedIndexGround
open D4FluxFiniteRankIndexDispersion
open D4FluxInterstackFirstLevelBarrier
open D4FluxFirstExcitedLetterContent
def zeroFlow {N:ℕ} (m:Flux N) (x:Mode N):ℤ:=match x with
  | .matter i _ r _ _ _=>if m i=0 then orientation r else 0
  | .vector ..=>0
theorem one_zero_trace {N:ℕ} (m:Flux N) (x:Mode N) (e:m (endpoints x).1=m (endpoints x).2):
    (∑i,select 0 (m i)*charge x false i)=zeroFlow m x := by
  cases x with
  | matter i j r f s b=>
    by_cases z:m i=0 <;>simp [charge,zeroFlow,mul_left_comm,←Finset.mul_sum,test_unit,select,z,unit,mul_ite]
  | vector b i j=>
    change m i=m j at e;cases b <;>simp [charge,zeroFlow,mul_sub,Finset.sum_sub_distrib,test_unit,e]
theorem sum_zero_trace {N:ℕ} {m:Flux N} (xs:List (Mode N)) (closed:∀x∈xs,m (endpoints x).1=m (endpoints x).2):
    (xs.map (zeroFlow m)).sum=∑i,select 0 (m i)*total xs false i := by
  induction xs with
  | nil=>simp [total]
  | cons x xs ih=>
    simp only [List.forall_mem_cons] at closed
    simp only [List.map_cons,List.sum_cons,←one_zero_trace m x closed.1,ih closed.2]
    unfold total;simp [mul_add,Finset.sum_add_distrib]
theorem neutral_count {N:ℕ} (m:Flux N) (xs:List (Mode N)):
    (xs.map (zeroFlow m)).sum=(count m xs .neutralForward:ℤ)-count m xs .neutralReverse := by
  induction xs with
  | nil=>simp [count]
  | cons x xs ih=>
    cases x with
    | vector b i j=>simp [zeroFlow,kind,count,List.filter_cons] at ih ⊢;omega
    | matter i j r f s b=>
      by_cases z:m i=0
      · cases r <;>simp [zeroFlow,orientation,kind,count,List.filter_cons,z] at ih ⊢ <;>omega
      · cases f <;>by_cases e:r=D4FluxSignedIndexGroundWitness.direction (m i) <;>
          simp [zeroFlow,orientation,kind,count,List.filter_cons,z,e] at ih ⊢ <;>omega
theorem zero_block {N:ℕ} {k:ℤ} {m:Flux N} {xs:List (Mode N)} (H:Gauss k m xs) (low:excess m xs≤4):
    count m xs .neutralForward=count m xs .neutralReverse := by
  have l:=low;rw [excess_eq H] at l
  have closed:=first_level_stays_in_blocks H (by omega)
  have Z:(xs.map (zeroFlow m)).sum=0:=by
    rw [sum_zero_trace xs closed];apply Finset.sum_eq_zero
    intro i _;rw [H false i];by_cases e:m i=0 <;>simp [select,e]
  rw [neutral_count] at Z;omega
inductive FirstProfile
  | fermion | reverseScalar | neutralPair
  deriving DecidableEq
def hasProfile {N:ℕ} (m:Flux N) (xs:List (Mode N)) (b:FirstProfile):Prop:=
  match b with
  | .fermion=>count m xs .fermion=1 ∧ count m xs .wrong=0 ∧ count m xs .neutralForward=0 ∧ count m xs .neutralReverse=0
  | .reverseScalar=>count m xs .fermion=0 ∧ count m xs .wrong=1 ∧ count m xs .neutralForward=0 ∧ count m xs .neutralReverse=0
  | .neutralPair=>count m xs .fermion=0 ∧ count m xs .wrong=0 ∧ count m xs .neutralForward=1 ∧ count m xs .neutralReverse=1
theorem first_profiles {N:ℕ} {k:ℤ} {m:Flux N} {xs:List (Mode N)} (H:Gauss k m xs) (first:excess m xs=4):
    ∃!b:FirstProfile,hasProfile m xs b := by
  have B:=budget H first.le;have Z:=zero_block H first.le
  rw [first] at B
  by_cases f:count m xs .fermion=1
  · refine ⟨.fermion,by unfold hasProfile;omega,?_⟩
    intro b h;cases b <;>simp [hasProfile] at h ⊢ <;>omega
  · by_cases v:count m xs .wrong=1
    · refine ⟨.reverseScalar,by unfold hasProfile;omega,?_⟩
      intro b h;cases b <;>simp [hasProfile] at h ⊢ <;>omega
    · refine ⟨.neutralPair,by unfold hasProfile;omega,?_⟩
      intro b h;cases b <;>simp [hasProfile] at h ⊢ <;>omega
end AdS4CFT3.D4FluxFirstExcitedNeutralBalance
#print axioms AdS4CFT3.D4FluxFirstExcitedNeutralBalance.first_profiles
