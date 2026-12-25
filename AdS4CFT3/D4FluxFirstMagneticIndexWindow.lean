import AdS4CFT3.D4FluxIndexPerturbativeWindow

/-! # Exactly three possible magnetic backgrounds through the first monopole window

At arbitrary nonempty finite rank and positive level k, suppose
D<2k and D<k+4 in twice-index grading. The infinite pair of GNO
sums collapses all the way to the zero background and a single
positive or negative unit flux, both nodes matched. The residual
Weyl factors of each term are untouched; in particular picking one
color does not introduce a spurious factor of N. -/
noncomputable section
namespace AdS4CFT3.D4FluxFirstMagneticIndexWindow
open D4FluxNonabelianOrdinaryIndexShell (Flux)
open D4FluxNonabelianHolonomyShell (projected)
open D4FluxNonabelianMagneticWindow (size)
open D4FluxCompleteIndexFiniteSum
open D4FluxIndexPerturbativeWindow (high_cost diagonal matched_cost)
def up (n:ℕ):Flux (n+1):=Pi.single 0 1
def down (n:ℕ):Flux (n+1):=Pi.single (Fin.last n) (-1)
theorem positive_ordered (n:ℕ):Antitone (up n):=by
  intro i j h
  by_cases J:j=0
  · subst j;have E:i=0:=le_antisymm h (Fin.zero_le _);subst i;rfl
  · simp [up,Pi.single_apply,J,Ne.symm J];split_ifs <;>norm_num
theorem negative_ordered (n:ℕ):Antitone (down n):=by
  intro i j h
  by_cases I:i=Fin.last n
  · subst i;have E:j=Fin.last n:=le_antisymm (Fin.le_last _) h;subst j;rfl
  · simp [down,Pi.single_apply,I,Ne.symm I];split_ifs <;>norm_num
theorem up_charge (n:ℕ):(∑i,up n i)=1:=by simp [up,Pi.single_apply]
theorem down_charge (n:ℕ):(∑i,down n i)= -1:=by simp [down,Pi.single_apply]
theorem different (n:ℕ):up n≠down n ∧ up n≠0 ∧ down n≠0 := by
  have u:=up_charge n;have d:=down_charge n
  refine ⟨?_,?_,?_⟩
  · intro e;rw [e] at u;omega
  · intro e;rw [e] at u;simp at u
  · intro e;rw [e] at d;simp at d
theorem sparse {n:ℕ} (m:Flux n) (B:size m≤1):
    m=0 ∨ ∃i:Fin n,m=Pi.single i 1 ∨ m=Pi.single i (-1) := by
  classical
  by_cases H:m=0
  · exact Or.inl H
  right;obtain ⟨i,I⟩:=Function.ne_iff.mp H
  change m i≠0 at I;refine ⟨i,?_⟩
  have p:1≤|m i|:=by have :=abs_pos.mpr I;omega
  let S:=Finset.univ.erase i
  have E:|m i|+(∑j∈S,|m j|)=size m:=Finset.add_sum_erase _ (fun j=>|m j|) (Finset.mem_univ i)
  have g:0≤∑j∈S,|m j|:=Finset.sum_nonneg (fun _ _=>abs_nonneg _)
  have a:|m i|=1:=by omega
  have replace:m=Pi.single i (m i):=by
    funext j;by_cases e:j=i
    · subst j;simp
    · have l:|m j|≤∑j∈S,|m j|:=Finset.single_le_sum (f:=fun j=>|m j|) (fun j _=>abs_nonneg (m j)) (Finset.mem_erase.mpr ⟨e,Finset.mem_univ _⟩)
      simp only [Pi.single_eq_of_ne e];have a':|m j|=0:=by have h:=abs_nonneg (m j);omega
      exact abs_eq_zero.mp a'
  rcases le_or_gt 0 (m i) with t|t
  · have e:m i=1:=by simpa [abs_of_nonneg t] using a
    exact Or.inl (replace.trans (congrArg (Pi.single i) e))
  · have e:m i= -1:=by rw [abs_of_neg t] at a;omega
    exact Or.inr (replace.trans (congrArg (Pi.single i) e))
theorem ordered_unit {n:ℕ} {m:Flux (n+1)} (M:Antitone m) (B:size m≤1):m=0 ∨ m=up n ∨ m=down n := by
  rcases sparse m B with h|⟨i,h|h⟩
  · exact Or.inl h
  · right;left;have I:i=0:=by
      by_contra ne;have H:=M (Fin.zero_le i);rw [h] at H;simp [Pi.single_apply,ne,Ne.symm ne] at H
    simpa [up,I] using h
  · right;right;have I:i=Fin.last n:=by
      by_contra ne;have H:=M (Fin.le_last i);rw [h] at H;simp [Pi.single_apply,ne,Ne.symm ne] at H
    simpa [down,I] using h
def first (n:ℕ):Finset (Sector (n+1)):={(0,0),(up n,up n),(down n,down n)}
theorem admitted {n:ℕ} (k D:ℕ) [NeZero k] (K:D<2*k) (L:D<k+4) (r s:ℂ) (z:Sector (n+1))
    (H:summand D k r s z≠0):z∈first n := by
  have diag:z.1=z.2:=by by_contra ne;exact H (high_cost D k r s z L ne)
  rcases z with ⟨m,t⟩;change m=t at diag;subst t
  unfold summand at H;split at H
  · rename_i M
    have B:=matched_cost D k m r s H
    have l:size m≤1:=by
      by_contra! e;have j:=mul_le_mul_of_nonneg_left (show 2≤size m by omega) (Nat.cast_nonneg k:0≤(k:ℤ));omega
    have o:Antitone m:=M.1
    rcases ordered_unit (m:=m) o l with h|h|h <;>subst m <;>simp [first]
  · contradiction
theorem three_sectors (n k D:ℕ) [NeZero k] (K:D<2*k) (L:D<k+4) (r s:ℂ):
    full (n+1) k D r s=
    projected D k (0:Flux (n+1)) 0 r s+projected D k (up n) (up n) r s+projected D k (down n) (down n) r s := by
  classical
  have h:full (n+1) k D r s=∑z∈first n,summand D k r s z:=by
    apply tsum_eq_sum;intro z nz;by_contra H;exact nz (admitted k D K L r s z H)
  rw [h];have e:=different n
  have O:Antitone (0:Flux (n+1)):=antitone_const
  simp [first,summand,Prod.ext_iff,e.1,e.2.1,e.2.2,Ne.symm e.1,Ne.symm e.2.1,Ne.symm e.2.2,
    O,positive_ordered,negative_ordered,diagonal,add_assoc]
end AdS4CFT3.D4FluxFirstMagneticIndexWindow
#print axioms AdS4CFT3.D4FluxFirstMagneticIndexWindow.three_sectors
