import AdS4CFT3.MellinOddGravityBlock
import AdS4CFT3.MellinMixedKKThresholdChecks
/-! # Constructive odd-charge unprotected Einstein OPE, arbitrary twist and spin

No fitting or OPE tables. Standard [0040] block matching and the support
bound J≤n+2d at radial depth d are explicit physical inputs.
The true bulk coefficient, true lower blocks, and the normalization of
the collinear primary are separately known. Hence all coupled linear
equations can be solved in finite lexicographic order.  The resulting
numbers are weighted mixed tree insertions, not mixing eigenvalues. -/
namespace AdS4CFT3.MellinOddGravitySpectrum
open Real Finset MellinOddGravityBlock MellinOddGravityJetQ MellinOddGravityJets
noncomputable section
/-- Ratio to the signed scalar threshold G(b); both the source Q and every
off-diagonal block entry are executable over the rationals. -/
def solve (b r l:ℕ):ℚ:=
  (head b 0 0*Q b r (2*l)-
    (∑i:Fin r,∑j:Fin (l+(r-i.val)+1),solve b i j*block b i (2*j) (r-i) (2*l))-
    (∑j:Fin l,solve b r j*block b r (2*j) 0 (2*l)))/head b r (2*l)
termination_by (r,l)
decreasing_by
  all_goals first | apply Prod.Lex.left;exact Fin.is_lt _ | apply Prod.Lex.right;exact Fin.is_lt _
def coefficient (b r l:ℕ):ℝ:=MellinOddGravityThreshold.G b*(solve b r l:ℝ)
/-- The explicit conventional block expansion: lower-spin or lower-shell
entries use the genuine Mack kernels (not a free matrix), whereas the
on-diagonal primary has its standard radial normalization. -/
def Expansion (b:ℕ)(g:ℕ→ℕ→ℝ):Prop:=∀r l,src b r (2*l)=
    ((g r l*(head b r (2*l):ℝ):ℝ):ℂ)+
    (∑i:Fin r,∑j:Fin (l+(r-i.val)+1),(g i j:ℂ)*actual b i (2*j) (r-i) (2*l))+
    (∑j:Fin l,(g r j:ℂ)*actual b r (2*j) 0 (2*l))
theorem inferred (b:ℕ)(g:ℕ→ℕ→ℝ)(E:Expansion b g)(r l:ℕ):g r l=coefficient b r l:=by
  induction r using Nat.strong_induction_on generalizing l with
  | ind r ir=>
    induction l using Nat.strong_induction_on with
    | ind l il=>
      have e:=E r l
      rw [MellinOddGravityJetNorm.normalized,←zero_head] at e
      have h1:∀i:Fin r,∀j:Fin (l+(r-i.val)+1),g i j=coefficient b i j:=fun i j=>ir i i.isLt j
      have h2:∀j:Fin l,g r j=coefficient b r j:=fun j=>il j j.isLt
      simp only [h1,h2,MellinOddGravityBlock.measured] at e
      unfold coefficient at e ⊢
      rw [solve];push_cast at e ⊢
      have hp:((head b r (2*l):ℚ):ℂ)≠0:=by exact_mod_cast ((show 0<head b r (2*l) by exact_mod_cast head_pos b r (2*l))).ne'
      apply Complex.ofReal_inj.mp
      push_cast;field_simp [hp] 
      simp only [mul_assoc,←Finset.mul_sum] at e
      try simp only [mul_sub]
      linear_combination -e
/-- Exact coefficients from independent tree diagrams. -/
theorem finite_rows:
    solve 0 0 0=1 ∧ solve 0 0 1=5/3 ∧ solve 0 1 0=95/39 ∧
    solve 1 0 1=35/18 ∧ solve 1 1 0=700/153:=by
  have z (b:Fin 2):solve b 0 0=1:=by
    rw [solve];simp only [Fin.sum_univ_zero,sub_zero];fin_cases b <;>decide +kernel
  have j (b:Fin 2):solve b 0 1=(if b=0 then 5/3 else 35/18):=by
    rw [solve];simp only [Fin.sum_univ_zero,Fin.sum_univ_one,Fin.val_zero,sub_zero,z];fin_cases b <;>decide +kernel
  have r (b:Fin 2):solve b 1 0=(if b=0 then 95/39 else 700/153):=by
    rw [solve];simp only [Fin.sum_univ_zero,Fin.sum_univ_one,Fin.val_zero,Nat.sub_zero,Nat.zero_add,
      Fin.sum_univ_two,Fin.val_one,sub_zero,z,j]
    change (head b 0 0*Q b 1 0-(∑k:Fin 2,solve b 0 k*block b 0 (2*k) 1 0))/head b 1 0=_
    rw [Fin.sum_univ_two];simp only [Fin.val_zero,Fin.val_one,z,j];fin_cases b <;>decide +kernel
  exact ⟨z 0,j 0,r 0,j 1,r 1⟩
theorem crossed_check:coefficient 0 1 0= -18240/13 ∧
    (MellinOddMixedInversion.mixed 1=2*coefficient 0 1 0*MellinOddKKR4.ope 1 0/
       MellinEvenKKR4Physical.freeΓ (MellinOddKKR4.o 0) (MellinOddKKR4.o 1)+
       2*MellinOddGravityThreshold.G 1*MellinOddKKR4.ope 1 1/
       MellinEvenKKR4Physical.freeΓ (MellinOddKKR4.o 1) (MellinOddKKR4.o 1)):=by
  have v:coefficient 0 1 0= -18240/13:=by
    unfold coefficient;rw [MellinOddGravityThreshold.first_three.1,finite_rows.2.2.1];push_cast;norm_num
  exact ⟨v,(MellinMixedKKThresholdChecks.odd_second _).2 v⟩
#print axioms inferred
#print axioms crossed_check
end
end AdS4CFT3.MellinOddGravitySpectrum
