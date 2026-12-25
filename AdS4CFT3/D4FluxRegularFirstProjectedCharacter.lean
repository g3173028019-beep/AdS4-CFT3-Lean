import AdS4CFT3.D4FluxRegularFirstColorFactorization

/-! # Exact signed first subleading coefficient at arbitrary regular rank

The sum is over the *global* color-Gauss and total-degree selected
oscillator configurations with their Pauli signs. A unique excited
color is a theorem about this global spectrum, not an independent
product assumption. Each remaining color contributes its full
binary ground character, and the excited color contributes only the
two endpoints after the opposite-flavor fermion cancellation.
Groups of coincident nonzero flux require a nonabelian impurity
projection and are deliberately not treated as distinct colors. -/
noncomputable section
namespace AdS4CFT3.D4FluxRegularFirstProjectedCharacter
open D4FluxRankTwoGroundCharacter (chi dimension)
open D4FluxAbelianFirstFockSpace (Fock)
open D4FluxAbelianFirstIndexCharacter (amplitude)
open D4FluxAbelianFockLayer (Local ground_trace first_trace)
open D4FluxRegularFirstColorFactorization (Sector Choice Layer mark decompose)
def signed {N:ℕ} (r s:Fin N→ℂ) (f:Fin N→Fock):ℂ:=∏i,amplitude (r i) (s i) (f i)
def coefficient {N:ℕ} (p:Fin N→ℕ) (r s:Fin N→ℂ):ℂ:=∑f:Sector p,signed r s f.val
def selected {N:ℕ} (p:Fin N→ℕ) (r s:Fin N→ℂ) (j i:Fin N):ℂ:=
  if i=j then ((r i)^(p i+1)+(r i)⁻¹^(p i+1))*(s i+(s i)⁻¹) else chi (p i) (r i)
theorem local_factor {N:ℕ} (p:Fin N→ℕ) (r s:Fin N→ℂ) (nz:∀i,r i≠0) (j i:Fin N):
    (∑v:Local (p i) (mark i j),amplitude (r i) (s i) v.val)=selected p r s j i := by
  by_cases e:i=j
  · have d:mark i j=1:=by simp [mark,e]
    let h:Local (p i) (mark i j)≃Local (p i) 1:=Equiv.subtypeEquivRight (fun x=>by rw [d])
    letI:Fintype (Local (p i) 1):=Fintype.ofEquiv _ h
    have A:=(Equiv.sum_comp h (fun v:Local (p i) 1=>amplitude (r i) (s i) v.val)).trans (first_trace (p i) (nz i) (s i))
    change (∑v:Local (p i) (mark i j),amplitude (r i) (s i) (h v).val)=_
    simpa only [selected,e,ite_true] using A
  · have d:mark i j=0:=by simp [mark,e]
    let h:Local (p i) (mark i j)≃Local (p i) 0:=Equiv.subtypeEquivRight (fun x=>by rw [d])
    letI:Fintype (Local (p i) 0):=Fintype.ofEquiv _ h
    have A:=(Equiv.sum_comp h (fun v:Local (p i) 0=>amplitude (r i) (s i) v.val)).trans (ground_trace (p i) (r i) (s i))
    change (∑v:Local (p i) (mark i j),amplitude (r i) (s i) (h v).val)=_
    simpa only [selected,e,ite_false] using A
theorem formula {N:ℕ} (p:Fin N→ℕ) (r s:Fin N→ℂ) (nz:∀i,r i≠0):
    coefficient p r s=∑j,∏i,selected p r s j i := by
  rw [coefficient,←Equiv.sum_comp (decompose p) (fun f:Sector p=>signed r s f.val)]
  change (∑w:Choice p,∏i,amplitude (r i) (s i) (w.2 i).val)=_
  rw [Fintype.sum_sigma];apply Finset.sum_congr rfl;intro j _
  rw [←Fintype.prod_sum (fun i (v:Local (p i) (mark i j))=>amplitude (r i) (s i) v.val)];exact Finset.prod_congr rfl (fun i _=>local_factor p r s nz j i)
theorem isolated {N:ℕ} (p:Fin N→ℕ) (r s:Fin N→ℂ) (j:Fin N):
    (∏i,selected p r s j i)=((r j)^(p j+1)+(r j)⁻¹^(p j+1))*(s j+(s j)⁻¹)*
      ∏i∈Finset.univ.erase j,chi (p i) (r i) := by
  rw [←Finset.mul_prod_erase Finset.univ (selected p r s j) (Finset.mem_univ j)]
  simp only [selected,if_pos rfl];congr 1
  apply Finset.prod_congr rfl;intro i hi;rw [if_neg (Finset.mem_erase.mp hi).1]
theorem exact_coefficient {N:ℕ} (p:Fin N→ℕ) (r s:Fin N→ℂ) (nz:∀i,r i≠0):
    coefficient p r s=∑j,((r j)^(p j+1)+(r j)⁻¹^(p j+1))*(s j+(s j)⁻¹)*
      ∏i∈Finset.univ.erase j,chi (p i) (r i) := by
  rw [formula p r s nz];simp_rw [isolated]
theorem neutral_fugacities {N:ℕ} (p:Fin N→ℕ):
    coefficient p (fun _=>1) (fun _=>1)=4*∑j:Fin N,∏i∈Finset.univ.erase j,((p i+1:ℕ):ℂ) := by
  rw [exact_coefficient p _ _ (fun _=>one_ne_zero),Finset.mul_sum]
  apply Finset.sum_congr rfl;intro j _;simp [dimension] <;>ring_nf <;>simp
end AdS4CFT3.D4FluxRegularFirstProjectedCharacter
#print axioms AdS4CFT3.D4FluxRegularFirstProjectedCharacter.exact_coefficient
