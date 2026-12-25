import AdS4CFT3.D4FluxUnitaryBlockDenominator

/-! # Fundamental multiplication rule for the unbroken unitary gauge block

Multiplying an alternating compact-color character by Tr U shifts
one integer highest weight by one. Equal rows annihilate a term as
a determinant identity *before* the integral. This proves a Pieri
matrix element for all integral highest weights, and the mesonic
pairing ∫ρ |Tr U|²=n! on the actual index torus at every n≥1.
No division by a character or formal genericity of the angles. -/
noncomputable section
namespace AdS4CFT3.D4FluxUnitaryFundamentalPieri
open MeasureTheory
open scoped ComplexConjugate
open D4FluxResidualWeylAlternant (Cartan Charge Perm permute alt sgn staircase wave matrix regular orthogonality)
open D4FluxIndexHaarProjection (atom at_atom character char_add probability)
open D4FluxUnitaryBlockDenominator (block fourier block_integral)
def fundamental {n:ℕ} (x:Cartan n):ℂ:=∑j,wave (x j)
def raise {n:ℕ} (c:Charge n) (i:Fin n):Charge n:=c+atom i 1
theorem commute {n:ℕ} (p:Perm n) (c:Charge n) (i:Fin n):
    permute (raise c (p i)) p=permute c p+atom i 1 := by
  funext j;simp [permute,raise,atom,Pi.single_apply,p.injective.eq_iff]
theorem one_box {n:ℕ} (c:Charge n) (x:Cartan n):fundamental x*alt c x=∑i,alt (raise c i) x := by
  calc
    _=∑p:Perm n,∑j:Fin n,sgn p*(character (permute c p) x*wave (x j)):=by
      rw [mul_comm];simp only [fundamental,alt,Finset.sum_mul,Finset.mul_sum,mul_assoc];exact Finset.sum_comm
    _=∑p:Perm n,∑j:Fin n,sgn p*character (permute (raise c (p j)) p) x:=by simp only [commute,char_add,at_atom,wave]
    _=∑p:Perm n,∑j:Fin n,sgn p*character (permute (raise c j) p) x:=by
      apply Finset.sum_congr rfl;intro p _;exact Equiv.sum_comp p (fun j=>sgn p*character (permute (raise c j) p) x)
    _=_:=Finset.sum_comm
theorem repeated {n:ℕ} (c:Charge n) {i j:Fin n} (N:i≠j) (E:c i=c j) (x:Cartan n):alt c x=0 := by
  rw [matrix];apply Matrix.det_zero_of_row_eq N;funext h;change RankOneBF.ch (c i) (x h)=RankOneBF.ch (c j) (x h);rw [E]
theorem monotone_raise {n:ℕ} (c:Charge n) (C:StrictMono c) (u:Fin n):Monotone (raise c u):=by
  intro i j h;rcases eq_or_lt_of_le h with e|e
  · rw [e]
  · have H:=C e
    simp only [raise,Pi.add_apply,atom,Pi.single_apply];split_ifs <;>omega
theorem distinct_or_zero {n:ℕ} (c:Charge n) (M:Monotone c):
    StrictMono c ∨ ∀x:Cartan n,alt c x=0 := by
  by_cases H:Function.Injective c
  · left;intro i j ij;exact lt_of_le_of_ne (M ij.le) (H.ne ij.ne)
  · right
    simp only [Function.Injective,not_forall] at H
    obtain ⟨i,j,h⟩:=H;push_neg at h
    exact repeated c h.2 h.1
theorem weak {n:ℕ} (c d:Charge n) (C:Monotone c) (D:StrictMono d):
    (∫x,alt c x*conj (alt d x) ∂probability (Fin n))=if c=d then (n.factorial:ℂ) else 0 := by
  by_cases S:StrictMono c
  · exact orthogonality c d S D
  · have z:∀x,alt c x=0:=(distinct_or_zero c C).resolve_left S
    have n:c≠d:=by rintro rfl;exact S D
    simp [z,n]
theorem alt_integrable {n:ℕ} (c d:Charge n):
    Integrable (fun x:Cartan n=>alt c x*conj (alt d x)) (probability (Fin n)) := by
  simp_rw [D4FluxResidualWeylAlternant.amp];apply integrable_finsetSum;intro u _
  exact (D4FluxIndexHaarProjection.integrable _).const_mul _
theorem transition {n:ℕ} (c d:Charge n) (C:StrictMono c) (D:StrictMono d):
    (∫x,fundamental x*alt c x*conj (alt d x) ∂probability (Fin n))=
       ∑i:Fin n,if raise c i=d then (n.factorial:ℂ) else 0 := by
  simp_rw [one_box,Finset.sum_mul]
  rw [integral_finsetSum _ (fun i _=>alt_integrable (raise c i) d)]
  simp_rw [weak _ d (monotone_raise c C _) D]
def top (n:ℕ):Charge (n+1):=raise (staircase (n+1)) (Fin.last n)
theorem top_regular (n:ℕ):StrictMono (top n) := by
  intro i j h;have H:i.val<j.val:=h
  have n:i≠Fin.last n:=fun e=>not_lt_of_ge (Fin.le_last j) (e ▸ h)
  simp only [top,raise,Pi.add_apply,atom,Pi.single_eq_of_ne n,staircase,add_zero,Pi.single_apply];split_ifs <;>omega
theorem lower_zero {n:ℕ} {i:Fin (n+1)} (N:i≠Fin.last n) (x:Cartan (n+1)):alt (raise (staircase (n+1)) i) x=0:=by
  have lt:i.val<n:=by have h:=i.isLt;have g:i.val≠n:=fun e=>N (Fin.ext e);omega
  let j:Fin (n+1):=⟨i.val+1,by omega⟩
  have ne:j≠i:=by intro e;have h:=congrArg Fin.val e;change i.val+1=i.val at h;omega
  apply repeated _ ne.symm
  simp [raise,staircase,atom,ne,Pi.single_eq_of_ne,j]
theorem fundamental_wave (n:ℕ) (x:Cartan (n+1)):
    fundamental x*alt (staircase (n+1)) x=alt (top n) x := by
  rw [one_box,Finset.sum_eq_single (Fin.last n)]
  · rfl
  · intro i _ h;exact lower_zero h x
  · simp
theorem meson (n:ℕ):
    (∫x:Cartan (n+1),block x*(fundamental x*conj (fundamental x)) ∂probability (Fin (n+1)))=((n+1).factorial:ℂ) := by
  have E (x:Cartan (n+1)):block x*(fundamental x*conj (fundamental x))=alt (top n) x*conj (alt (top n) x):=by
    rw [←fundamental_wave,D4FluxUnitaryBlockDenominator.fourier,map_mul];ring
  simp_rw [E];simpa using orthogonality (top n) (top n) (top_regular n) (top_regular n)
end AdS4CFT3.D4FluxUnitaryFundamentalPieri
#print axioms AdS4CFT3.D4FluxUnitaryFundamentalPieri.transition
#print axioms AdS4CFT3.D4FluxUnitaryFundamentalPieri.meson
