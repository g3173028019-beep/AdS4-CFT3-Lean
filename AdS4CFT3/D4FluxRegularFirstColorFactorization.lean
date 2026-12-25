import AdS4CFT3.D4FluxAbelianFockLayer
import AdS4CFT3.D4FluxFirstExcitedNeutralBalance

/-! # Deriving, not postulating, one excited color at regular flux

Distinct color eigenvalues leave no off-diagonal, derivative, or
adjoint-vector letters at the first relative index level. In the
remaining color oscillator array, Gauss is imposed in every
component and the *total* index degree is imposed just once.
These conditions force precisely one excited color, all others
being in their exact local ground occupations. This gives an actual
bijection, valid also for arbitrarily large N or zero colors. -/
noncomputable section
namespace AdS4CFT3.D4FluxRegularFirstColorFactorization
open D4FluxAbelianFirstFockSpace (Fock charge degree2)
open D4FluxAbelianFockLayer (excess graded Local ground first)
open D4FluxAllRankIndexLetterBound (Mode)
open D4FluxAllRankSignedIndexGround (Gauss Flux)
def legalRoots {N:ℕ} (xs:List (Mode N)):Prop:=∀b i j,Mode.vector b i j∈xs→i≠j
theorem survives {N:ℕ} {m:Flux N} (reg:Function.Injective m) {k:ℤ} {xs:List (Mode N)}
    (H:Gauss k m xs) (low:D4FluxFiniteRankIndexDispersion.excess m xs≤4) (roots:legalRoots xs):
    (∀b i j,Mode.vector b i j∉xs) ∧ (∀i j r f s v,Mode.matter i j r f s v∈xs→i=j ∧ s=0) := by
  have L:=low;rw [D4FluxFiniteRankIndexDispersion.excess_eq H] at L
  have close:=D4FluxInterstackFirstLevelBarrier.first_level_stays_in_blocks H (by omega)
  refine ⟨fun b i j h=>roots b i j h (reg (close _ h)),?_⟩
  intro i j r f s v h;exact ⟨reg (close _ h),(D4FluxFirstExcitedLetterContent.all_letters H low _ h).1.1⟩
def Normal {N:ℕ} (p:Fin N→ℕ) (f:Fin N→Fock):Prop:=(∀i,charge (f i)=p i) ∧ (∑i,excess (f i))=1
abbrev Sector {N:ℕ} (p:Fin N→ℕ):={f:Fin N→Fock//Normal p f}
theorem total_degree {N:ℕ} (p:Fin N→ℕ) (f:Fin N→Fock):Normal p f ↔
    (∀i,charge (f i)=p i) ∧ (∑i,degree2 (f i))=(∑i,p i)+2 := by
  unfold Normal
  constructor <;>rintro ⟨h,g⟩ <;>have G (i:Fin N):degree2 (f i)=p i+2*excess (f i):=graded (h i)
  · exact ⟨h,by simp_rw [G,Finset.sum_add_distrib,←Finset.mul_sum,g];omega⟩
  · simp_rw [G,Finset.sum_add_distrib,←Finset.mul_sum] at g;exact ⟨h,by omega⟩
def mark {N:ℕ} (i j:Fin N):ℕ:=if i=j then 1 else 0
theorem single {N:ℕ} {f:Fin N→ℕ} (one:(∑i,f i)=1):∃j:Fin N,∀i,f i=mark i j := by
  let d:Fin N→₀ℕ:=Finsupp.equivFunOnFinite.symm f
  have h:d.sum (fun _ n=>n)=1:=by simpa [Finsupp.sum_fintype,d] using one
  obtain ⟨j,h⟩:=(Finsupp.sum_eq_one_iff d).mp h
  refine ⟨j,fun i=>?_⟩
  have e:=DFunLike.congr_fun h i;simpa [d,mark,Finsupp.single_apply,eq_comm] using e
abbrev Layer {N:ℕ} (p:Fin N→ℕ) (j:Fin N):=(i:Fin N)→Local (p i) (mark i j)
abbrev Choice {N:ℕ} (p:Fin N→ℕ):=Σj:Fin N,Layer p j
def assemble {N:ℕ} (p:Fin N→ℕ) (w:Choice p):Sector p:=
  ⟨fun i=>(w.2 i).val,fun i=>(w.2 i).property.1,by
    simp_rw [fun i=>(w.2 i).property.2];simp [mark]⟩
theorem injective {N:ℕ} (p:Fin N→ℕ):Function.Injective (assemble p) := by
  rintro ⟨i,f⟩ ⟨j,g⟩ e
  have E:∀k,(f k).val=(g k).val:=fun k=>congrFun (congrArg Subtype.val e) k
  have ij:i=j:=by
    by_contra ne
    have a:=(f i).property.2;have b:=(g i).property.2;rw [E i] at a;simp [mark,ne] at a b;omega
  subst j;congr 1;funext k;exact Subtype.ext (E k)
theorem surjective {N:ℕ} (p:Fin N→ℕ):Function.Surjective (assemble p) := by
  rintro ⟨f,h,g⟩;obtain ⟨j,e⟩:=single g
  exact ⟨⟨j,fun i=>⟨f i,h i,e i⟩⟩,rfl⟩
def decompose {N:ℕ} (p:Fin N→ℕ):Choice p≃Sector p:=Equiv.ofBijective _ ⟨injective p,surjective p⟩
instance leaf {N:ℕ} (p:Fin N→ℕ) (i j:Fin N):Fintype (Local (p i) (mark i j)):=by
  by_cases e:i=j
  · rw [mark,if_pos e];exact Fintype.ofEquiv _ (first (p i)).symm
  · rw [mark,if_neg e];exact Fintype.ofEquiv _ (ground (p i))
instance finite {N:ℕ} (p:Fin N→ℕ):Fintype (Sector p):=Fintype.ofEquiv _ (decompose p)
end AdS4CFT3.D4FluxRegularFirstColorFactorization
#print axioms AdS4CFT3.D4FluxRegularFirstColorFactorization.decompose
