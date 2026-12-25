import AdS4CFT3.D4VacuumSpectralColorTags
import Mathlib.Algebra.Module.Submodule.Union

/-! # A spectral color calibration exists on the entire separated stratum

The raw Gram matrix of one brane determines that brane up to its unit phase,
including the zero brane. Thus every separated pair is distinguished by a
flavor component. Since there are finitely many colors over the infinite field
of complex numbers, a *single* flavor smearing discriminates all of them
simultaneously. No assumption of unequal radii or a special flavor component
is necessary, and the criterion fails precisely on the corresponding
enhanced strata. -/
noncomputable section
namespace AdS4CFT3.D4VacuumSeparatingFlavorSmear
open Complex
open D4CollectiveCSDiagonalVacua (V aligned)
open D4CollectiveHiggsGram (gap)
open D4VacuumSpectralColorTags (Smear level)
def gram (v:V):Smear:=fun a b=>v a*star (v b)
theorem component_norm {a b:V} (h:gram a=gram b) (i:Fin 4) : normSq (a i)=normSq (b i) := by
  apply Complex.ofReal_injective
  rw [D4CollectiveHiggsGram.star_norm,D4CollectiveHiggsGram.star_norm]
  simpa only [gram,mul_comm] using congrFun (congrFun h i) i

theorem gram_iff (a b:V) : gram a=gram b ↔ aligned a b := by
  constructor
  · intro h;by_cases az:a=0
    · subst a;have bz:b=0:=by
        funext i
        have eq:=component_norm h i
        simpa using eq.symm
      subst b;exact ⟨1,by simp,by simp⟩
    · obtain ⟨j,ha⟩:=D4CollectiveCSDiagonalVacua.nonzero_slot az
      have hb:b j≠0:=by intro z;have e:=component_norm h j;rw [z] at e;exact ha (by simpa using e)
      have bs:star (b j)≠0:=by simpa using hb
      refine ⟨star (a j)/star (b j),?_,?_⟩
      · have d:gram a j j=gram b j j:=congrFun (congrFun h j) j
        simp only [gram] at d
        rw [star_div₀,star_star,star_star];field_simp [hb,bs];linear_combination d
      · intro i
        have d:gram a i j=gram b i j:=congrFun (congrFun h i) j
        change a i*star (a j)=b i*star (b j) at d;field_simp [bs];linear_combination -d
  · rintro ⟨z,h,k⟩;funext i j
    change a i*star (a j)=b i*star (b j);rw [k,k,star_mul]
    calc
      _=(star z*z)*(a i*star (a j)) :=by rw [h,one_mul]
      _=_ :=by ring

theorem same_level (a b:V) (s:Smear) (h:gram a=gram b) : level s a=level s b := by
  change (∑i,∑j,s i j*gram a i j)=(∑i,∑j,s i j*gram b i j);rw [h]
def pick (a b:Fin 4):Smear:=fun i j=>if a=i ∧ b=j then 1 else 0
theorem chosen (a b:Fin 4) (v:V) : level (pick a b) v=gram v a b := by
  simp [level,pick,gram,ite_and,ite_mul,Finset.sum_ite_irrel]
def readLinear (v:V) : Smear→ₗ[ℂ]ℂ where
  toFun:=fun s=>level s v
  map_add' x y:=by simp [level,add_mul,Finset.sum_add_distrib]
  map_smul' c x:=by simp [level,Finset.mul_sum,mul_assoc]
def PairIndex (n:ℕ):= {p:Fin n×Fin n // p.1≠p.2}
instance (n:ℕ):Finite (PairIndex n):=inferInstanceAs (Finite {p:Fin n×Fin n // p.1≠p.2})
def contrast {n : ℕ} (v:Fin n→V) (p:PairIndex n):Smear→ₗ[ℂ]ℂ :=
  readLinear (v p.val.1)-readLinear (v p.val.2)
theorem separate {n : ℕ} (v:Fin n→V) (sep:∀i j,i≠j→gap (v i) (v j)≠0) :
    ∃s:Smear,Function.Injective (fun i=>level s (v i)) := by
  have hit (p:PairIndex n):∃s,contrast v p s≠0:=by
    have neq:gram (v p.val.1)≠gram (v p.val.2):=by
      intro e;exact sep _ _ p.property ((D4CollectiveHiggsGram.signature ..).mpr ((gram_iff ..).mp e))
    have d:∃a b,gram (v p.val.1) a b≠gram (v p.val.2) a b:=by
      by_contra! h;exact neq (funext fun a=>funext (h a))
    obtain ⟨a,b,ne⟩:=d
    refine ⟨pick a b,?_⟩
    change level (pick a b) (v p.val.1)-level (pick a b) (v p.val.2)≠0
    simpa only [chosen,sub_ne_zero] using ne
  obtain ⟨s,h⟩:=Module.Dual.exists_forall_ne_zero_of_forall_exists (contrast v) hit
  refine ⟨s,?_⟩;intro i j eq;by_contra ne
  have d:=h (⟨(i,j),ne⟩:PairIndex n)
  change level s (v i)-level s (v j)≠0 at d
  exact d (sub_eq_zero.mpr eq)

theorem exists_exactly {n : ℕ} (v:Fin n→V) :
    (∃s:Smear,Function.Injective (fun i=>level s (v i))) ↔ ∀i j,i≠j→gap (v i) (v j)≠0 := by
  refine ⟨?_,separate v⟩;rintro ⟨s,inj⟩ i j ij h
  have e:gram (v i)=gram (v j):=(gram_iff ..).mpr ((D4CollectiveHiggsGram.signature ..).mp h)
  exact ij (inj (same_level _ _ s e))

end AdS4CFT3.D4VacuumSeparatingFlavorSmear
#print axioms AdS4CFT3.D4VacuumSeparatingFlavorSmear.exists_exactly
