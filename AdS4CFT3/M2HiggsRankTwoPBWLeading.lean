import AdS4CFT3.MesonPBW
import Mathlib.Algebra.Polynomial.Degree.Lemmas
/-! # Exact top polynomial and shift for every ordered rank-two moment word
The reduction works inside the archive's faithful microscopic shift
model. Its diagonal coordinate H is polynomial and does not have to
be treated as a point of a semiclassical saddle. Each F contributes
two H powers and the actual leading coefficient −1/4. -/
noncomputable section
namespace AdS4CFT3.M2HiggsRankTwoPBW
open MesonShiftTrace MesonTraceAlgebra MesonPBW Polynomial Letter
open scoped Polynomial

def xInc:Letter→ℕ | .h=>1 | .e=>2 | .f=>0
def yInc:Letter→ℕ | .h=>1 | .e=>0 | .f=>2
def weightInc:Letter→ℝ | .f=> -1/4 | _=>1

def xDeg (w:List Letter):ℕ:=(w.map xInc).sum
def yDeg (w:List Letter):ℕ:=(w.map yInc).sum
def topFactor (w:List Letter):ℝ:=(w.map weightInc).prod

theorem translated_degree (j:ℤ)(p:ℝ[X]):(translate j p).natDegree=p.natDegree:=by
  rw [translate,natDegree_comp,natDegree_X_add_C,mul_one]
theorem translated_leader (j:ℤ)(p:ℝ[X]):(translate j p).leadingCoeff=p.leadingCoeff:=by
  unfold translate;rw [leadingCoeff_comp (by rw [natDegree_X_add_C];decide),leadingCoeff_X_add_C,one_pow,mul_one]

theorem quadratic_leader (l:ℝ):(quad l).natDegree=2 ∧ (quad l).leadingCoeff= -1/4:=by
  have hc:(quad l).coeff 2= -1/4:=by
    unfold quad minus
    generalize l^2-1=c
    rw [show (2:ℝ[X])=C (2:ℝ) from (map_ofNat (C:ℝ→+*ℝ[X]) 2).symm]
    norm_num [coeff_C_mul,coeff_C_mul_X,coeff_X_pow,coeff_C,coeff_X]
  have hne:(quad l).coeff 2≠0:=by rw [hc];norm_num
  have lower:=le_natDegree_of_ne_zero hne
  have upper:(quad l).natDegree≤2:=by unfold quad minus;compute_degree
  have d:(quad l).natDegree=2:=by omega
  exact ⟨d,by rw [Polynomial.leadingCoeff,d,hc]⟩

theorem single_top (l:ℝ)(a:Letter):
    (MesonShiftTrace.factor l a).2≠0 ∧ (MesonShiftTrace.factor l a).2.natDegree=yInc a ∧ (MesonShiftTrace.factor l a).2.leadingCoeff=weightInc a ∧
    2*(MesonShiftTrace.factor l a).1+(xInc a:ℤ)=(yInc a:ℤ):=by
  cases a with
  | h=>simp [MesonShiftTrace.factor,weightInc,xInc,yInc]
  | e=>norm_num [MesonShiftTrace.factor,weightInc,xInc,yInc]
  | f=>exact ⟨quad_nonzero l,(quadratic_leader l).1,(quadratic_leader l).2,by norm_num [MesonShiftTrace.factor,xInc,yInc]⟩

/-- No leading cancellation can occur in any single ordered word,
including at exceptional central character and at the critical c.
Cancellation in a linear combination is not ruled out. -/
theorem ordered_word_top (l:ℝ)(w:List Letter):
    (word l w).2≠0 ∧ (word l w).2.natDegree=yDeg w ∧ (word l w).2.leadingCoeff=topFactor w ∧
    2*(word l w).1+(xDeg w:ℤ)=(yDeg w:ℤ):=by
  induction w with
  | nil=>simp [word,xDeg,yDeg,topFactor]
  | cons a w ih=>
    obtain ⟨n,d,c,e⟩:=single_top l a
    obtain ⟨n',d',c',e'⟩:=ih
    simp only [word,compose,xDeg,yDeg,topFactor,List.map_cons,List.sum_cons,List.prod_cons,Nat.cast_add]
    refine ⟨mul_ne_zero n (translate_nonzero _ n'),?_,?_,?_⟩
    · rw [natDegree_mul n (translate_nonzero _ n'),translated_degree,d,d'];rfl
    · rw [leadingCoeff_mul,translated_leader,c,c'];rfl
    · change 2*((MesonShiftTrace.factor l a).1+(word l w).1)+((xInc a:ℤ)+(xDeg w:ℤ))=(yInc a:ℤ)+(yDeg w:ℤ)
      omega

theorem total_cover_degree (w:List Letter):xDeg w+yDeg w=2*w.length:=by
  induction w with
  | nil=>rfl
  | cons a w ih=>
    have e:xInc a+yInc a=2:=by cases a<;>rfl
    change (xInc a+xDeg w)+(yInc a+yDeg w)=2*(w.length+1);omega

theorem shift_from_symbol (l:ℝ)(w:List Letter):
    (word l w).1+(w.length:ℤ)=(yDeg w:ℤ) ∧ (w.length:ℤ)-(word l w).1=(xDeg w:ℤ):=by
  have p:=(ordered_word_top l w).2.2.2
  have q:=total_cover_degree w
  omega

#print axioms ordered_word_top
#print axioms shift_from_symbol
end AdS4CFT3.M2HiggsRankTwoPBW

