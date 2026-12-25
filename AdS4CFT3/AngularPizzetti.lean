import AdS4CFT3.HarmonicNorm
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
/-! Pizzetti trace identity for the genuine round-sphere probability
integral of polynomials in four complex coordinates. The proof uses the
independently verified angular moments, and does not postulate a Wick rule. -/
noncomputable section
namespace AdS4CFT3.AngularPizzetti
open ABJM HarmonicNorm MvPolynomial Gravity
open scoped ComplexConjugate
abbrev P:=MixedPolynomial
def kernel (a b:Row):ℂ:=if a=b then (moment a:ℂ) else 0

def mean : P→ₗ[ℂ]ℂ:=(Finsupp.linearCombination ℂ (fun e:MixedExp=>kernel (leftExp e) (rightExp e))).comp
  (AddMonoidAlgebra.coeffLinearEquiv ℂ).toLinearMap

theorem monomial_mean (e:MixedExp) (c:ℂ) : mean (monomial e c)=c*kernel (leftExp e) (rightExp e):=by
  change Finsupp.linearCombination ℂ _ (Finsupp.single e c)=_
  rw [Finsupp.linearCombination_single];rfl

theorem integral (p:P) : sphereMean (fun s:SevenSphere=>mixedEval (fun i=>s.val i) p)=mean p := by
  classical
  have sg (a b:Row):sphereMean (overlap a b)=kernel a b:=by
    have z (s:SevenSphere):overlap 0 0 s=1:=by simp [overlap,mon]
    simpa only [z,map_one,mul_one,gramEntry,add_zero,zero_add,kernel] using sphere_gram a b 0 0
  conv_rhs => rw [p.as_sum,map_sum]
  simp_rw [mixedEval_expand]
  rw [sphereMean_sum p.support (fun e s=>p.coeff e*overlap (leftExp e) (rightExp e) s) (fun e _=>continuous_const.mul (overlap_continuous _ _))]
  apply Finset.sum_congr rfl;intro e he
  rw [sphereMean_smul,sg,monomial_mean]

def lower (a:Row) (i:Fin 4):Row:=fun j=>if j=i then a j-1 else a j

theorem weight_step (a:Row) (i:Fin 4) (h:0<a i) : weight a=weight (lower a i)+1 := by
  have e:a=lower a i+atom i:=by ext j;by_cases hj:j=i <;> simp [lower,atom,hj] <;> omega
  calc
    weight a=weight (lower a i+atom i):=congrArg weight e
    _=weight (lower a i)+1:=by rw [weight_add,weight_atom]

theorem fact_lower {I:Type*} [Fintype I] [DecidableEq I] (a:I→ℕ) (i:I) (h:0<a i) :
    (∏ j,(a j).factorial:ℝ)=(a i:ℝ)* ∏ j: I, ((if j=i then a j-1 else a j).factorial:ℝ) := by
  have fac : ((a i).factorial:ℝ)=(a i:ℝ)*((a i-1).factorial:ℝ):=by
    have he:a i=(a i-1)+1:=by omega
    have e:=Nat.factorial_succ (a i-1)
    rw [←he] at e;exact_mod_cast e
  rw [←Finset.mul_prod_erase Finset.univ (fun j=>(a j).factorial: I→ℝ) (Finset.mem_univ i),
      ←Finset.mul_prod_erase Finset.univ (fun j=>((if j=i then a j-1 else a j).factorial:ℝ)) (Finset.mem_univ i)]
  simp only [if_pos rfl,fac,mul_assoc];congr 2
  apply Finset.prod_congr rfl;intro j hj;rw [if_neg (Finset.ne_of_mem_erase hj)]

theorem moment_lower (a:Row) (i:Fin 4) (h:0<a i) :
    (a i:ℝ)*moment (lower a i)=(weight a+3)*moment a := by
  have wf:=weight_step a i h
  have fac : multiFact a=(a i:ℝ)*multiFact (lower a i):=fact_lower a i h
  have fe : ((weight a+3).factorial:ℝ)=((weight a:ℝ)+3)*((weight (lower a i)+3).factorial:ℝ):=by
    have he:weight a+3=(weight (lower a i)+3)+1:=by omega
    have e:=Nat.factorial_succ (weight (lower a i)+3)
    rw [←he] at e;exact_mod_cast e
  rw [moment,moment,fac,fe];have hpos:(0:ℝ)<weight a+3:=by positivity
  field_simp <;> ring

theorem kernel_lower (a b:Row) (i:Fin 4) :
    ((a i:ℂ)*b i)*kernel (lower a i) (lower b i)=(a i:ℂ)*(weight a+3)*kernel a b := by
  by_cases eq:a=b
  · subst b;simp only [kernel,if_pos rfl,if_true]
    have e:=moment_lower a i
    by_cases hz:a i=0
    · simp [hz]
    · have h:0<a i:=Nat.pos_of_ne_zero hz
      have ec:(a i:ℂ)*(moment (lower a i):ℂ)=(weight a+3:ℂ)*(moment a:ℂ):=by exact_mod_cast e h
      linear_combination (a i:ℂ)*ec
  · rw [kernel, kernel,if_neg eq,mul_zero]
    by_cases ha:a i=0
    · simp [ha]
    by_cases hb:b i=0
    · simp [hb]
    have ne:lower a i ≠ lower b i:=by
      intro he;apply eq;funext j;have hj:=congrFun he j
      by_cases ej:j=i <;> simp [lower,ej] at hj ⊢ <;> omega
    simp [ne]

def drop (e:MixedExp) (i:Fin 4):MixedExp:=e-Finsupp.single (.inr i) 1-Finsupp.single (.inl i) 1
theorem drop_left (e:MixedExp) (i:Fin 4):leftExp (drop e i)=lower (leftExp e) i:=by
  ext j;by_cases h:j=i
  · subst j;simp [drop,lower,leftExp,Finsupp.single_apply]
  · simp [drop,lower,leftExp,Finsupp.single_apply,h,Ne.symm h]
theorem drop_right (e:MixedExp) (i:Fin 4):rightExp (drop e i)=lower (rightExp e) i:=by
  ext j;by_cases h:j=i
  · subst j;simp [drop,lower,rightExp,Finsupp.single_apply]
  · simp [drop,lower,rightExp,Finsupp.single_apply,h,Ne.symm h]

theorem trace_monomial (e:MixedExp) (c:ℂ):
    mean (mixedTrace (monomial e c))=
      ((weight (leftExp e):ℂ)*(weight (leftExp e)+3))*mean (monomial e c) := by
  classical
  rw [mixedTrace_apply,map_sum,monomial_mean]
  have hi (i:Fin 4):mean (pderiv (.inl i) (pderiv (.inr i) (monomial e c)))=
      (leftExp e i:ℂ)*((weight (leftExp e)+3)*c*kernel (leftExp e) (rightExp e)):=by
    rw [pderiv_monomial,pderiv_monomial,monomial_mean,←drop,drop_left,drop_right]
    simp only [Finsupp.tsub_apply,Finsupp.single_eq_of_ne (by simp:(Sum.inl i:MixedIndex)≠Sum.inr i),tsub_zero]
    change (c*(rightExp e i:ℂ)*(leftExp e i:ℂ))*_=_
    linear_combination c * kernel_lower (leftExp e) (rightExp e) i
  simp_rw [hi];rw [←Finset.sum_mul];simp only [weight,Nat.cast_sum];ring

theorem trace_identity {n m:ℕ} {p:P} (h:p∈biSpace n m):
    mean (mixedTrace p)=((n:ℂ)*(n+3))*mean p := by
  classical
  have w (e:MixedExp) (he:e∈p.support):weight (leftExp e)=n:=by
    have hh:=h (mem_support_iff.mp he);rw [biWeight_eq] at hh
    simpa [weight,leftExp,Finsupp.degree_eq_sum,splitExponent] using congrArg Prod.fst hh
  conv_lhs => rw [p.as_sum,map_sum,map_sum]
  conv_rhs => rw [p.as_sum,map_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl; intro e he; rw [trace_monomial,w e he]


theorem trace_homogeneous {n:ℕ} {p:P} (h:p.IsHomogeneous (n+n)):
    mean (mixedTrace p)=((n:ℂ)*(n+3))*mean p := by
  classical
  conv_lhs => rw [p.as_sum,map_sum,map_sum]
  conv_rhs => rw [p.as_sum,map_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl;intro e he;rw [trace_monomial,monomial_mean]
  by_cases eq:leftExp e=rightExp e
  · have deg:e.degree=n+n:=by rw [Finsupp.degree_eq_weight_one];exact h (mem_support_iff.mp he)
    have w:e.degree=weight (leftExp e)+weight (rightExp e):=by
      rw [Finsupp.degree_eq_sum,Fintype.sum_sum_type];rfl
    rw [eq] at w
    rw [show weight (leftExp e)=n by rw [eq]; omega]
  · simp [kernel,eq]

end AdS4CFT3.AngularPizzetti
#print axioms AdS4CFT3.AngularPizzetti.trace_identity

