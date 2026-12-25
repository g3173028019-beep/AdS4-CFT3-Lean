import AdS4CFT3.D4FluxActualChargedHarmonicRank
import AdS4CFT3.D4FluxActualScalarLensRanks
import Mathlib.Data.Finsupp.Weight

/-! # Explicit charged scalar rank from true null monomial labels

Split the actual eight coordinate exponents into the four
positive and four negative null coordinates. Total degree
and actual Hopf weight become sum and difference of the two
true four-variable exponent degrees. A grade-zero shell
of total degree a+b, charge a−b is therefore exactly the
product of the two ordinary monomial exponent spaces.
The harmonic rank subtracts the (a−1,b−1) shell when both
degrees are positive. At either edge there is no lower shell.
This provides explicit binomial ranks for the actual scalar
residues used by the true TT tensor rank, with no SO(8)
branching or new representation assumption.
-/
noncomputable section
namespace AdS4CFT3.D4FluxActualScalarNullBidegreeCount
open D4FluxAmbientFormOscillator (Axis)
open D4FluxActualNullCoframeTransform (evenAxis oddAxis plane positive axis_cases
  plane_even plane_odd positive_even positive_odd weight_even weight_odd)
open D4FluxActualNullFormBasisCharge (polynomialWeight tensorWeight exteriorWeight)
open D4FluxActualNullFormGradedShell (ShellLabel)
open D4FluxActualChargedHarmonicRank (harmon harmonic_charge_rank)
open D4FluxActualFormHomogeneousShellRank (ExDegree)
set_option backward.isDefEq.respectTransparency false

def eo:Sum (Fin 4) (Fin 4)≃Axis where
  toFun:=Sum.elim evenAxis oddAxis
  invFun i:=if positive i then Sum.inl (plane i) else Sum.inr (plane i)
  left_inv:=by
    intro i
    rcases i with i|i
    · simp [positive_even,plane_even]
    · simp [positive_odd,plane_odd]
  right_inv:=by
    intro i
    have E:=axis_cases i
    by_cases h:positive i
    · simpa [h] using E
    · simpa [h] using E

abbrev Ex8:=Axis→₀ℕ
abbrev Ex4:=Fin 4→₀ℕ
def split (e:Ex8):Ex4×Ex4:=
  (Finsupp.equivFunOnFinite.symm (fun i=>e (evenAxis i)),
    Finsupp.equivFunOnFinite.symm (fun i=>e (oddAxis i)))
def join (p:Ex4×Ex4):Ex8:=Finsupp.equivFunOnFinite.symm
  (fun i=>if positive i then p.1 (plane i) else p.2 (plane i))
theorem join_split (e:Ex8):join (split e)=e:=by
  ext i
  have E:=axis_cases i
  by_cases h:positive i <;>simp [join,split,h] at * <;>rw [E]
theorem split_join (p:Ex4×Ex4):split (join p)=p:=by
  apply Prod.ext
  · ext i
    simp [split,join,positive_even,plane_even]
  · ext i
    simp [split,join,positive_odd,plane_odd]
def expEquiv:Ex8≃Ex4×Ex4 where
  toFun:=split
  invFun:=join
  left_inv:=join_split
  right_inv:=split_join
theorem degree_split (e:Ex8):e.degree=(split e).1.degree+(split e).2.degree:=by
  simp only [Finsupp.degree_eq_sum]
  rw [←Equiv.sum_comp eo (fun i:Axis=>e i),Fintype.sum_sum_type]
  rfl
theorem weight_split (e:Ex8):polynomialWeight e=((split e).1.degree:ℤ)-((split e).2.degree:ℤ):=by
  unfold polynomialWeight
  have E:(∑i∈e.support,(e i:ℤ)*D4FluxActualNullCoframeTransform.weight i)=
      ∑i:Axis,(e i:ℤ)*D4FluxActualNullCoframeTransform.weight i:=
    Finset.sum_subset (Finset.subset_univ _) (fun i _ h=>by simp [Finsupp.notMem_support_iff.mp h])
  rw [E,←Equiv.sum_comp eo (fun i:Axis=>(e i:ℤ)*D4FluxActualNullCoframeTransform.weight i),Fintype.sum_sum_type]
  simp only [eo,Equiv.coe_fn_mk,Sum.elim_inl,Sum.elim_inr,weight_even,weight_odd,mul_one,mul_neg,mul_neg_one,
    Finset.sum_neg_distrib,Finsupp.degree_eq_sum,split,
    Finsupp.coe_equivFunOnFinite_symm,Nat.cast_sum,sub_eq_add_neg]
theorem bidegrees {a b:ℕ} (e:Ex8) (hn:e.degree=a+b)
    (hq:polynomialWeight e=(a:ℤ)-(b:ℤ)):
    (split e).1.degree=a∧(split e).2.degree=b:=by
  have H:=degree_split e
  have Q:=weight_split e
  omega
abbrev ExDegree4 (a:ℕ):={e:Ex4//e.degree=a}
instance (a:ℕ):Fintype (ExDegree4 a):=Fintype.ofEquiv (Sym (Fin 4) a) (Sym.equivNatSum (Fin 4) a)
theorem count4 (a:ℕ):Fintype.card (ExDegree4 a)=(a+3).choose 3:=by
  let E:Sym (Fin 4) a≃ExDegree4 a:=Sym.equivNatSum (Fin 4) a
  rw [←Fintype.card_congr E,Sym.card_sym_eq_choose,Fintype.card_fin,
    show 4+a-1=a+3 by omega]
  simpa using (Nat.choose_symm (n:=a+3) (k:=a) (by omega)).symm

theorem shell_bidegree (a b:ℕ) (x:ShellLabel (a+b) 0 ((a:ℤ)-(b:ℤ))):
    (split x.1.1.1).1.degree=a∧(split x.1.1.1).2.degree=b:=by
  have H:x.1.2.1=∅:=Finset.card_eq_zero.mp x.1.2.2
  have Q:=x.2
  rw [tensorWeight,H,exteriorWeight,Finset.sum_empty,add_zero] at Q
  exact bidegrees _ x.1.1.2 Q
def shellEquiv (a b:ℕ):
    ShellLabel (a+b) 0 ((a:ℤ)-(b:ℤ))≃ExDegree4 a×ExDegree4 b where
  toFun x:=⟨⟨(split x.1.1.1).1,(shell_bidegree a b x).1⟩,
    ⟨(split x.1.1.1).2,(shell_bidegree a b x).2⟩⟩
  invFun x:=⟨(⟨join (x.1.1,x.2.1),by rw [degree_split,split_join,x.1.2,x.2.2]⟩,
    ⟨∅,rfl⟩),by rw [tensorWeight,exteriorWeight,Finset.sum_empty,add_zero,weight_split,split_join,x.1.2,x.2.2]⟩
  left_inv x:=by
    apply Subtype.ext
    apply Prod.ext
    · exact Subtype.ext (join_split x.1.1.1)
    · exact Subtype.ext (Finset.card_eq_zero.mp x.1.2.2).symm
  right_inv x:=by
    apply Prod.ext
    · exact Subtype.ext (congrArg Prod.fst (split_join (x.1.1,x.2.1)))
    · exact Subtype.ext (congrArg Prod.snd (split_join (x.1.1,x.2.1)))
theorem shell_count (a b:ℕ):
    Fintype.card (ShellLabel (a+b) 0 ((a:ℤ)-(b:ℤ)))=(a+3).choose 3*(b+3).choose 3:=by
  rw [Fintype.card_congr (shellEquiv a b),Fintype.card_prod,count4,count4]
theorem lower_shell_empty (a b:ℕ) (h:a=0∨b=0) (hn:2≤a+b):
    Fintype.card (ShellLabel (a+b-2) 0 ((a:ℤ)-(b:ℤ)))=0:=by
  suffices I:IsEmpty (ShellLabel (a+b-2) 0 ((a:ℤ)-(b:ℤ))) by
    letI := I
    exact Fintype.card_eq_zero
  refine ⟨fun x=>?_⟩
  have D:=degree_split x.1.1.1
  rw [x.1.1.2] at D
  have Q:=weight_split x.1.1.1
  have H:x.1.2.1=∅:=Finset.card_eq_zero.mp x.1.2.2
  have W:=x.2
  rw [tensorWeight,H,exteriorWeight,Finset.sum_empty,add_zero] at W
  rcases h with rfl|rfl <;>omega
theorem actual_bidegree_rank (a b:ℕ):
    Module.finrank ℂ (harmon (a+b) 0 ((a:ℤ)-(b:ℤ)))=
      (a+3).choose 3*(b+3).choose 3-(a+2).choose 3*(b+2).choose 3:=by
  rw [harmonic_charge_rank,shell_count]
  by_cases H:a=0∨b=0
  · by_cases K:a+b<2
    · rw [if_pos K]
      rcases H with rfl|rfl <;>simp [show (0+2:ℕ).choose 3=0 by decide]
    · rw [if_neg K,lower_shell_empty a b H (by omega)]
      rcases H with rfl|rfl <;>simp [show (0+2:ℕ).choose 3=0 by decide]
  · have A:0<a:=by omega
    have B:0<b:=by omega
    rw [if_neg (by omega:¬a+b<2)]
    have N:a+b-2=(a-1)+(b-1):=by omega
    have Q:((a:ℤ)-(b:ℤ))=(((a-1:ℕ):ℤ)-((b-1:ℕ):ℤ)):=by omega
    rw [N,Q,shell_count,show a-1+3=a+2 by omega,show b-1+3=b+2 by omega]
end AdS4CFT3.D4FluxActualScalarNullBidegreeCount
#print axioms AdS4CFT3.D4FluxActualScalarNullBidegreeCount.actual_bidegree_rank
