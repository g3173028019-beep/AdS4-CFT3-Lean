import AdS4CFT3.TwistedABJMFiniteDirectedCollisionCycle
/-! # Generic principal-angle finite collision cycles use all four flavors
Every directed singular cycle multiplies successive holonomies by
exp(-2πiθ_a). At positive balanced angle fractions, its total winding
is a positive integer. Under rational independence of 1,θ₀,θ₁,θ₂,
its four label counts are equal. Therefore every singular finite
limiting configuration admits a genuine closed collision word with
one or more complete sets of all four chirals and length 4m≤2N.
The result does not classify branched components or Weyl collisions. -/
noncomputable section
open scoped Classical
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Finset
variable {J:Type*}[Fintype J][DecidableEq J]

def labelCount (l:ℕ)(labels:ℕ→Fin 4)(a:Fin 4):ℕ:=((range l).filter (fun n=>labels n=a)).card

theorem label_count_sum(l:ℕ)(labels:ℕ→Fin 4):
    ∑a:Fin 4,labelCount l labels a=l:=by
  simpa [labelCount] using (sum_fiberwise (range l) labels (fun _=>1:ℕ→ℕ))

theorem label_word_product(l:ℕ)(labels:ℕ→Fin 4)(Y:Flavors):
    (∏n∈range l,Y (labels n))=∏a:Fin 4,(Y a)^(labelCount l labels a):=by
  simpa [labelCount,prod_const] using (prod_fiberwise' (range l) labels Y).symm

theorem principal_cycle_winding {θ:Angles}(P:principalAngles θ){l:ℕ}(lp:0<l)(labels:ℕ→Fin 4)
    (H:(∏n∈range l,phaseFugacity θ (labels n))=1):
    ∃w:ℤ,0<w ∧ ∑a:Fin 4,(labelCount l labels a:ℝ)*θ a=(w:ℝ):=by
  let C:ℂ:=2*(Real.pi:ℂ)*I
  have EE:(∏a:Fin 4,(phaseFugacity θ a)^(labelCount l labels a))=
      Complex.exp (C*((∑a:Fin 4,(labelCount l labels a:ℝ)*θ a):ℂ)):=by
    unfold phaseFugacity
    simp only [←Complex.exp_natCast_mul,←Complex.exp_sum,Complex.ofReal_sum,Complex.ofReal_mul,Complex.ofReal_natCast]
    congr 1
    rw [mul_sum]
    apply sum_congr rfl;intro a _;ring
  rw [label_word_product,EE] at H
  obtain ⟨w,E⟩:=Complex.exp_eq_one_iff.mp H
  have nz:C≠0:=mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero
  have S:((∑a:Fin 4,(labelCount l labels a:ℝ)*θ a:ℝ):ℂ)=(w:ℂ):=by
    apply mul_left_cancel₀ nz
    push_cast
    linear_combination E
  have Ereal:∑a:Fin 4,(labelCount l labels a:ℝ)*θ a=(w:ℝ):=by exact_mod_cast S
  have countPositive:∃a:Fin 4,0<labelCount l labels a:=by
    by_contra! Z
    have H:=label_count_sum l labels
    have zero:∀a:Fin 4,labelCount l labels a=0:=fun a=>Nat.eq_zero_of_le_zero (Z a)
    rw [show (∑a:Fin 4,labelCount l labels a)=0 from by simp [zero]] at H
    omega
  obtain ⟨a,pa⟩:=countPositive
  have pos:0<∑a:Fin 4,(labelCount l labels a:ℝ)*θ a:=
    sum_pos' (fun i _=>mul_nonneg (Nat.cast_nonneg _) (P.1 i).le)
      ⟨a,mem_univ _,mul_pos (by exact_mod_cast pa) (P.1 a)⟩
  exact ⟨w,by exact_mod_cast (show 0<(w:ℝ) by linarith),Ereal⟩

theorem independent_principal_cycle_has_equal_counts {θ:Angles}(P:principalAngles θ)(A:integerIndependent θ)
    {l:ℕ}(lp:0<l)(labels:ℕ→Fin 4)(H:(∏n∈range l,phaseFugacity θ (labels n))=1):
    ∃m:ℕ,0<m∧l=4*m∧∀a:Fin 4,labelCount l labels a=m:=by
  obtain ⟨w,wp,E⟩:=principal_cycle_winding P lp labels H
  let c(a:Fin 4):ℤ:=labelCount l labels a
  have R:∑a:Fin 4,(c a:ℝ)*θ a=(w:ℝ):=by simpa [c] using E
  have T:=P.2
  rw [Fin.sum_univ_four] at R T
  have Q:((c 0-c 3:ℤ):ℝ)*θ 0+((c 1-c 3:ℤ):ℝ)*θ 1+((c 2-c 3:ℤ):ℝ)*θ 2=((w-c 3:ℤ):ℝ):=by
    push_cast
    linear_combination R-(c 3:ℝ)*T
  have Z:=A (c 0-c 3) (c 1-c 3) (c 2-c 3) (w-c 3) Q
  have counts(a:Fin 4):labelCount l labels a=labelCount l labels 3:=by
    fin_cases a
    · change labelCount l labels 0=labelCount l labels 3
      exact_mod_cast (show (labelCount l labels 0:ℤ)=(labelCount l labels 3:ℤ) from sub_eq_zero.mp Z.1)
    · change labelCount l labels 1=labelCount l labels 3
      exact_mod_cast (show (labelCount l labels 1:ℤ)=(labelCount l labels 3:ℤ) from sub_eq_zero.mp Z.2.1)
    · change labelCount l labels 2=labelCount l labels 3
      exact_mod_cast (show (labelCount l labels 2:ℤ)=(labelCount l labels 3:ℤ) from sub_eq_zero.mp Z.2.2.1)
    · rfl
  have sum:=label_count_sum l labels
  simp_rw [counts] at sum
  simp at sum
  have pos:0<labelCount l labels 3:=by
    have C:(c 3:ℤ)=w:=by omega
    change 0<(labelCount l labels 3:ℕ)
    exact_mod_cast (show 0<(labelCount l labels 3:ℤ) by change 0<c 3;omega)
  refine ⟨labelCount l labels 3,pos,?_,counts⟩
  omega

theorem generic_principal_singular_cycle_all_flavors {θ:Angles}(P:principalAngles θ)(A:integerIndependent θ)
    {ξ η:J→ℂ}{k:ℕ}{τ:ℂ}(nt:τ≠0)
    (H:LimitRows (Y:=phaseFugacity θ) ξ η k τ)(nx:∀i,ξ i≠0)(nz:∀j,η j≠0)
    (singular:∃i j,¬regularEdge (phaseFugacity θ) (ξ i) (η j)):
    ∃m:ℕ,0<m∧4*m≤2*Fintype.card J∧∃labels:ℕ→Fin 4,
      (∀a,labelCount (4*m) labels a=m)∧(∏n∈range (4*m),phaseFugacity θ (labels n))=1:=by
  obtain ⟨l,lp,bd,labels,E⟩:=finite_chiral_cycle_word H (phaseFugacity_nonzero θ) nt nx nz singular
  obtain ⟨m,mp,L,C⟩:=independent_principal_cycle_has_equal_counts P A lp labels E
  exact ⟨m,mp,by omega,labels,by simpa [L] using C,by simpa [L] using E⟩

#print axioms generic_principal_singular_cycle_all_flavors
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
