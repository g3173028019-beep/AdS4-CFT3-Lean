import AdS4CFT3.TwistedFlavorDoubleCoverRows
/-! # Two-sheet edge kernels and physical regularity
The four chiral factors split individually; one must not replace the
odd mode by the even logarithmic derivative. The difference has simple
poles on both sheets and is not generally small. -/
noncomputable section
namespace AdS4CFT3.Twisted.AlgebraicBethe.Flavor.AllVacua.DoubleCover
open Complex Finset Abelian Physical
@[simp] theorem lift_plus_low {m:ℕ}(z:Point m)(i:Fin m):
    liftPoint z (low (i.castAdd m))=z (low i):=by simp [liftPoint,low,high,sheets]
@[simp] theorem lift_minus_low {m:ℕ}(z:Point m)(i:Fin m):
    liftPoint z (low (i.natAdd m))= -z (low i):=by simp only [liftPoint,low,high,Sum.elim_inl,Sum.elim_inr,sheets,Fin.addCases_right,Function.comp_apply]
@[simp] theorem lift_plus_high {m:ℕ}(z:Point m)(i:Fin m):
    liftPoint z (high (i.castAdd m))=z (high i):=by simp [liftPoint,low,high,sheets]
@[simp] theorem lift_minus_high {m:ℕ}(z:Point m)(i:Fin m):
    liftPoint z (high (i.natAdd m))= -z (high i):=by simp only [liftPoint,low,high,Sum.elim_inl,Sum.elim_inr,sheets,Fin.addCases_right,Function.comp_apply]

theorem original_cover_regular {m:ℕ}(Y:Four)(z:Point m):
    regularFour Y (liftPoint z) ↔ regularFour (squareY Y) (squarePoint z):=by
  constructor
  · intro h i j
    change reg _ (z (high j)^2/z (low i)^2)
    rw [←div_pow,regular_both_sheets]
    exact ⟨by simpa only [lift_plus_low,lift_minus_low,lift_plus_high,lift_minus_high,neg_div_neg_eq,neg_div,div_neg,neg_neg] using h (i.castAdd m) (j.castAdd m),
      by simpa only [lift_plus_low,lift_minus_low,lift_plus_high,lift_minus_high,neg_div_neg_eq,neg_div,div_neg,neg_neg] using h (i.castAdd m) (j.natAdd m)⟩
  · intro h i j
    have p(i j:Fin m):reg Y (z (high j)/z (low i)) ∧ reg Y (-(z (high j)/z (low i))):=by
      apply (regular_both_sheets _ _).mp
      simpa [squarePoint,div_pow] using h i j
    refine Fin.addCases (fun i=>?_) (fun i=>?_) i <;>
      refine Fin.addCases (fun j=>?_) (fun j=>?_) j
    · simpa only [lift_plus_low,lift_minus_low,lift_plus_high,lift_minus_high,neg_div_neg_eq,neg_div,div_neg,neg_neg] using (p i j).1
    · simpa only [lift_plus_low,lift_minus_low,lift_plus_high,lift_minus_high,neg_div_neg_eq,neg_div,div_neg,neg_neg] using (p i j).2
    · simpa only [lift_plus_low,lift_minus_low,lift_plus_high,lift_minus_high,neg_div_neg_eq,neg_div,div_neg,neg_neg] using (p i j).2
    · simpa only [lift_plus_low,lift_minus_low,lift_plus_high,lift_minus_high,neg_div_neg_eq,neg_div,div_neg,neg_neg] using (p i j).1

private theorem chiral_even (u:ℂ)(a:1-u≠0)(b:1+u≠0):
    -u/(1-u)+u/(1+u)=2*(-u^2/(1-u^2)):=by
  have E:(1-u)*(1+u)=1-u^2:=by ring
  have c:1-u^2≠0:=E ▸ mul_ne_zero a b
  field_simp [a,b,c];ring

private theorem inverse_even (c r:ℂ)(a:c-r≠0)(b:c+r≠0):
    r/(c-r)-r/(c+r)=2*(r^2/(c^2-r^2)):=by
  have E:(c-r)*(c+r)=c^2-r^2:=by ring
  have d:c^2-r^2≠0:=E ▸ mul_ne_zero a b
  field_simp [a,b,d];ring

theorem score_even {Y:Four}{r:ℂ}(h:reg (squareY Y) (r^2)):
    score Y r+score Y (-r)=2*score (squareY Y) (r^2):=by
  obtain ⟨P,M⟩:=(regular_both_sheets Y r).mp h
  have c₂:=chiral_even (Y 2*r) (left_ne_zero_of_mul P.1) (by simpa [numer] using (left_ne_zero_of_mul M.1))
  have c₃:=chiral_even (Y 3*r) (right_ne_zero_of_mul P.1) (by simpa [numer] using (right_ne_zero_of_mul M.1))
  have c₀:=inverse_even (Y 0) r (left_ne_zero_of_mul P.2) (by simpa [denom] using (left_ne_zero_of_mul M.2))
  have c₁:=inverse_even (Y 1) r (right_ne_zero_of_mul P.2) (by simpa [denom] using (right_ne_zero_of_mul M.2))
  unfold score logPrime squareY
  simp only [mul_neg,sub_neg_eq_add,mul_pow] at *
  linear_combination c₂+c₃+c₀+c₁

/-- Difference of the two sheet kernels. Unlike their sum there is a
linear rather than quadratic numerator at each chiral pole. -/
theorem score_odd {Y:Four}{r:ℂ}(h:reg (squareY Y) (r^2)):
    score Y r-score Y (-r)=
      -2*Y 2*r/(1-(Y 2*r)^2)-2*Y 3*r/(1-(Y 3*r)^2)+
       2*Y 0*r/((Y 0)^2-r^2)+2*Y 1*r/((Y 1)^2-r^2):=by
  obtain ⟨P,M⟩:=(regular_both_sheets Y r).mp h
  have A(u:ℂ)(p:1-u≠0)(m:1+u≠0):-u/(1-u)-u/(1+u)= -2*u/(1-u^2):=by
    have d:1-u^2≠0:=by rw [show 1-u^2=(1-u)*(1+u) by ring];exact mul_ne_zero p m
    field_simp [p,m,d];ring
  have B(c:ℂ)(p:c-r≠0)(m:c+r≠0):r/(c-r)+r/(c+r)=2*c*r/(c^2-r^2):=by
    have d:c^2-r^2≠0:=by rw [show c^2-r^2=(c-r)*(c+r) by ring];exact mul_ne_zero p m
    field_simp [p,m,d];ring
  have c₂:=A (Y 2*r) (left_ne_zero_of_mul P.1) (by simpa [numer] using (left_ne_zero_of_mul M.1))
  have c₃:=A (Y 3*r) (right_ne_zero_of_mul P.1) (by simpa [numer] using (right_ne_zero_of_mul M.1))
  have c₀:=B (Y 0) (left_ne_zero_of_mul P.2) (by simpa [denom] using (left_ne_zero_of_mul M.2))
  have c₁:=B (Y 1) (right_ne_zero_of_mul P.2) (by simpa [denom] using (right_ne_zero_of_mul M.2))
  unfold score logPrime
  simp only [mul_neg,sub_neg_eq_add] at *
  linear_combination c₂+c₃+c₀+c₁

def plusScore {m:ℕ}(Y:Four)(z:Point m)(i j:Fin m):ℂ:=score Y (z (high j)/z (low i))
def minusScore {m:ℕ}(Y:Four)(z:Point m)(i j:Fin m):ℂ:=score Y (-(z (high j)/z (low i)))

theorem score_four_sheets {m:ℕ}(Y:Four)(z:Point m)(i j:Fin m):
    pairScore Y (liftPoint z) (i.castAdd m) (j.castAdd m)=plusScore Y z i j ∧
    pairScore Y (liftPoint z) (i.natAdd m) (j.natAdd m)=plusScore Y z i j ∧
    pairScore Y (liftPoint z) (i.castAdd m) (j.natAdd m)=minusScore Y z i j ∧
    pairScore Y (liftPoint z) (i.natAdd m) (j.castAdd m)=minusScore Y z i j:=by
  simp only [pairScore,plusScore,minusScore,lift_plus_low,lift_minus_low,lift_plus_high,lift_minus_high,neg_div_neg_eq,neg_div,div_neg,neg_neg,and_self]
theorem reduced_pair_score {m:ℕ}{Y:Four}{z:Point m}(R:regularFour (squareY Y) (squarePoint z))(i j:Fin m):
    plusScore Y z i j+minusScore Y z i j=2*pairScore (squareY Y) (squarePoint z) i j:=by
  have r:=R i j
  change reg _ (z (high j)^2/z (low i)^2) at r
  rw [←div_pow] at r
  simpa only [plusScore,minusScore,pairScore,squarePoint,←div_pow] using score_even r

#print axioms original_cover_regular
#print axioms score_even
#print axioms score_odd
end AdS4CFT3.Twisted.AlgebraicBethe.Flavor.AllVacua.DoubleCover

