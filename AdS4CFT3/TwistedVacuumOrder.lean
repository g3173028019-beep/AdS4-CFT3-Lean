import AdS4CFT3.TwistedAllRankRegular
/-! # Strictly sorted microscopic radii at the actual Bethe vacuum
The labels fix *radial*, not only angular, order. Subtracting two low rows
reduces to a single complex secant with strictly positive imaginary part.
This yields an exact spacing formula and forbids collisions of radial
log-moduli, a statement stronger than separation of complex holonomies. -/
noncomputable section
namespace AdS4CFT3.Twisted.AlgebraicBethe.Chamber.Homotopy
open Complex Finset Set
def secDen {N:ℕ}(w:Point N)(i j:Fin N):ℂ:=1-∑l:Fin N,avg (dif w j l) (dif w i l)
theorem secDen_im {N:ℕ}{w:Point N}(h:chamber w)(i j:Fin N):0<(secDen w i j).im:=by
  haveI : Nonempty (Fin N):=⟨i⟩
  have pos(l:Fin N):0< -(avg (dif w j l) (dif w i l)).im:=(averaged_dissipative (h j l) (h i l)).2
  simp only [secDen,Complex.sub_im,Complex.one_im,Complex.im_sum,zero_sub,←sum_neg_distrib]
  exact Finset.sum_pos (fun l _=>pos l) univ_nonempty
theorem low_secant {N:ℕ}{w:Point N}(S:State 1 w)(i j:Fin N):
    (w (low i)-w (low j))*secDen w i j=(((j:ℝ)-(i:ℝ):ℝ):ℂ)*period:=by
  have H:=congrArg₂ (fun a b:ℂ=>a-b) (final_label S (low i)) (final_label S (low j))
  have d(l:Fin N):L (dif w i l)-L (dif w j l)= -(w (low i)-w (low j))*avg (dif w j l) (dif w i l):=by
    rw [(averaged_dissipative (S.1 j l) (S.1 i l)).1];unfold dif;ring
  change (↑(1:ℕ):ℝ)*w (low i)+(∑l,L (dif w i l))-((↑(1:ℕ):ℝ)*w (low j)+(∑l,L (dif w j l))) =
    ((canonical (low i):ℤ):ℂ)*period-((canonical (low j):ℤ):ℂ)*period at H
  have hsum:(∑l,L (dif w i l))-(∑l,L (dif w j l))= -(w (low i)-w (low j))*(∑l,avg (dif w j l) (dif w i l)):=by
    rw [←sum_sub_distrib,Finset.mul_sum];exact sum_congr rfl (fun l _=>d l)
  simp only [canonical,low,Int.cast_neg,Int.cast_natCast,Nat.cast_one,Complex.ofReal_one,one_mul] at H
  unfold secDen;push_cast;unfold low at hsum ⊢;linear_combination H-hsum
theorem radial_spacing {N:ℕ}{w:Point N}(S:State 1 w)(i j:Fin N):
    rpart w i-rpart w j=2*Real.pi*((j:ℝ)-(i:ℝ))*(secDen w i j).im/Complex.normSq (secDen w i j):=by
  have den:secDen w i j≠0:=by intro e;have h:=secDen_im S.1 i j;simpa [e] using h
  have e: w (low i)-w (low j)=(((j:ℝ)-(i:ℝ):ℝ):ℂ)*period/secDen w i j:=
    (eq_div_iff den).mpr (low_secant S i j)
  have H:=congrArg Complex.re e
  simp only [Complex.sub_re,Complex.div_re,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
    period,Complex.I_re,Complex.I_im,Complex.re_ofNat,Complex.im_ofNat,zero_mul,mul_zero,add_zero,zero_add,
    sub_zero,mul_one] at H
  unfold rpart;rw [H];ring
theorem strict_radial_order {N:ℕ}{w:Point N}(S:State 1 w):StrictAnti (rpart w):=by
  intro i j hij
  have gap:0<(j:ℝ)-(i:ℝ):=sub_pos.mpr (by exact_mod_cast hij)
  have pos:=secDen_im S.1 i j
  have nz:secDen w i j≠0:=by intro e;simpa [e] using pos
  have h:0<rpart w i-rpart w j:=by rw [radial_spacing S i j];exact div_pos (by positivity) (Complex.normSq_pos.mpr nz)
  linarith
#print axioms strict_radial_order
end AdS4CFT3.Twisted.AlgebraicBethe.Chamber.Homotopy

