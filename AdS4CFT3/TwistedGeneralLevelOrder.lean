import AdS4CFT3.TwistedGeneralLevelMinimax
import AdS4CFT3.TwistedVacuumOrder
/-! The exact radial order extends to every positive integral level. -/
noncomputable section
namespace AdS4CFT3.Twisted.AlgebraicBethe.Chamber.Homotopy
open Complex Finset Set
def level_secDen {N:ℕ}(k:ℕ)(w:Point N)(i j:Fin N):ℂ:=(k:ℂ)-∑l:Fin N,avg (dif w j l) (dif w i l)
theorem level_secDen_im {N k:ℕ}{w:Point N}(h:chamber w)(i j:Fin N):0<(level_secDen k w i j).im:=by
  haveI : Nonempty (Fin N):=⟨i⟩
  have pos(l:Fin N):0< -(avg (dif w j l) (dif w i l)).im:=(averaged_dissipative (h j l) (h i l)).2
  simp only [level_secDen,Complex.sub_im,Complex.natCast_im,Complex.im_sum,zero_sub,←sum_neg_distrib]
  exact Finset.sum_pos (fun l _=>pos l) univ_nonempty
theorem level_low_secant {N k:ℕ}(hk:0<k){w:Point N}(S:State (levelTime k hk) w)(i j:Fin N):
    (w (low i)-w (low j))*level_secDen k w i j=(((j:ℝ)-(i:ℝ):ℝ):ℂ)*period:=by
  have H:=congrArg₂ (fun a b:ℂ=>a-b) (level_logged hk S (low i)) (level_logged hk S (low j))
  have d(l:Fin N):L (dif w i l)-L (dif w j l)= -(w (low i)-w (low j))*avg (dif w j l) (dif w i l):=by
    rw [(averaged_dissipative (S.1 j l) (S.1 i l)).1];unfold dif;ring
  change (k:ℝ)*w (low i)+(∑l,L (dif w i l))-((k:ℝ)*w (low j)+(∑l,L (dif w j l))) =
    ((canonical (low i):ℤ):ℂ)*period+((k:ℂ)-1)*center-(((canonical (low j):ℤ):ℂ)*period+((k:ℂ)-1)*center) at H
  have hsum:(∑l,L (dif w i l))-(∑l,L (dif w j l))= -(w (low i)-w (low j))*(∑l,avg (dif w j l) (dif w i l)):=by
    rw [←sum_sub_distrib,Finset.mul_sum];exact sum_congr rfl (fun l _=>d l)
  simp only [canonical,low,Int.cast_neg,Int.cast_natCast,Complex.ofReal_natCast] at H
  unfold level_secDen;push_cast;unfold low at hsum ⊢;linear_combination H-hsum
theorem level_radial_spacing {N k:ℕ}(hk:0<k){w:Point N}(S:State (levelTime k hk) w)(i j:Fin N):
    rpart w i-rpart w j=2*Real.pi*((j:ℝ)-(i:ℝ))*(level_secDen k w i j).im/Complex.normSq (level_secDen k w i j):=by
  have den:level_secDen k w i j≠0:=by intro e;have h:=level_secDen_im (k:=k) S.1 i j;simpa [e] using h
  have e: w (low i)-w (low j)=(((j:ℝ)-(i:ℝ):ℝ):ℂ)*period/level_secDen k w i j:=
    (eq_div_iff den).mpr (level_low_secant hk S i j)
  have H:=congrArg Complex.re e
  simp only [Complex.sub_re,Complex.div_re,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
    period,Complex.I_re,Complex.I_im,Complex.re_ofNat,Complex.im_ofNat,zero_mul,mul_zero,add_zero,zero_add,
    sub_zero,mul_one] at H
  unfold rpart;rw [H];ring
theorem level_strict_radial_order {N k:ℕ}(hk:0<k){w:Point N}(S:State (levelTime k hk) w):StrictAnti (rpart w):=by
  intro i j hij
  have gap:0<(j:ℝ)-(i:ℝ):=sub_pos.mpr (by exact_mod_cast hij)
  have pos:=level_secDen_im (k:=k) S.1 i j
  have nz:level_secDen k w i j≠0:=by intro e;simpa [e] using pos
  have h:0<rpart w i-rpart w j:=by rw [level_radial_spacing hk S i j];exact div_pos (by positivity) (Complex.normSq_pos.mpr nz)
  linarith

#print axioms level_strict_radial_order
end AdS4CFT3.Twisted.AlgebraicBethe.Chamber.Homotopy
