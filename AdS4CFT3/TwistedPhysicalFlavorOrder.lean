import AdS4CFT3.TwistedPhysicalFlavorOrbit
/-! # Radial ordering of the original nonsymmetric-fugacity Bethe orbit
A direct subtraction of two actual labelled rows fixes the exact radial
gap. The imaginary part of the secant denominator is positive even when
one cosine changes sign. No ordered-eigenvalue ansatz is imposed. -/
noncomputable section
namespace AdS4CFT3.Twisted.AlgebraicBethe.Flavor.Baryonic
open Complex Finset Set Chamber Chamber.Homotopy Independent
def rowDen {N:ℕ}(p:Region)(k:ℕ)(η:ℝ)(v:Point N)(i j:Fin N):ℂ:=(k:ℂ)-∑l:Fin N,av p (dif (unshift η v) j l) (dif (unshift η v) i l)
theorem rowDen_im {N k:ℕ}{p:Region}{η:ℝ}{v:Point N}(W:fullWindow p η v)(i j:Fin N):0<(rowDen p k η v i j).im:=by
  haveI:Nonempty (Fin N):=⟨i⟩
  simp only [rowDen,Complex.sub_im,Complex.natCast_im,Complex.im_sum,zero_sub,←sum_neg_distrib]
  exact sum_pos (fun l _=>(secant (W j l) (W i l)).2) univ_nonempty
theorem label_secant {N k:ℕ}{p:Region}{η:ℝ}{v:Point N}{n:Cartan N→ℤ}(W:fullWindow p η v)(L:labels p k η v n)(i j:Fin N):
    (v (low i)-v (low j))*rowDen p k η v i j=(((n (low i)-n (low j):ℤ):ℂ))*period:=by
  have E(l:Fin N):logChi p (dif (unshift η v) i l)-logChi p (dif (unshift η v) j l)=
      -(v (low i)-v (low j))*av p (dif (unshift η v) j l) (dif (unshift η v) i l):=by
    rw [(secant (W j l) (W i l)).1,unshiftDif,unshiftDif]
    unfold dif;ring
  have hsum:=Finset.sum_congr (s₁:=Finset.univ) (s₂:=Finset.univ) rfl (fun l _=>E l)
  rw [sum_sub_distrib,←Finset.mul_sum] at hsum
  have e:=L (low i);have f:=L (low j);rw [log_form] at e f
  simp only [forceRow,low,Complex.ofReal_natCast] at e f
  unfold rowDen;push_cast;simp only [low] at hsum ⊢;linear_combination e-f-hsum
theorem actual_radial_gap {N k:ℕ}{p:Region}{η:ℝ}{v:Point N}(W:fullWindow p η v)(L:fullLabel k p η v)(i j:Fin N):
    rpart v i-rpart v j=2*Real.pi*((j:ℝ)-(i:ℝ))*(rowDen p k η v i j).im/Complex.normSq (rowDen p k η v i j):=by
  have nz:rowDen p k η v i j≠0:=by intro e;have h:=rowDen_im (k:=k) W i j;simpa [e] using h
  have S:labels p k η v canonical:=L
  have num:((canonical (low i)-canonical (low j):ℤ):ℂ)=(((j:ℝ)-(i:ℝ):ℝ):ℂ):=by simp [canonical,low];ring
  have H: v (low i)-v (low j)=(((j:ℝ)-(i:ℝ):ℝ):ℂ)*period/rowDen p k η v i j:=(eq_div_iff nz).mpr (num ▸ label_secant W S i j)
  have E:=congrArg Complex.re H
  simp only [Complex.sub_re,Complex.div_re,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,period,Complex.I_re,Complex.I_im,Complex.re_ofNat,Complex.im_ofNat,zero_mul,mul_zero,add_zero,zero_add,sub_zero,mul_one] at E
  unfold rpart;rw [E];ring
theorem strict_radial_order {N k:ℕ}{p:Region}{η:ℝ}{v:Point N}(W:fullWindow p η v)(L:fullLabel k p η v):StrictAnti (rpart v):=by
  intro i j hij
  have gap:0<(j:ℝ)-(i:ℝ):=sub_pos.mpr (by exact_mod_cast hij)
  have pos:=rowDen_im (k:=k) W i j
  have nz:rowDen p k η v i j≠0:=by intro e;simpa [e] using pos
  apply sub_pos.mp;rw [actual_radial_gap W L];exact div_pos (by positivity) (Complex.normSq_pos.mpr nz)
#print axioms strict_radial_order
end AdS4CFT3.Twisted.AlgebraicBethe.Flavor.Baryonic

