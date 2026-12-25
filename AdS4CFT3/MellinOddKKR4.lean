import AdS4CFT3.MellinKKPhaseGrowth
import AdS4CFT3.MellinOneLoopMonodromy
/-! # Odd-twist R⁴ OPE cut of the unorbifolded theory

ACR arXiv:2207.11138v3, tree row (averageR4) and odd unmixing formula
(appA2); GFFT norm as in 2107.10274v4 (2.14). On odd shells this is a
new OPE insertion, not a GFFT anomalous dimension. We use the actual
logarithmic monodromy; the factor π/2 in the *odd* primary-source row is
essential and comes before squaring. -/
namespace AdS4CFT3.MellinOddKKR4
open Real Finset MellinEvenKKR4Physical MellinEvenKKR4Sum
open MellinEvenKKConvolution MellinTwistFourOPE
noncomputable section
def o (b:ℕ):ℝ:=2*b+3
def vO (m:ℕ):ℚ:=(2*(m:ℚ)+4)*2^(2*m+13)*hf (m+3)*hf (m+5)/hf (2*m+5)
def gO (m:ℕ):ℚ:=45*f m*hf (m+1)*f (2*m+5)/(hf (m+4)*hf (2*m+5)*f (m+4))
def vC (b:ℕ):ℚ:=2^(2*b+1)/f (2*b+1)
def gC (b:ℕ):ℚ:=4^(2*b+1)*(2*(b:ℚ)+2)*(2*(b:ℚ)+3)/(f (2*b+4)*f (2*b+6))
def vT (m b:ℕ):ℚ:=hf (m+b+5)/f (m-b)
def gT (m b:ℕ):ℚ:=f (m+b+4)*hf (m+b+5)/(f (m-b)*hf (m-b+1))
def rate (m b:ℕ):ℚ:=MellinEvenKKConvolution.P 3 (2*(b:ℚ)+4)*H (m+b+4)*H (m-b)
def og (m b:ℕ):ℚ:=gO m*gC b*gT m b
def ov (m b:ℕ):ℚ:=(-1)^(b+3)*vO m*vC b*vT m b
/-- The signed odd-tree OPE coefficient of the 22pp long spin-zero block.
This is not the analytically continued even-row observable. -/
def ope (m b:ℕ):ℝ:=π/2*treeΓ (b+2) (o b) (o m) 1
theorem gnorm (m b:ℕ)(h:b≤m):freeΓ (o b) (o m)=(og m b:ℝ):=by
  unfold freeΓ
  rw [show ((4:ℝ)^(o b-2))=(4:ℝ)^(2*b+1) by
        rw [show o b-2=((2*b+1:ℕ):ℝ) by unfold o;push_cast;ring,Real.rpow_natCast],
    gf m (by unfold o;ring),gh (m+1) (by unfold o;push_cast;ring),
    gf (2*m+5) (by unfold o;push_cast;ring),gf (m+b+4) (by unfold o;push_cast;ring),
    gh (m+b+5) (by unfold o;push_cast;ring),gf (2*b+4) (by unfold o;push_cast;ring),
    gf (2*b+6) (by unfold o;push_cast;ring),gh (m+4) (by unfold o;push_cast;ring),
    gh (2*m+5) (by unfold o;push_cast;ring),gf (m+4) (by unfold o;push_cast;ring),
    gf (m-b) (by unfold o;rw [Nat.cast_sub h];ring),
    gh (m-b+1) (by unfold o;push_cast [Nat.cast_sub h];ring)]
  unfold og gO gC gT o;push_cast
  apply trim (x:=sqrt π) (sqrt_pos.mpr pi_pos).ne'
  simp only [div_eq_mul_inv,mul_inv_rev];ring
theorem onorm (m b:ℕ)(h:b≤m):ope m b=π^2/2*C₄ 1*(ov m b:ℝ):=by
  unfold ope treeΓ
  rw [show (2:ℝ)^(o b+o m+25/3)=(2:ℝ)^(1/3:ℝ)*2^(2*m+13)*2^(2*b+1) by
        rw [show o b+o m+25/3=1/3+((2*m+13:ℕ):ℝ)+((2*b+1:ℕ):ℝ) by unfold o;push_cast;ring,
          Real.rpow_add (by norm_num),Real.rpow_add (by norm_num),Real.rpow_natCast,Real.rpow_natCast],
    gh (m+3) (by unfold o;push_cast;ring),gh (m+5) (by unfold o;push_cast;ring),
    gh (m+b+5) (by unfold o;push_cast;ring),gf (2*b+1) (by unfold o;push_cast;ring),
    gh (2*m+5) (by unfold o;push_cast;ring),gf (m-b) (by unfold o;rw [Nat.cast_sub h];ring)]
  unfold ov vO vC vT C₄ o;push_cast
  rw [show π^2=π*(sqrt π)^2 by rw [sq_sqrt pi_pos.le];ring]
  simp only [div_eq_mul_inv,mul_inv_rev]
  field_simp [(sqrt_pos.mpr pi_pos).ne'] <;>ring
theorem charges (b:ℕ):vC b^2/gC b=MellinEvenKKConvolution.P 3 (2*(b:ℚ)+4):=by
  unfold vC gC
  rw [div_pow,show ((2:ℚ)^(2*b+1))^2=4^(2*b+1) by rw [pow_right_comm];norm_num]
  have fac (n:ℕ):f (n+3)=((n:ℚ)+3)*(n+2)*(n+1)*f n:=by
    rw [MellinKKPhaseGrowth.fs (n+2),MellinKKPhaseGrowth.fs (n+1),MellinKKPhaseGrowth.fs n];push_cast;ring
  rw [MellinKKPhaseGrowth.fs (2*b+5),MellinKKPhaseGrowth.fs (2*b+4),
    show 2*b+4=(2*b+1)+3 by omega,fac]
  unfold MellinEvenKKConvolution.P;push_cast
  field_simp [(fp _).ne',show 2*(b:ℚ)+2≠0 by positivity,show 2*(b:ℚ)+3≠0 by positivity] <;>ring
theorem tails (m b:ℕ):vT m b^2/gT m b=H (m+b+4)*H (m-b):=by
  unfold vT gT H
  change _=(hf (m+b+5)/f (m+b+4))*(hf (m-b+1)/f (m-b))
  field_simp [(fp _).ne',(hp _).ne'] <;>ring
theorem factorize (m b:ℕ):ov m b^2/og m b=((vO m)^2/gO m)*rate m b:=by
  have sign:((-1:ℚ)^(b+3))^2=1:=by rw [pow_right_comm];norm_num
  unfold ov og rate;rw [←charges,mul_assoc (_^2/_) (H _) (H _),←tails]
  simp only [mul_pow,sign,one_mul,div_eq_mul_inv,mul_inv_rev];ring
/-- The odd-sheet monodromy gives two rather than 4π². -/
def mono (n:ℕ)(L:ℂ):ℂ:=MellinOneLoopMonodromy.level n L*Complex.exp (L/2)
theorem odd_disc (n:ℕ)(L a:ℂ):
    MellinOneLoopMonodromy.dd (fun t=>a*mono n t) L=2*a*mono n L:=by
  have plus:(L+2*(π:ℂ)*Complex.I)/2=L/2+(π:ℂ)*Complex.I:=by ring
  have minus:(L-2*(π:ℂ)*Complex.I)/2=L/2-(π:ℂ)*Complex.I:=by ring
  simp only [MellinOneLoopMonodromy.dd,mono,(MellinOneLoopMonodromy.periodic n L).1,
    (MellinOneLoopMonodromy.periodic n L).2,plus,minus,Complex.exp_add,Complex.exp_sub,Complex.exp_pi_mul_I];ring
/-- Each actual odd contribution after dDisc, including both cuts
around the fractional power and the square of the π/2 vertex. -/
theorem each (m b:ℕ)(h:b≤m):
    2*ope m b^2/freeΓ (o b) (o m)=π^2/2*(C₄ 1)^2*
      (π^2*((vO m)^2/gO m:ℚ)*(rate m b:ℚ)):=by
  rw [onorm _ _ h,gnorm _ _ h]
  have e:=congrArg (fun q:ℚ=>(q:ℝ)) (factorize m b);push_cast at e
  push_cast
  linear_combination (π^4*(C₄ 1)^2/2)*e
#print axioms each
#print axioms odd_disc
end
end AdS4CFT3.MellinOddKKR4
