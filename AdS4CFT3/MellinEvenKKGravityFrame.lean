import AdS4CFT3.MellinEvenKKElasticSpectrum
import AdS4CFT3.MellinEvenKKR4Physical
/-! # Even-charge physical GFFT norms and the elastic Einstein ratio

ACR (2.14) and (2.23) are stated here in their original Gamma/digamma
normalizations. Specialization to even charges/twists reduces all GFFT
norms and π² times the elastic Einstein shift to rational factorials
and finite harmonic differences. -/
namespace AdS4CFT3.MellinEvenKKGravityFrame
open Real Finset MellinTwistFourOPE MellinEvenKKR4Physical MellinEvenKKR4Sum
noncomputable section
def GΓ (p t j:ℝ):ℝ:=45*sqrt π*(2*j+1)*(4:ℝ)^(p-2)*(p-1)*p*Gamma ((t-1)/2)*
    Gamma (j+t/2)*Gamma (j+t+3)*Gamma (p/2+t/2+2)*Gamma (j+p/2+t/2+5/2)/
    (Gamma (p+2)*Gamma (p+4)*Gamma ((t+6)/2)*Gamma (j+t+5/2)*Gamma (j+t/2+7/2)*
      Gamma (-p/2+t/2+1)*Gamma (j-p/2+t/2+3/2))
def norm (m b j:ℕ):ℚ:=45*(2*(j:ℚ)+1)*(4:ℚ)^(2*b)*(2*(b:ℚ)+1)*(2*(b:ℚ)+2)*hf m*
    f (j+m)*f (j+2*m+4)*f (m+b+3)*hf (j+m+b+4)/
    (f (2*b+3)*f (2*b+5)*f (m+3)*hf (j+2*m+4)*hf (j+m+4)*f (m-b)*hf (j+(m-b)+1))
theorem gfft (m b j:ℕ)(h:b≤m):GΓ (ch b) (ch m) j=(norm m b j:ℝ):=by
  unfold GΓ
  rw [show ((4:ℝ)^(ch b-2))=(4:ℝ)^(2*b) by rw [show ch b-2=((2*b:ℕ):ℝ) by unfold ch;push_cast;ring,Real.rpow_natCast],
    gh m (by unfold ch;ring),gf (j+m) (by unfold ch;push_cast;ring),gf (j+2*m+4) (by unfold ch;push_cast;ring),
    gf (m+b+3) (by unfold ch;push_cast;ring),gh (j+m+b+4) (by unfold ch;push_cast;ring),
    gf (2*b+3) (by unfold ch;push_cast;ring),gf (2*b+5) (by unfold ch;push_cast;ring),
    gf (m+3) (by unfold ch;push_cast;ring),gh (j+2*m+4) (by unfold ch;push_cast;ring),
    gh (j+m+4) (by unfold ch;push_cast;ring),gf (m-b) (by unfold ch;rw [Nat.cast_sub h];ring),
    gh (j+(m-b)+1) (by unfold ch;push_cast [Nat.cast_sub h];ring)]
  unfold norm ch;push_cast;apply trim (x:=sqrt π) (sqrt_pos.mpr pi_pos).ne'
  simp only [div_eq_mul_inv,mul_inv_rev];ring
def H (j n:ℕ):ℚ:=∑r∈range n,1/((j:ℚ)+1+r)
theorem digamma (j n:ℕ):
    Complex.digamma ((j:ℂ)+1+n)-Complex.digamma ((j:ℂ)+1)=(H j n:ℂ):=by
  rw [Complex.digamma_apply_add_nat (s:=(j:ℂ)+1) (by intro m h;have r:=congrArg Complex.re h;simp at r;linarith) n];unfold H;push_cast;simp [one_div]
def shift (m j:ℕ):ℚ:=let t:ℚ:=2*m+2;let l:ℚ:=j;
  -64*((2*l^2+2*l*t+6*l+t^2+5*t+4)*H j (2*m+4)-(t+2)*(2*l+t+3))
def shiftψ (t l:ℂ):ℂ:=
  -64*((2*l^2+2*l*t+6*l+t^2+5*t+4)*(Complex.digamma (l+t+3)-Complex.digamma (l+1))-(t+2)*(2*l+t+3))
theorem einstein (m j:ℕ):shiftψ (ch m) j=(shift m j:ℂ):=by
  unfold shiftψ shift ch;push_cast
  rw [show (j:ℂ)+(2*m+2)+3=j+1+((2*m+4:ℕ):ℂ) by push_cast;ring,digamma]
#print axioms gfft
#print axioms einstein
end
end AdS4CFT3.MellinEvenKKGravityFrame
